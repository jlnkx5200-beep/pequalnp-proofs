import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120442

open PEqualNP.CircuitLowerBounds

abbrev B8 := (Fin 8 → Bool) → Bool

def edgeList : List ℕ :=
  [0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edgeList.length / 2,
    (List.ofFn x).getD (edgeList.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edgeList.getD (2 * i + 1) 0) false = true)

def fG (x : Fin 8 → Bool) : Bool :=
  ((x 0 || x 1 || x 2 || x 3) && (x 5 || x 6 || x 7)) || (x 4 && (x 6 || x 7)) || (x 6 && x 7)

set_option maxRecDepth 100000 in
lemma target_eq_fG : ∀ x : Fin 8 → Bool, target x = fG x := by
  decide +kernel

def CC : List Gate :=
  [⟨.or, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 8]⟩,
   ⟨.and, [6, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [12, 16]⟩]

lemma CC_valid : ∀ g ∈ CC, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
lemma CC_eval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨CC, 17⟩ (List.ofFn x) = fG x := by
  decide +kernel

def negF (f : B8) : B8 := fun x => !(f x)
def andF (u v : B8) : B8 := fun x => u x && v x
def constF (b : Bool) : B8 := fun _ => b
def projF (i : Fin 8) : B8 := fun x => x i
def upd (x : Fin 8 → Bool) (i : Fin 8) (b : Bool) : Fin 8 → Bool := fun j => if j = i then b else x j
def rest (i : Fin 8) (f : B8) : B8 := fun x => f (upd x i false)
def addPair (S : B8 → Prop) (h : B8) : B8 → Prop := fun g => g = h ∨ g = negF h ∨ S g
def Closed (S : B8 → Prop) : Prop := S (constF false) ∧ S (constF true) ∧ ∀ h, S h → S (negF h)

def Reach : ℕ → (B8 → Prop) → B8 → Prop
  | 0, S, f => S f
  | b + 1, S, f => Reach b S f ∨ ∃ u v : B8, S u ∧ S v ∧ Reach b (addPair S (andF u v)) f

lemma negF_negF (f : B8) : negF (negF f) = f := by
  funext x; simp [negF]

lemma closed_addPair {S : B8 → Prop} (hC : Closed S) (h : B8) : Closed (addPair S h) := by
  refine ⟨Or.inr (Or.inr hC.1), Or.inr (Or.inr hC.2.1), ?_⟩
  intro g hg
  rcases hg with rfl | rfl | hg
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (negF_negF h)
  · exact Or.inr (Or.inr (hC.2.2 g hg))

lemma Reach_mono {b1 b2 : ℕ} {S1 S2 : B8 → Prop} {f : B8}
    (hb : b1 ≤ b2) (hS : ∀ g, S1 g → S2 g) (hR : Reach b1 S1 f) : Reach b2 S2 f := by
  induction b2 generalizing b1 S1 S2 with
  | zero =>
    have hb0 : b1 = 0 := Nat.le_zero.mp hb
    subst hb0
    exact hS f hR
  | succ b2 ih =>
    by_cases hle : b1 ≤ b2
    · exact Or.inl (ih hle hS hR)
    · have heq : b1 = b2 + 1 := by omega
      subst heq
      rcases hR with h0 | ⟨u, v, hu, hv, hnext⟩
      · exact Or.inl (ih (Nat.le_refl b2) hS h0)
      · refine Or.inr ⟨u, v, hS u hu, hS v hv, ih (Nat.le_refl b2) ?_ hnext⟩
        intro g hg
        rcases hg with rfl | rfl | hg
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hS g hg))

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def nonNotCount : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNotOp g.op then 0 else 1) + nonNotCount gs

lemma nonNotCount_le_length (l : List Gate) : nonNotCount l ≤ l.length := by
  induction l with
  | nil => simp [nonNotCount]
  | cons x xs ihl =>
    simp only [nonNotCount, List.length_cons]
    cases isNotOp x.op <;> simp <;> omega

lemma nonNotCount_lt_length {gs : List Gate} (hnot : ∃ g ∈ gs, g.op = GateOp.not) :
    nonNotCount gs + 1 ≤ gs.length := by
  induction gs with
  | nil => rcases hnot with ⟨g, hg, _⟩; cases hg
  | cons g gs ih =>
    simp only [nonNotCount, List.length_cons]
    cases hgn : isNotOp g.op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hnot with ⟨g', hg', hg'n⟩
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · rw [hg'n] at hgn; cases hgn
      · have := ih ⟨g', hg', hg'n⟩
        omega
    · simp only [↓reduceIte, Nat.zero_add]
      have := nonNotCount_le_length gs
      omega

def evalGateF (w : List B8) (g : Gate) : B8 :=
  fun x => g.op.eval (g.inputs.map fun i => (w.getD i (constF false)) x)

def evalWires (gs : List Gate) (W : List B8) : List B8 :=
  gs.foldl (fun w g => w ++ [evalGateF w g]) W

lemma evalWires_map (gs : List Gate) (W : List B8) (x : Fin 8 → Bool) :
    (evalWires gs W).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map (fun f => f x)) := by
  induction gs generalizing W with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [List.map_append, List.map_singleton, evalGateF]
    congr 2
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases hi : i < W.length
    · simp [List.getD_eq_getElem?_getD, hi]
    · have hge : W.length ≤ i := Nat.le_of_not_lt hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, constF]

lemma mem_getD {W : List B8} {S : B8 → Prop} (hC : Closed S) (hW : ∀ w ∈ W, S w) (i : ℕ) :
    S (W.getD i (constF false)) := by
  by_cases hi : i < W.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hW _ (List.getElem_mem hi)
  · have hge : W.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, hC.1]

lemma evalWires_reach (gs : List Gate) (W : List B8) (S : B8 → Prop)
    (hC : Closed S) (hW : ∀ w ∈ W, S w)
    (hgs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ∀ f ∈ evalWires gs W, Reach (nonNotCount gs) S f := by
  induction gs generalizing W S with
  | nil =>
    intro f hf
    exact hW f hf
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
    simp only [evalWires, List.foldl_cons, nonNotCount]
    rcases hg with ⟨hop, hlen⟩
    rcases hop with hand | hor | hnot
    · simp only [hand, isNotOp, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1]
      rcases hinputs : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
      · have hval : evalGateF W g = constF true := by
          funext x; simp [evalGateF, hand, hinputs, GateOp.eval, constF]
        have hW' : ∀ w ∈ W ++ [evalGateF W g], S w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hW w hw
          · rw [hval]; exact hC.2.1
        intro f hf
        exact Or.inl (ih (W ++ [evalGateF W g]) S hC hW' hgs' f hf)
      · have hval : evalGateF W g = W.getD a (constF false) := by
          funext x; simp [evalGateF, hand, hinputs, GateOp.eval]
        have hW' : ∀ w ∈ W ++ [evalGateF W g], S w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hW w hw
          · rw [hval]; exact mem_getD hC hW a
        intro f hf
        exact Or.inl (ih (W ++ [evalGateF W g]) S hC hW' hgs' f hf)
      · have hval : evalGateF W g = andF (W.getD a (constF false)) (W.getD b (constF false)) := by
          funext x; simp [evalGateF, hand, hinputs, GateOp.eval, andF]
        set u := W.getD a (constF false)
        set v := W.getD b (constF false)
        have hS' : Closed (addPair S (andF u v)) := closed_addPair hC (andF u v)
        have hW' : ∀ w ∈ W ++ [evalGateF W g], addPair S (andF u v) w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact Or.inr (Or.inr (hW w hw))
          · rw [hval]; exact Or.inl rfl
        intro f hf
        exact Or.inr ⟨u, v, mem_getD hC hW a, mem_getD hC hW b, ih (W ++ [evalGateF W g]) (addPair S (andF u v)) hS' hW' hgs' f hf⟩
      · rw [hinputs] at hlen; simp at hlen
    · simp only [hor, isNotOp, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1]
      rcases hinputs : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
      · have hval : evalGateF W g = constF false := by
          funext x; simp [evalGateF, hor, hinputs, GateOp.eval, constF]
        have hW' : ∀ w ∈ W ++ [evalGateF W g], S w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hW w hw
          · rw [hval]; exact hC.1
        intro f hf
        exact Or.inl (ih (W ++ [evalGateF W g]) S hC hW' hgs' f hf)
      · have hval : evalGateF W g = W.getD a (constF false) := by
          funext x; simp [evalGateF, hor, hinputs, GateOp.eval]
        have hW' : ∀ w ∈ W ++ [evalGateF W g], S w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hW w hw
          · rw [hval]; exact mem_getD hC hW a
        intro f hf
        exact Or.inl (ih (W ++ [evalGateF W g]) S hC hW' hgs' f hf)
      · set u := W.getD a (constF false)
        set v := W.getD b (constF false)
        have hval : evalGateF W g = negF (andF (negF u) (negF v)) := by
          funext x; simp [evalGateF, hor, hinputs, GateOp.eval, negF, andF, u, v]
        have hS' : Closed (addPair S (andF (negF u) (negF v))) := closed_addPair hC (andF (negF u) (negF v))
        have hW' : ∀ w ∈ W ++ [evalGateF W g], addPair S (andF (negF u) (negF v)) w := by
          intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact Or.inr (Or.inr (hW w hw))
          · rw [hval]; exact Or.inr (Or.inl rfl)
        intro f hf
        exact Or.inr ⟨negF u, negF v, hC.2.2 u (mem_getD hC hW a), hC.2.2 v (mem_getD hC hW b),
          ih (W ++ [evalGateF W g]) (addPair S (andF (negF u) (negF v))) hS' hW' hgs' f hf⟩
      · rw [hinputs] at hlen; simp at hlen
    · simp only [hnot, isNotOp, ↓reduceIte, Nat.zero_add]
      have hvalS : S (evalGateF W g) := by
        rcases hinputs : g.inputs with _ | ⟨a, _⟩
        · have hval : evalGateF W g = constF true := by
            funext x; simp [evalGateF, hnot, hinputs, GateOp.eval, constF]
          rw [hval]; exact hC.2.1
        · have hval : evalGateF W g = negF (W.getD a (constF false)) := by
            funext x; simp [evalGateF, hnot, hinputs, GateOp.eval, negF]
          rw [hval]; exact hC.2.2 _ (mem_getD hC hW a)
      have hW' : ∀ w ∈ W ++ [evalGateF W g], S w := by
        intro w hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hW w hw
        · exact hvalS
      intro f hf
      exact ih (W ++ [evalGateF W g]) S hC hW' hgs' f hf

def Indep (i : Fin 8) (h : B8) : Prop := ∀ x, h (upd x i false) = h (upd x i true)
def img (i : Fin 8) (S : B8 → Prop) : B8 → Prop := fun g => ∃ h, S h ∧ g = rest i h

lemma rest_negF (i : Fin 8) (h : B8) : rest i (negF h) = negF (rest i h) := rfl
lemma rest_andF (i : Fin 8) (u v : B8) : rest i (andF u v) = andF (rest i u) (rest i v) := rfl
lemma rest_constF (i : Fin 8) (b : Bool) : rest i (constF b) = constF b := rfl

lemma rest_projF_self (i : Fin 8) : rest i (projF i) = constF false := by
  funext x; simp [rest, projF, upd, constF]

lemma rest_projF_ne {i k : Fin 8} (h : k ≠ i) : rest i (projF k) = projF k := by
  funext x; simp [rest, projF, upd, h]

lemma closed_img (i : Fin 8) {S : B8 → Prop} (hC : Closed S) : Closed (img i S) := by
  refine ⟨⟨constF false, hC.1, rfl⟩, ⟨constF true, hC.2.1, rfl⟩, ?_⟩
  rintro g ⟨h, hh, rfl⟩
  exact ⟨negF h, hC.2.2 h hh, rfl⟩

lemma Reach_rest (i : Fin 8) {b : ℕ} {S : B8 → Prop} {f : B8} (hR : Reach b S f) :
    Reach b (img i S) (rest i f) := by
  induction b generalizing S with
  | zero => exact ⟨f, hR, rfl⟩
  | succ b ih =>
    rcases hR with h0 | ⟨u, v, hu, hv, hnext⟩
    · exact Or.inl (ih h0)
    · refine Or.inr ⟨rest i u, rest i v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ?_⟩
      refine Reach_mono (Nat.le_refl b) ?_ (ih hnext)
      rintro g ⟨h, hh, rfl⟩
      rcases hh with rfl | rfl | hh
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, hh, rfl⟩)

lemma indep_negF {i : Fin 8} {h : B8} (hh : Indep i h) : Indep i (negF h) := by
  intro x; simp [negF, hh x]

lemma indep_andF {i : Fin 8} {u v : B8} (hu : Indep i u) (hv : Indep i v) : Indep i (andF u v) := by
  intro x; simp [andF, hu x, hv x]

lemma andF_const_false_left (v : B8) : andF (constF false) v = constF false := by
  funext x; simp [andF, constF]

lemma andF_const_true_left (v : B8) : andF (constF true) v = v := by
  funext x; simp [andF, constF]

lemma andF_const_false_right (u : B8) : andF u (constF false) = constF false := by
  funext x; simp [andF, constF]

lemma andF_const_true_right (u : B8) : andF u (constF true) = u := by
  funext x; simp [andF, constF]

lemma elim_var (i : Fin 8) {b : ℕ} {S : B8 → Prop} {f : B8}
    (hC : Closed S)
    (hS : ∀ h, S h → Indep i h ∨ h = projF i ∨ h = negF (projF i))
    (hDep : ∃ x, f (upd x i false) ≠ f (upd x i true))
    (hne1 : f ≠ projF i) (hne2 : f ≠ negF (projF i))
    (hR : Reach b S f) :
    ∃ b', b = b' + 1 ∧ Reach b' (img i S) (rest i f) := by
  induction b generalizing S with
  | zero =>
    rcases hS f hR with hind | heq | heq
    · rcases hDep with ⟨x, hx⟩; exact absurd (hind x) hx
    · exact absurd heq hne1
    · exact absurd heq hne2
  | succ b ih =>
    rcases hR with h0 | ⟨u, v, hu, hv, hnext⟩
    · rcases ih hC hS h0 with ⟨b', hb', hRb'⟩
      exact ⟨b' + 1, by omega, Or.inl hRb'⟩
    · have hCi := closed_img i hC
      by_cases hkill : u = projF i ∨ u = negF (projF i) ∨ v = projF i ∨ v = negF (projF i)
      · have hmem : img i S (rest i (andF u v)) := by
          rw [rest_andF]
          rcases hkill with rfl | rfl | rfl | rfl
          · rw [rest_projF_self, andF_const_false_left]; exact hCi.1
          · rw [rest_negF, rest_projF_self]
            have hct : negF (constF false) = constF true := by funext x; rfl
            rw [hct, andF_const_true_left]; exact ⟨v, hv, rfl⟩
          · rw [rest_projF_self, andF_const_false_right]; exact hCi.1
          · rw [rest_negF, rest_projF_self]
            have hct : negF (constF false) = constF true := by funext x; rfl
            rw [hct, andF_const_true_right]; exact ⟨u, hu, rfl⟩
        refine ⟨b, rfl, Reach_mono (Nat.le_refl b) ?_ (Reach_rest i hnext)⟩
        rintro g ⟨h, hh, rfl⟩
        rcases hh with rfl | rfl | hh
        · exact hmem
        · exact hCi.2.2 _ hmem
        · exact ⟨h, hh, rfl⟩
      · have huI : Indep i u := by
          rcases hS u hu with h1 | h2 | h3
          · exact h1
          · exact absurd (Or.inl h2) hkill
          · exact absurd (Or.inr (Or.inl h3)) hkill
        have hvI : Indep i v := by
          rcases hS v hv with h1 | h2 | h3
          · exact h1
          · exact absurd (Or.inr (Or.inr (Or.inl h2))) hkill
          · exact absurd (Or.inr (Or.inr (Or.inr h3))) hkill
        have hS' : ∀ h, addPair S (andF u v) h → Indep i h ∨ h = projF i ∨ h = negF (projF i) := by
          intro h hh
          rcases hh with rfl | rfl | hh
          · exact Or.inl (indep_andF huI hvI)
          · exact Or.inl (indep_negF (indep_andF huI hvI))
          · exact hS h hh
        rcases ih (closed_addPair hC (andF u v)) hS' hnext with ⟨b', hb', hRb'⟩
        refine ⟨b' + 1, by omega, Or.inr ⟨rest i u, rest i v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ?_⟩⟩
        refine Reach_mono (Nat.le_refl b') ?_ hRb'
        rintro g ⟨h, hh, rfl⟩
        rcases hh with rfl | rfl | hh
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h, hh, rfl⟩)

def initSet (vs : List (Fin 8)) : B8 → Prop :=
  fun h => h = constF false ∨ h = constF true ∨ ∃ k ∈ vs, h = projF k ∨ h = negF (projF k)

lemma closed_initSet (vs : List (Fin 8)) : Closed (initSet vs) := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
  intro h hh
  rcases hh with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact Or.inr (Or.inl (by funext x; rfl))
  · exact Or.inl (by funext x; rfl)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inl (negF_negF (projF k))⟩)

lemma initSet_inv (i : Fin 8) (vs : List (Fin 8)) :
    ∀ h, initSet (i :: vs) h → Indep i h ∨ h = projF i ∨ h = negF (projF i) := by
  intro h hh
  rcases hh with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact Or.inl (fun _ => rfl)
  · exact Or.inl (fun _ => rfl)
  · by_cases hki : k = i
    · subst hki; exact Or.inr (Or.inl rfl)
    · exact Or.inl (fun x => by simp [projF, upd, hki])
  · by_cases hki : k = i
    · subst hki; exact Or.inr (Or.inr rfl)
    · exact Or.inl (fun x => by simp [negF, projF, upd, hki])

lemma img_initSet_sub (i : Fin 8) (vs : List (Fin 8)) (hni : i ∉ vs) :
    ∀ g, img i (initSet (i :: vs)) g → initSet vs g := by
  rintro g ⟨h, hh, rfl⟩
  rcases hh with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [rest_projF_self]; exact Or.inl rfl
    · have hki : k ≠ i := fun he => hni (he ▸ hk)
      rw [rest_projF_ne hki]; exact Or.inr (Or.inr ⟨k, hk, Or.inl rfl⟩)
  · simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · rw [rest_negF, rest_projF_self]
      exact Or.inr (Or.inl (by funext x; rfl))
    · have hki : k ≠ i := fun he => hni (he ▸ hk)
      rw [rest_negF, rest_projF_ne hki]; exact Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩)

def f1 : B8 := rest 1 fG
def f2 : B8 := rest 2 f1
def f3 : B8 := rest 3 f2
def f4 : B8 := rest 5 f3
def f5 : B8 := rest 0 f4

lemma dep_fG_1 : ∃ x, fG (upd x 1 false) ≠ fG (upd x 1 true) :=
  ⟨fun j => decide (j = 5), by decide⟩
lemma ne1_fG_1 : fG ≠ projF 1 := by
  intro h; have := congrFun h (fun j => decide (j = 6 ∨ j = 7)); simp [fG, projF] at this
lemma ne2_fG_1 : fG ≠ negF (projF 1) := by
  intro h; have := congrFun h (fun _ => false); simp [fG, negF, projF] at this

lemma dep_f1_2 : ∃ x, f1 (upd x 2 false) ≠ f1 (upd x 2 true) :=
  ⟨fun j => decide (j = 5), by decide⟩
lemma ne1_f1_2 : f1 ≠ projF 2 := by
  intro h; have := congrFun h (fun j => decide (j = 6 ∨ j = 7)); simp [f1, rest, upd, fG, projF] at this
lemma ne2_f1_2 : f1 ≠ negF (projF 2) := by
  intro h; have := congrFun h (fun _ => false); simp [f1, rest, upd, fG, negF, projF] at this

lemma dep_f2_3 : ∃ x, f2 (upd x 3 false) ≠ f2 (upd x 3 true) :=
  ⟨fun j => decide (j = 5), by decide⟩
lemma ne1_f2_3 : f2 ≠ projF 3 := by
  intro h; have := congrFun h (fun j => decide (j = 6 ∨ j = 7)); simp [f2, f1, rest, upd, fG, projF] at this
lemma ne2_f2_3 : f2 ≠ negF (projF 3) := by
  intro h; have := congrFun h (fun _ => false); simp [f2, f1, rest, upd, fG, negF, projF] at this

lemma dep_f3_5 : ∃ x, f3 (upd x 5 false) ≠ f3 (upd x 5 true) :=
  ⟨fun j => decide (j = 0), by decide⟩
lemma ne1_f3_5 : f3 ≠ projF 5 := by
  intro h; have := congrFun h (fun j => decide (j = 6 ∨ j = 7)); simp [f3, f2, f1, rest, upd, fG, projF] at this
lemma ne2_f3_5 : f3 ≠ negF (projF 5) := by
  intro h; have := congrFun h (fun _ => false); simp [f3, f2, f1, rest, upd, fG, negF, projF] at this

lemma dep_f4_0 : ∃ x, f4 (upd x 0 false) ≠ f4 (upd x 0 true) :=
  ⟨fun j => decide (j = 6), by decide⟩
lemma ne1_f4_0 : f4 ≠ projF 0 := by
  intro h; have := congrFun h (fun j => decide (j = 6 ∨ j = 7)); simp [f4, f3, f2, f1, rest, upd, fG, projF] at this
lemma ne2_f4_0 : f4 ≠ negF (projF 0) := by
  intro h; have := congrFun h (fun _ => false); simp [f4, f3, f2, f1, rest, upd, fG, negF, projF] at this

def pt3 (k : Fin 8) : Fin 8 → Bool :=
  fun j =>
    if j = 4 then k.val.testBit 0
    else if j = 6 then k.val.testBit 1
    else if j = 7 then k.val.testBit 2
    else false

def bval (b : Bool) (n : ℕ) : ℕ := if b then n else 0

def pack8 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : BitVec 8 :=
  BitVec.ofNat 8
    (bval a0 1 + bval a1 2 + bval a2 4 + bval a3 8 +
     bval a4 16 + bval a5 32 + bval a6 64 + bval a7 128)

set_option maxRecDepth 100000 in
lemma pack8_getElem : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) (i : Fin 8),
    (pack8 a0 a1 a2 a3 a4 a5 a6 a7)[i.val] = [a0, a1, a2, a3, a4, a5, a6, a7].getD i.val false := by
  decide +kernel

def mask3 (f : B8) : BitVec 8 :=
  pack8 (f (pt3 0)) (f (pt3 1)) (f (pt3 2)) (f (pt3 3))
        (f (pt3 4)) (f (pt3 5)) (f (pt3 6)) (f (pt3 7))

lemma mask3_constF_false : mask3 (constF false) = 0#8 := by decide
lemma mask3_constF_true : mask3 (constF true) = ~~~(0#8) := by decide

lemma mask3_negF (f : B8) : mask3 (negF f) = ~~~(mask3 f) := by
  ext i hi
  simp only [BitVec.getElem_not, mask3]
  have h1 := pack8_getElem (!(f (pt3 0))) (!(f (pt3 1))) (!(f (pt3 2))) (!(f (pt3 3)))
    (!(f (pt3 4))) (!(f (pt3 5))) (!(f (pt3 6))) (!(f (pt3 7))) ⟨i, hi⟩
  have h2 := pack8_getElem (f (pt3 0)) (f (pt3 1)) (f (pt3 2)) (f (pt3 3))
    (f (pt3 4)) (f (pt3 5)) (f (pt3 6)) (f (pt3 7)) ⟨i, hi⟩
  simp only [negF]
  rw [h1, h2]
  interval_cases i <;> rfl

lemma mask3_andF (u v : B8) : mask3 (andF u v) = mask3 u &&& mask3 v := by
  ext i hi
  simp only [BitVec.getElem_and, mask3]
  have h1 := pack8_getElem (u (pt3 0) && v (pt3 0)) (u (pt3 1) && v (pt3 1)) (u (pt3 2) && v (pt3 2)) (u (pt3 3) && v (pt3 3))
    (u (pt3 4) && v (pt3 4)) (u (pt3 5) && v (pt3 5)) (u (pt3 6) && v (pt3 6)) (u (pt3 7) && v (pt3 7)) ⟨i, hi⟩
  have h2 := pack8_getElem (u (pt3 0)) (u (pt3 1)) (u (pt3 2)) (u (pt3 3))
    (u (pt3 4)) (u (pt3 5)) (u (pt3 6)) (u (pt3 7)) ⟨i, hi⟩
  have h3 := pack8_getElem (v (pt3 0)) (v (pt3 1)) (v (pt3 2)) (v (pt3 3))
    (v (pt3 4)) (v (pt3 5)) (v (pt3 6)) (v (pt3 7)) ⟨i, hi⟩
  simp only [andF]
  rw [h1, h2, h3]
  interval_cases i <;> rfl

lemma mask3_proj4 : mask3 (projF 4) = 0xaa#8 := by decide
lemma mask3_proj6 : mask3 (projF 6) = 0xcc#8 := by decide
lemma mask3_proj7 : mask3 (projF 7) = 0xf0#8 := by decide
lemma mask3_f5 : mask3 f5 = 0xe8#8 := by decide

lemma not_zero_and : ∀ v : BitVec 8, ~~~(0#8) &&& v = v := by decide +kernel
lemma and_not_zero : ∀ u : BitVec 8, u &&& ~~~(0#8) = u := by decide +kernel

def M0 : List (BitVec 8) :=
  [0#8, ~~~(0#8), 0xaa#8, ~~~(0xaa#8), 0xcc#8, ~~~(0xcc#8), 0xf0#8, ~~~(0xf0#8)]

def supB (t m : BitVec 8) : Bool :=
  (m &&& t == t) && (m != ~~~(0#8))

def G1Useful : List (BitVec 8) :=
  [0x03#8, 0x05#8, 0x11#8, 0x88#8, 0xa0#8, 0xc0#8]

lemma M0_no_target : M0.all (fun m => m != 0xe8#8 && m != 0x17#8) = true := by decide
lemma M0_no_sup : M0.all (fun m => !supB 0xe8#8 m && !supB 0x17#8 m) = true := by decide
lemma G1_no_target : M0.all (fun a => M0.all (fun b => (a &&& b != 0xe8#8) && (a &&& b != 0x17#8))) = true := by
  decide +kernel
lemma G1_sup_mem : M0.all (fun a => M0.all (fun b =>
    let g := a &&& b
    if supB 0xe8#8 g || supB 0xe8#8 (~~~g) || supB 0x17#8 g || supB 0x17#8 (~~~g) then
      G1Useful.contains g
    else true)) = true := by
  decide +kernel
lemma G3_no_target : G1Useful.all (fun g1 =>
    let M1 := g1 :: ~~~g1 :: M0
    M1.all (fun a => M1.all (fun b =>
      let g2 := a &&& b
      let ok := fun x y => (x &&& y != 0xe8#8) && (x &&& y != 0x17#8)
      ok g1 g2 && ok g1 (~~~g2) && ok (~~~g1) g2 && ok (~~~g1) (~~~g2)))) = true := by
  decide +kernel

lemma mask3_initSet3 {h : B8} (hh : initSet [4, 6, 7] h) : mask3 h ∈ M0 := by
  rcases hh with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · rw [mask3_constF_false]; decide
  · rw [mask3_constF_true]; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · rw [mask3_proj4]; decide
    · rw [mask3_proj6]; decide
    · rw [mask3_proj7]; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · rw [mask3_negF, mask3_proj4]; decide
    · rw [mask3_negF, mask3_proj6]; decide
    · rw [mask3_negF, mask3_proj7]; decide

lemma and_eq_target_sup {u v t : BitVec 8} (huv : u &&& v = t) (hu : u ≠ ~~~(0#8)) (hv : v ≠ ~~~(0#8)) :
    supB t u = true ∧ supB t v = true := by
  have htu : u &&& t = t := by
    rw [← huv]; ext i hi; simp only [BitVec.getElem_and]; cases u[i] <;> cases v[i] <;> rfl
  have htv : v &&& t = t := by
    rw [← huv]; ext i hi; simp only [BitVec.getElem_and]; cases u[i] <;> cases v[i] <;> rfl
  simp only [supB, htu, htv, beq_self_eq_true, Bool.true_and, bne_iff_ne]
  exact ⟨hu, hv⟩

lemma mem_M0_no_target {m : BitVec 8} (hm : m ∈ M0) : m ≠ 0xe8#8 ∧ m ≠ 0x17#8 := by
  have h := List.all_eq_true.mp M0_no_target m hm
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h

lemma mem_M0_no_sup {m : BitVec 8} (hm : m ∈ M0) : supB 0xe8#8 m = false ∧ supB 0x17#8 m = false := by
  have h := List.all_eq_true.mp M0_no_sup m hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

lemma pair_M0_no_target {a b : BitVec 8} (ha : a ∈ M0) (hb : b ∈ M0) :
    a &&& b ≠ 0xe8#8 ∧ a &&& b ≠ 0x17#8 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp G1_no_target a ha) b hb
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h

lemma not_in_step0 {g : B8} {S : B8 → Prop} (hS : ∀ h, S h → mask3 h ∈ M0)
    (hg : S g) : mask3 g ≠ 0xe8#8 ∧ mask3 g ≠ 0x17#8 :=
  mem_M0_no_target (hS g hg)

lemma not_in_step1 {g : B8} {S : B8 → Prop} (hS : ∀ h, S h → mask3 h ∈ M0)
    (hR : Reach 1 S g) : mask3 g ≠ 0xe8#8 ∧ mask3 g ≠ 0x17#8 := by
  rcases hR with h0 | ⟨u, v, hu, hv, hg⟩
  · exact not_in_step0 hS h0
  · rcases hg with rfl | rfl | hg
    · rw [mask3_andF]; exact pair_M0_no_target (hS u hu) (hS v hv)
    · rw [mask3_negF, mask3_andF]
      have hp := pair_M0_no_target (hS u hu) (hS v hv)
      refine ⟨?_, ?_⟩
      · intro he; apply hp.2
        have := congrArg (~~~·) he
        rw [BitVec.not_not] at this
        exact this.trans (by decide)
      · intro he; apply hp.1
        have := congrArg (~~~·) he
        rw [BitVec.not_not] at this
        exact this.trans (by decide)
    · exact not_in_step0 hS hg

lemma not_and_target_of_pair {u v g1 t : BitVec 8}
    (ht : t = 0xe8#8 ∨ t = 0x17#8)
    (hg1_ne : g1 ≠ 0xe8#8 ∧ g1 ≠ 0x17#8)
    (hu : u = g1 ∨ u = ~~~g1 ∨ u ∈ M0)
    (hv : v = g1 ∨ v = ~~~g1 ∨ v ∈ M0) : u &&& v ≠ t := by
  intro huv
  have hnt0 : t ≠ 0#8 := by rcases ht with rfl | rfl <;> decide
  have h1_ne : ~~~g1 ≠ 0xe8#8 ∧ ~~~g1 ≠ 0x17#8 := by
    refine ⟨fun h => hg1_ne.2 ?_, fun h => hg1_ne.1 ?_⟩
    · have := congrArg (~~~·) h; rw [BitVec.not_not] at this; exact this.trans (by decide)
    · have := congrArg (~~~·) h; rw [BitVec.not_not] at this; exact this.trans (by decide)
  have hne_all : ∀ x, (x = g1 ∨ x = ~~~g1 ∨ x ∈ M0) → x ≠ t := by
    intro x hx
    rcases hx with rfl | rfl | hx
    · rcases ht with rfl | rfl; exact hg1_ne.1; exact hg1_ne.2
    · rcases ht with rfl | rfl; exact h1_ne.1; exact h1_ne.2
    · have := mem_M0_no_target hx; rcases ht with rfl | rfl; exact this.1; exact this.2
  have hun : u ≠ ~~~(0#8) := by
    intro h; rw [h, not_zero_and] at huv; exact hne_all v hv huv
  have hvn : v ≠ ~~~(0#8) := by
    intro h; rw [h, and_not_zero] at huv; exact hne_all u hu huv
  have ⟨hsu, hsv⟩ := and_eq_target_sup huv hun hvn
  have hu' : u = g1 ∨ u = ~~~g1 := by
    rcases hu with h | h | hm
    · exact Or.inl h
    · exact Or.inr h
    · have hns := mem_M0_no_sup hm
      rcases ht with rfl | rfl
      · rw [hns.1] at hsu; cases hsu
      · rw [hns.2] at hsu; cases hsu
  have hv' : v = g1 ∨ v = ~~~g1 := by
    rcases hv with h | h | hm
    · exact Or.inl h
    · exact Or.inr h
    · have hns := mem_M0_no_sup hm
      rcases ht with rfl | rfl
      · rw [hns.1] at hsv; cases hsv
      · rw [hns.2] at hsv; cases hsv
  rcases hu' with hu1 | hu1 <;> rcases hv' with hv1 | hv1 <;> rw [hu1, hv1] at huv
  · rw [BitVec.and_self] at huv; exact hne_all g1 (Or.inl rfl) huv
  · rw [BitVec.and_not_self] at huv; exact hnt0 huv.symm
  · rw [BitVec.not_and_self] at huv; exact hnt0 huv.symm
  · rw [BitVec.and_self] at huv; exact hne_all (~~~g1) (Or.inr (Or.inl rfl)) huv

lemma not_in_step2 {g : B8} {S : B8 → Prop} (hS : ∀ h, S h → mask3 h ∈ M0)
    (hR : Reach 2 S g) : mask3 g ≠ 0xe8#8 ∧ mask3 g ≠ 0x17#8 := by
  rcases hR with h1 | ⟨u1, v1, hu1, hv1, hnext⟩
  · exact not_in_step1 hS h1
  · rcases hnext with h0 | ⟨u2, v2, hu2, hv2, hg⟩
    · exact not_in_step1 hS (Or.inr ⟨u1, v1, hu1, hv1, h0⟩)
    · have hg1_ne := pair_M0_no_target (hS u1 hu1) (hS v1 hv1)
      have hS1 : ∀ h, addPair S (andF u1 v1) h →
          mask3 h = mask3 u1 &&& mask3 v1 ∨ mask3 h = ~~~(mask3 u1 &&& mask3 v1) ∨ mask3 h ∈ M0 := by
        intro h hh
        rcases hh with rfl | rfl | hh
        · exact Or.inl (mask3_andF u1 v1)
        · exact Or.inr (Or.inl (by rw [mask3_negF, mask3_andF]))
        · exact Or.inr (Or.inr (hS h hh))
      have hg2_ne : mask3 u2 &&& mask3 v2 ≠ 0xe8#8 ∧ mask3 u2 &&& mask3 v2 ≠ 0x17#8 :=
        ⟨not_and_target_of_pair (Or.inl rfl) hg1_ne (hS1 u2 hu2) (hS1 v2 hv2),
         not_and_target_of_pair (Or.inr rfl) hg1_ne (hS1 u2 hu2) (hS1 v2 hv2)⟩
      rcases hg with rfl | rfl | hg
      · rw [mask3_andF]; exact hg2_ne
      · rw [mask3_negF, mask3_andF]
        refine ⟨fun he => hg2_ne.2 ?_, fun he => hg2_ne.1 ?_⟩
        · have := congrArg (~~~·) he; rw [BitVec.not_not] at this; exact this.trans (by decide)
        · have := congrArg (~~~·) he; rw [BitVec.not_not] at this; exact this.trans (by decide)
      · exact not_in_step1 hS (Or.inr ⟨u1, v1, hu1, hv1, hg⟩)

lemma G3_unpack {g1 a b : BitVec 8} (hg1 : g1 ∈ G1Useful)
    (ha : a ∈ g1 :: ~~~g1 :: M0) (hb : b ∈ g1 :: ~~~g1 :: M0) :
    let g2 := a &&& b
    (g1 &&& g2 ≠ 0xe8#8 ∧ g1 &&& g2 ≠ 0x17#8) ∧
    (g1 &&& ~~~g2 ≠ 0xe8#8 ∧ g1 &&& ~~~g2 ≠ 0x17#8) ∧
    (~~~g1 &&& g2 ≠ 0xe8#8 ∧ ~~~g1 &&& g2 ≠ 0x17#8) ∧
    (~~~g1 &&& ~~~g2 ≠ 0xe8#8 ∧ ~~~g1 &&& ~~~g2 ≠ 0x17#8) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp G3_no_target g1 hg1) a ha) b hb
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma G1_sup_useful {a b : BitVec 8} (ha : a ∈ M0) (hb : b ∈ M0)
    (hcond : (supB 0xe8#8 (a &&& b) || supB 0xe8#8 (~~~(a &&& b)) || supB 0x17#8 (a &&& b) || supB 0x17#8 (~~~(a &&& b))) = true) :
    a &&& b ∈ G1Useful := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp G1_sup_mem a ha) b hb
  dsimp only at h
  rw [hcond] at h
  simp only [↓reduceIte, List.contains_eq_mem] at h
  exact of_decide_eq_true h

lemma not_reach3_f5 : ¬ Reach 3 (initSet [4, 6, 7]) f5 := by
  intro hR
  have hS0 : ∀ h, initSet [4, 6, 7] h → mask3 h ∈ M0 := fun _ hh => mask3_initSet3 hh
  rcases hR with h2 | ⟨u1, v1, hu1, hv1, hnext1⟩
  · exact (not_in_step2 hS0 h2).1 mask3_f5
  · rcases hnext1 with h1 | ⟨u2, v2, hu2, hv2, hnext2⟩
    · exact (not_in_step2 hS0 (Or.inr ⟨u1, v1, hu1, hv1, h1⟩)).1 mask3_f5
    · rcases hnext2 with h0 | ⟨u3, v3, hu3, hv3, hg⟩
      · exact (not_in_step2 hS0 (Or.inr ⟨u1, v1, hu1, hv1, Or.inr ⟨u2, v2, hu2, hv2, h0⟩⟩)).1 mask3_f5
      · set g1 := mask3 u1 &&& mask3 v1
        set g2 := mask3 u2 &&& mask3 v2
        have hS1 : ∀ h, addPair (initSet [4, 6, 7]) (andF u1 v1) h → mask3 h ∈ g1 :: ~~~g1 :: M0 := by
          intro h hh
          rcases hh with rfl | rfl | hh
          · rw [mask3_andF]; exact List.mem_cons_self ..
          · rw [mask3_negF, mask3_andF]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hS0 h hh))
        have hS2 : ∀ h, addPair (addPair (initSet [4, 6, 7]) (andF u1 v1)) (andF u2 v2) h →
            mask3 h = g2 ∨ mask3 h = ~~~g2 ∨ mask3 h = g1 ∨ mask3 h = ~~~g1 ∨ mask3 h ∈ M0 := by
          intro h hh
          rcases hh with rfl | rfl | hh
          · exact Or.inl (mask3_andF u2 v2)
          · exact Or.inr (Or.inl (by rw [mask3_negF, mask3_andF]))
          · have hm := hS1 h hh
            simp only [List.mem_cons] at hm
            rcases hm with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        have hne2 : ∀ h, addPair (addPair (initSet [4, 6, 7]) (andF u1 v1)) (andF u2 v2) h →
            mask3 h ≠ 0xe8#8 ∧ mask3 h ≠ 0x17#8 :=
          fun h hh => not_in_step2 hS0 (Or.inr ⟨u1, v1, hu1, hv1, Or.inr ⟨u2, v2, hu2, hv2, hh⟩⟩)
        have ht3 : mask3 u3 &&& mask3 v3 = 0xe8#8 ∨ mask3 u3 &&& mask3 v3 = 0x17#8 := by
          rcases hg with he | he | hg
          · left; rw [← mask3_andF, ← he]; exact mask3_f5
          · right
            have hmf := mask3_f5
            rw [he, mask3_negF, mask3_andF] at hmf
            have := congrArg (~~~·) hmf
            rw [BitVec.not_not] at this
            exact this.trans (by decide)
          · exact absurd mask3_f5 (hne2 f5 hg).1
        have hne_g2 : g2 ≠ 0xe8#8 ∧ g2 ≠ 0x17#8 := by
          have := hne2 (andF u2 v2) (Or.inl rfl); rwa [mask3_andF] at this
        have hne_g1 : g1 ≠ 0xe8#8 ∧ g1 ≠ 0x17#8 := pair_M0_no_target (hS0 u1 hu1) (hS0 v1 hv1)
        rcases ht3 with huv | huv
        · have hun : mask3 u3 ≠ ~~~(0#8) := by
            intro h; rw [h, not_zero_and] at huv; exact (hne2 v3 hv3).1 huv
          have hvn : mask3 v3 ≠ ~~~(0#8) := by
            intro h; rw [h, and_not_zero] at huv; exact (hne2 u3 hu3).1 huv
          have ⟨hsu, hsv⟩ := and_eq_target_sup huv hun hvn
          have hu' : mask3 u3 = g2 ∨ mask3 u3 = ~~~g2 ∨ mask3 u3 = g1 ∨ mask3 u3 = ~~~g1 := by
            rcases hS2 u3 hu3 with h | h | h | h | hm
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · rw [(mem_M0_no_sup hm).1] at hsu; cases hsu
          have hv' : mask3 v3 = g2 ∨ mask3 v3 = ~~~g2 ∨ mask3 v3 = g1 ∨ mask3 v3 = ~~~g1 := by
            rcases hS2 v3 hv3 with h | h | h | h | hm
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · rw [(mem_M0_no_sup hm).1] at hsv; cases hsv
          have hcross : (mask3 u3 = g1 ∨ mask3 u3 = ~~~g1) ∧ (mask3 v3 = g2 ∨ mask3 v3 = ~~~g2) ∨
              (mask3 u3 = g2 ∨ mask3 u3 = ~~~g2) ∧ (mask3 v3 = g1 ∨ mask3 v3 = ~~~g1) := by
            rcases hu' with h1 | h1 | h1 | h1 <;> rcases hv' with h2 | h2 | h2 | h2
            · rw [h1, h2, BitVec.and_self] at huv; exact absurd huv hne_g2.1
            · rw [h1, h2, BitVec.and_not_self] at huv; exact absurd huv (by decide)
            · exact Or.inr ⟨Or.inl h1, Or.inl h2⟩
            · exact Or.inr ⟨Or.inl h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.not_and_self] at huv; exact absurd huv (by decide)
            · rw [h1, h2, BitVec.and_self] at huv
              have := congrArg (~~~·) huv; rw [BitVec.not_not] at this
              exact absurd (this.trans (by decide)) hne_g2.2
            · exact Or.inr ⟨Or.inr h1, Or.inl h2⟩
            · exact Or.inr ⟨Or.inr h1, Or.inr h2⟩
            · exact Or.inl ⟨Or.inl h1, Or.inl h2⟩
            · exact Or.inl ⟨Or.inl h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.and_self] at huv; exact absurd huv hne_g1.1
            · rw [h1, h2, BitVec.and_not_self] at huv; exact absurd huv (by decide)
            · exact Or.inl ⟨Or.inr h1, Or.inl h2⟩
            · exact Or.inl ⟨Or.inr h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.not_and_self] at huv; exact absurd huv (by decide)
            · rw [h1, h2, BitVec.and_self] at huv
              have := congrArg (~~~·) huv; rw [BitVec.not_not] at this
              exact absurd (this.trans (by decide)) hne_g1.2
          have hg1_sup : supB 0xe8#8 g1 = true ∨ supB 0xe8#8 (~~~g1) = true := by
            rcases hcross with ⟨h1 | h1, _⟩ | ⟨_, h1 | h1⟩
            · left; rwa [← h1]
            · right; rwa [← h1]
            · left; rwa [← h1]
            · right; rwa [← h1]
          have hg1_mem : g1 ∈ G1Useful := G1_sup_useful (hS0 u1 hu1) (hS0 v1 hv1) (by rcases hg1_sup with hs | hs <;> simp [g1, hs])
          obtain ⟨⟨h11a, _⟩, ⟨h12a, _⟩, ⟨h21a, _⟩, ⟨h22a, _⟩⟩ := G3_unpack hg1_mem (hS1 u2 hu2) (hS1 v2 hv2)
          rcases hcross with ⟨h1 | h1, h2 | h2⟩ | ⟨h2 | h2, h1 | h1⟩
          · rw [h1, h2] at huv; exact h11a huv
          · rw [h1, h2] at huv; exact h12a huv
          · rw [h1, h2] at huv; exact h21a huv
          · rw [h1, h2] at huv; exact h22a huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h11a huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h21a huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h12a huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h22a huv
        · have hun : mask3 u3 ≠ ~~~(0#8) := by
            intro h; rw [h, not_zero_and] at huv; exact (hne2 v3 hv3).2 huv
          have hvn : mask3 v3 ≠ ~~~(0#8) := by
            intro h; rw [h, and_not_zero] at huv; exact (hne2 u3 hu3).2 huv
          have ⟨hsu, hsv⟩ := and_eq_target_sup huv hun hvn
          have hu' : mask3 u3 = g2 ∨ mask3 u3 = ~~~g2 ∨ mask3 u3 = g1 ∨ mask3 u3 = ~~~g1 := by
            rcases hS2 u3 hu3 with h | h | h | h | hm
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · rw [(mem_M0_no_sup hm).2] at hsu; cases hsu
          have hv' : mask3 v3 = g2 ∨ mask3 v3 = ~~~g2 ∨ mask3 v3 = g1 ∨ mask3 v3 = ~~~g1 := by
            rcases hS2 v3 hv3 with h | h | h | h | hm
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · rw [(mem_M0_no_sup hm).2] at hsv; cases hsv
          have hcross : (mask3 u3 = g1 ∨ mask3 u3 = ~~~g1) ∧ (mask3 v3 = g2 ∨ mask3 v3 = ~~~g2) ∨
              (mask3 u3 = g2 ∨ mask3 u3 = ~~~g2) ∧ (mask3 v3 = g1 ∨ mask3 v3 = ~~~g1) := by
            rcases hu' with h1 | h1 | h1 | h1 <;> rcases hv' with h2 | h2 | h2 | h2
            · rw [h1, h2, BitVec.and_self] at huv; exact absurd huv hne_g2.2
            · rw [h1, h2, BitVec.and_not_self] at huv; exact absurd huv (by decide)
            · exact Or.inr ⟨Or.inl h1, Or.inl h2⟩
            · exact Or.inr ⟨Or.inl h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.not_and_self] at huv; exact absurd huv (by decide)
            · rw [h1, h2, BitVec.and_self] at huv
              have := congrArg (~~~·) huv; rw [BitVec.not_not] at this
              exact absurd (this.trans (by decide)) hne_g2.1
            · exact Or.inr ⟨Or.inr h1, Or.inl h2⟩
            · exact Or.inr ⟨Or.inr h1, Or.inr h2⟩
            · exact Or.inl ⟨Or.inl h1, Or.inl h2⟩
            · exact Or.inl ⟨Or.inl h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.and_self] at huv; exact absurd huv hne_g1.2
            · rw [h1, h2, BitVec.and_not_self] at huv; exact absurd huv (by decide)
            · exact Or.inl ⟨Or.inr h1, Or.inl h2⟩
            · exact Or.inl ⟨Or.inr h1, Or.inr h2⟩
            · rw [h1, h2, BitVec.not_and_self] at huv; exact absurd huv (by decide)
            · rw [h1, h2, BitVec.and_self] at huv
              have := congrArg (~~~·) huv; rw [BitVec.not_not] at this
              exact absurd (this.trans (by decide)) hne_g1.1
          have hg1_sup : supB 0x17#8 g1 = true ∨ supB 0x17#8 (~~~g1) = true := by
            rcases hcross with ⟨h1 | h1, _⟩ | ⟨_, h1 | h1⟩
            · left; rwa [← h1]
            · right; rwa [← h1]
            · left; rwa [← h1]
            · right; rwa [← h1]
          have hg1_mem : g1 ∈ G1Useful := G1_sup_useful (hS0 u1 hu1) (hS0 v1 hv1) (by rcases hg1_sup with hs | hs <;> simp [g1, hs])
          obtain ⟨⟨_, h11b⟩, ⟨_, h12b⟩, ⟨_, h21b⟩, ⟨_, h22b⟩⟩ := G3_unpack hg1_mem (hS1 u2 hu2) (hS1 v2 hv2)
          rcases hcross with ⟨h1 | h1, h2 | h2⟩ | ⟨h2 | h2, h1 | h1⟩
          · rw [h1, h2] at huv; exact h11b huv
          · rw [h1, h2] at huv; exact h12b huv
          · rw [h1, h2] at huv; exact h21b huv
          · rw [h1, h2] at huv; exact h22b huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h11b huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h21b huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h12b huv
          · rw [h2, h1, BitVec.and_comm] at huv; exact h22b huv

lemma lower_bound_nonNot (gates : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hf : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = fG x) :
    9 ≤ nonNotCount gates := by
  let initW : List B8 := List.ofFn projF
  let S0 := initSet [1, 2, 3, 5, 0, 4, 6, 7]
  have hW0 : ∀ w ∈ initW, S0 w := by
    intro w hw
    simp only [initW, List.mem_ofFn] at hw
    rcases hw with ⟨k, rfl⟩
    refine Or.inr (Or.inr ⟨k, ?_, Or.inl rfl⟩)
    fin_cases k <;> decide
  have hR0 : Reach (nonNotCount gates) S0 fG := by
    have hfun : (evalWires gates initW).getD o (constF false) = fG := by
      funext x
      have h1 := hf x
      rw [← h1]
      unfold Circuit.eval Circuit.wires
      have hmap := evalWires_map gates initW x
      have hinit : initW.map (fun f => f x) = List.ofFn x := by
        simp [initW, projF]
      rw [hinit] at hmap
      rw [← hmap]
      by_cases ho : o < (evalWires gates initW).length
      · simp [List.getD_eq_getElem?_getD, ho]
      · have hge : (evalWires gates initW).length ≤ o := Nat.le_of_not_lt ho
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, constF]
    rw [← hfun]
    by_cases ho : o < (evalWires gates initW).length
    · rw [List.getD_eq_getElem _ _ ho]
      exact evalWires_reach gates initW S0 (closed_initSet _) hW0 hg _ (List.getElem_mem ho)
    · have hge : (evalWires gates initW).length ≤ o := Nat.le_of_not_lt ho
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      simp only [Option.getD_none]
      exact Reach_mono (Nat.zero_le _) (fun _ h => h) (closed_initSet _).1
  obtain ⟨b1, hb1, hR1⟩ := elim_var 1 (closed_initSet _) (initSet_inv 1 _) dep_fG_1 ne1_fG_1 ne2_fG_1 hR0
  have hR1' : Reach b1 (initSet [2, 3, 5, 0, 4, 6, 7]) f1 :=
    Reach_mono (Nat.le_refl b1) (img_initSet_sub 1 _ (by decide)) hR1
  obtain ⟨b2, hb2, hR2⟩ := elim_var 2 (closed_initSet _) (initSet_inv 2 _) dep_f1_2 ne1_f1_2 ne2_f1_2 hR1'
  have hR2' : Reach b2 (initSet [3, 5, 0, 4, 6, 7]) f2 :=
    Reach_mono (Nat.le_refl b2) (img_initSet_sub 2 _ (by decide)) hR2
  obtain ⟨b3, hb3, hR3⟩ := elim_var 3 (closed_initSet _) (initSet_inv 3 _) dep_f2_3 ne1_f2_3 ne2_f2_3 hR2'
  have hR3' : Reach b3 (initSet [5, 0, 4, 6, 7]) f3 :=
    Reach_mono (Nat.le_refl b3) (img_initSet_sub 3 _ (by decide)) hR3
  obtain ⟨b4, hb4, hR4⟩ := elim_var 5 (closed_initSet _) (initSet_inv 5 _) dep_f3_5 ne1_f3_5 ne2_f3_5 hR3'
  have hR4' : Reach b4 (initSet [0, 4, 6, 7]) f4 :=
    Reach_mono (Nat.le_refl b4) (img_initSet_sub 5 _ (by decide)) hR4
  obtain ⟨b5, hb5, hR5⟩ := elim_var 0 (closed_initSet _) (initSet_inv 0 _) dep_f4_0 ne1_f4_0 ne2_f4_0 hR4'
  have hR5' : Reach b5 (initSet [4, 6, 7]) f5 :=
    Reach_mono (Nat.le_refl b5) (img_initSet_sub 0 _ (by decide)) hR5
  have hb5_ge : 4 ≤ b5 := by
    by_contra hlt
    have hle3 : b5 ≤ 3 := by omega
    exact not_reach3_f5 (Reach_mono hle3 (fun _ h => h) hR5')
  omega

theorem main_proof :
    ∀ (gates : List Gate) (o : ℕ),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → i = j) →
      (∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x) →
      ∃ (gates' : List Gate) (o' : ℕ),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = target x := by
  intro gates o hg _ hf
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have h9 : 9 ≤ nonNotCount gates :=
      lower_bound_nonNot gates o hg (fun x => (hf x).trans (target_eq_fG x))
    have h10 : 10 ≤ gates.length := by
      have := nonNotCount_lt_length hnot
      omega
    refine ⟨CC, 17, CC_valid, h10, fun x => (CC_eval x).trans (target_eq_fG x).symm⟩
  · refine ⟨gates, o, ?_, le_rfl, hf⟩
    intro g hgm
    obtain ⟨hop, hlen⟩ := hg g hgm
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd ⟨g, hgm, h3⟩ hnot

end PEqualNP.Outside.L_meta_120442

theorem PEqualNP.Outside.L_meta_120442 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) :=
  PEqualNP.Outside.L_meta_120442.main_proof

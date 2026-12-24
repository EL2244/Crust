import Refine.MoulinMajority.Proof.Rounds
open Moulin MoulinMajority
/-! # Programs side by side over a list, and one step of many comparisons -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof
variable {S α β ι : Type}

theorem Unrolls.pure_par {q : Program S β} {c k} (a : α) (h : Unrolls q c k) :
    Unrolls ((pure a : Program S α).par q) c fun r => (pure a : Program S α).par (k r) := by
  simpa only [Moulin.pure_par] using h.map (a, ·)
theorem Unrolls.par_pure {p : Program S α} {c k} (h : Unrolls p c k) (b : β) :
    Unrolls (p.par (pure b)) c fun r => (k r).par (pure b) := by
  simpa only [Moulin.par_pure] using h.map (·, b)
theorem pure_par_pure (a : α) (b : β) : (pure a : Program S α).par (pure b) = pure (a, b) := rfl
theorem sideBy_pure (l : List ι) (f : ι → α) : sideBy (l.map fun x => (pure (f x) : Program S α)) = pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, sideBy, List.foldr_cons, ← sideBy, ih]; rfl
/-- Each item with its piece of the results, where n gives the length of each piece. -/
def cutFor (n : ι → ℕ) : List ι → List α → List (ι × List α)
  | [], _ => []
  | x :: l, r => (x, r.take (n x)) :: cutFor n l (r.drop (n x))
theorem opens_list {l : List ι} (hl : l ≠ []) (p : ι → Program S α) (c : ι → List (Relation S))
    (k : ι → List (Fp × S) → Program S α) (h : ∀ x ∈ l, Unrolls (p x) (c x) (k x)) :
    Unrolls (sideBy (l.map p)) (l.flatMap c) fun r => sideBy ((cutFor (fun x => (c x).length) l r).map fun y => k y.1 y.2) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    have hx := h x (by simp)
    by_cases e : l = []
    · subst e
      refine (((hx.par_pure []).map fun z => z.1 :: z.2).of_eq (by simp)).congr fun r hr => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hr
      simp only [cutFor, List.map_cons, List.map_nil, sideBy, List.foldr_cons, List.foldr_nil]
      rw [List.take_of_length_le hr.le]
    · exact (hx.par (ih e fun y hy => h y (by simp [hy]))).map fun z => z.1 :: z.2
theorem cutFor_map {γ : Type} (n : ι → ℕ) (f : α → γ) : ∀ (l : List ι) (r : List α),
    cutFor n l (r.map f) = (cutFor n l r).map fun y => (y.1, y.2.map f)
  | [], _ => rfl
  | x :: l, r => by simp only [cutFor, List.map_cons, ← List.map_drop, ← List.map_take, cutFor_map n f l]
/-- n programs that each show m claims. -/
theorem opens_all_same [Zero α] {n m : ℕ} (hn : 0 < n) {p : ℕ → Program S α} {c : ℕ → List (Relation S)}
    {k : ℕ → List (Fp × S) → Program S α} (h : ∀ i < n, Unrolls (p i) (c i) (k i)) (hm : ∀ i < n, (c i).length = m) :
    Unrolls (all n p) ((List.range n).flatMap c) fun r => all n fun i => k i ((r.drop (m * i)).take m) :=
  (opens_all hn h).congr fun r _ => all_congr fun i hi => by
    rw [piece_congr r (len' := fun _ => m) fun j hj => hm j (by omega), piece_same]
theorem length_flatMap_same {γ : Type} {n m : ℕ} {c : ℕ → List γ} (hm : ∀ i < n, (c i).length = m) :
    ((List.range n).flatMap c).length = m * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih fun i hi => hm i (by omega)]; simp [hm n, Nat.mul_succ]

variable [AddCommGroup S] [Module Fp S] [One S]
theorem heldOf_piece (r : List (Fp × S)) (a m i : ℕ) (h : i < m) : heldOf ((r.drop a).take m) i = heldOf r (a + i) := by
  simp [heldOf, List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem shownOf_piece (r : List (Fp × S)) (a m i : ℕ) (h : i < m) : shownOf ((r.drop a).take m) i = shownOf r (a + i) := by
  simp [shownOf, List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem heldOf_take (r : List (Fp × S)) (m i : ℕ) (h : i < m) : heldOf (r.take m) i = heldOf r i := by
  simpa using heldOf_piece r 0 m i h
theorem shownOf_take (r : List (Fp × S)) (m i : ℕ) (h : i < m) : shownOf (r.take m) i = shownOf r i := by
  simpa using shownOf_piece r 0 m i h
theorem heldOf_drop (r : List (Fp × S)) (a i : ℕ) : heldOf (r.drop a) i = heldOf r (a + i) := by
  simp [heldOf, List.getD_eq_getElem?_getD]
theorem shownOf_drop (r : List (Fp × S)) (a i : ℕ) : shownOf (r.drop a) i = shownOf r (a + i) := by
  simp [shownOf, List.getD_eq_getElem?_getD]
theorem opens_rounds (n : ℕ) (l : List (S × S)) (h : 2 ≤ l.length) :
    Unrolls (mergeRounds (n + 1) l) (roundClaims l) fun r => mergeRounds n (roundNext l (r.map (·.2))) := (opens_round l h).bind _
/-- One step of all comparisons: each takes its piece of the products. -/
def joinAll (L : List (List (S × S))) (r : List S) : List (List (S × S)) :=
  (cutFor (fun l => l.length - 1) L r).map fun y => roundNext y.1 y.2
theorem opens_tests {n : ℕ} {L : List (List (S × S))} (hL : L ≠ []) (h : ∀ l ∈ L, 2 ≤ l.length) (f : List (S × S) → α) :
    Unrolls (sideBy (L.map fun l => f <$> mergeRounds (n + 1) l)) (L.flatMap roundClaims)
      fun r => sideBy ((joinAll L (r.map (·.2))).map fun l => f <$> mergeRounds n l) := by
  refine (opens_list hL _ roundClaims (fun l r => f <$> mergeRounds n (roundNext l (r.map (·.2))))
    fun l hl => (opens_rounds n l (h l hl)).map f).congr fun r _ => ?_
  simp only [joinAll, cutFor_map, List.map_map, roundClaims_length]; rfl
theorem joinAll_lengths : ∀ (L : List (List (S × S))) (r : List S),
    (joinAll L r).map List.length = L.map fun l => l.length - l.length / 2
  | [], _ => rfl
  | l :: L, r => by
    have := joinAll_lengths L (r.drop (l.length - 1))
    simp only [joinAll, cutFor, List.map_cons, roundNext_length] at this ⊢
    rw [this]
theorem tests_length (L : List (List (S × S))) : (L.flatMap roundClaims).length = (L.map fun l => l.length - 1).sum := by
  rw [List.length_flatMap]; simp only [roundClaims_length, roundCount]
end Refine.Moulin

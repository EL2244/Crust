import Refine.MoulinHelped.Proof.Rounds
import MoulinHelped.Model.Party
open Moulin MoulinHelped
/-! # The masks of a round's claims, and one step of the shows -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type}

/-- The count of claims under a mask of the deal b. -/
def masksIn (b : Bool) (l : List (Relation Affine)) : ℕ := l.countP (·.mask = some b)
theorem masksIn_append (b : Bool) (l l' : List (Relation Affine)) : masksIn b (l ++ l') = masksIn b l + masksIn b l' := List.countP_append
theorem masksIn_le (b : Bool) (l : List (Relation Affine)) : masksIn b l ≤ l.length := List.countP_le_length
theorem masksIn_claimList (b : Bool) (m : Option Bool) (n : ℕ) (p : Pairs Affine) (v : ℕ → Affine) :
    masksIn b (claimList m n p v) = if m = some b then n else 0 := by
  unfold masksIn claimList
  rw [List.countP_map]
  split
  · next h => rw [List.countP_eq_length.2 (by simp [h])]; simp
  · next h => exact List.countP_eq_zero.2 (by simp [h])
theorem masksIn_all {b : Bool} {m : Option Bool} {l : List (Relation Affine)} (h : ∀ c ∈ l, c.mask = m) :
    masksIn b l = if m = some b then l.length else 0 := by
  unfold masksIn
  split
  · next e => exact List.countP_eq_length.2 fun c hc => by simp [h c hc, e]
  · next e => exact List.countP_eq_zero.2 fun c hc => by simp [h c hc, e]
theorem assign_snd : ∀ (l : List (Relation Affine)) (a : Bool → ℕ) (b : Bool), (assign l a).2 b = a b + masksIn b l
  | [], _, _ => rfl
  | c :: l, a, b => by
    rw [assign, assign_snd l, masksIn, masksIn, List.countP_cons]
    by_cases h : c.mask = some b <;> simp [h]; omega
theorem assign_length : ∀ (l : List (Relation Affine)) (a : Bool → ℕ), (assign l a).1.length = l.length
  | [], _ => rfl
  | c :: l, a => by rw [assign, List.length_cons, assign_length l, List.length_cons]
theorem assign_append : ∀ (l l' : List (Relation Affine)) (a : Bool → ℕ),
    assign (l ++ l') a = ((assign l a).1 ++ (assign l' (assign l a).2).1, (assign l' (assign l a).2).2)
  | [], _, _ => rfl
  | c :: l, l', a => by simp only [List.cons_append, assign, assign_append l l']
/-- The mask of claim number j. -/
def maskAt (l : List (Relation Affine)) (a : Bool → ℕ) (j : ℕ) : Affine := (assign l a).1.getD j 0
theorem maskAt_eq (l : List (Relation Affine)) (a : Bool → ℕ) {j : ℕ} (h : j < l.length) :
    maskAt l a j = l[j].mask.elim 0 fun b => cell b (a b + masksIn b (l.take j)) := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
  have hl : (assign (l.take j) a).1.length = j := by rw [assign_length, List.length_take]; omega
  conv_lhs => rw [maskAt, e, assign_append]
  rw [List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self, assign]
  simp only [List.getD_cons_zero, assign_snd]
/-- The claims less their masks, the values that a reply shows for them, and the results that the program reads. -/
def lessMasks (c : List (Relation Affine)) (a : Bool → ℕ) : List (List (Affine × Affine) × Affine) :=
  List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c a).1
def shownBySum (n : ℕ) (r : Broadcast G) : List Fp := (List.range n).map fun j => (r.sum j).1
def resultsOf (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) : List (Fp × Affine) :=
  List.zipWith (fun m y => (y, m + y • (1 : Affine))) (assign c a).1 (shownBySum c.length r)
theorem lessMasks_length (c : List (Relation Affine)) (a : Bool → ℕ) : (lessMasks c a).length = c.length := by
  simp [lessMasks, assign_length]
theorem resultsOf_length (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) : (resultsOf c a r).length = c.length := by
  simp [resultsOf, assign_length, shownBySum]
theorem resultsOf_getD (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) {j : ℕ} (h : j < c.length) :
    (resultsOf c a r).getD j 0 = ((r.sum j).1, maskAt c a j + (r.sum j).1 • (1 : Affine)) := by
  rw [List.getD_eq_getElem _ _ (by rw [resultsOf_length]; exact h), maskAt, List.getD_eq_getElem _ _ (by rw [assign_length]; exact h)]
  simp [resultsOf, shownBySum]
theorem shownOf_results (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) {j : ℕ} (h : j < c.length) :
    shownOf (resultsOf c a r) j = (r.sum j).1 := by rw [shownOf, resultsOf_getD c a r h]
theorem heldOf_results (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) {j : ℕ} (h : j < c.length) :
    heldOf (resultsOf c a r) j = maskAt c a j + (r.sum j).1 • (1 : Affine) := by rw [heldOf, resultsOf_getD c a r h]
/-- The sum that a party sends for the claims c in round n. -/
def showSum (P : Plan) (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (c : List (Relation Affine)) (a : Bool → ℕ) (o : PartyState G) : MoulinMajority.Vals :=
  o.padded t i n c.length fun j => (lessMasks c a)[j]?.elim 0 (onPoints (P.eval t i o))
/-- One round of the shows, where the program shows the claims c and goes on as k. -/
theorem shows_opens (P : Plan) (t : MoulinHelped.Task G) (i : Party G) {p : Program Affine β} {c k} (h : Unrolls p c k) (a : Bool → ℕ) (seen : List OpenedRelation)
    (n : ℕ) (x : PartyState G → Message G) : P.openings t i p a seen n x = .send { body := fun o => { x o with sum := showSum P t i n c a o } } fun r _ =>
      P.openings t i (k (resultsOf c a r)) (assign c a).2 (seen ++ (lessMasks c a).zip (shownBySum c.length r)) (n + 1) fun _ => {} := by
  obtain ⟨k', rfl, h⟩ := h
  have e := lessMasks_length c a
  rw [Plan.openings]
  congr 1
  · simp only [showSum]; unfold lessMasks at e ⊢; rw [e]
  · funext r _
    rw [← h _ (resultsOf_length c a r)]
    unfold lessMasks at e ⊢
    simp only [e]; rfl
end Refine.Helped

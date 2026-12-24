import RobustTools.Proof.Blame
import RobustTools.Witness.Words
/-! # The steps after a check that fails, at work

Four holders have the points 1 to 4 modulo 7, and holder 0 is corrupt. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Polynomial Places
open SeedEngine (Points Slots Triple signed lag)

namespace Search
/-- The basic wires `X` and `X + 1`. -/
def basics (b : Bool) (l : Fin 4) : ZMod 7 := four.x l + if b then 0 else 1
/-- The wire `(X + (X + 1)) + X`, cut in two levels. -/
def wire : Cut (ZMod 7) Bool := .sum 0 2 1 ![.sum 0 2 1 ![.basic true, .basic false], .basic true]
/-- True claims, but holder 0 adds one along the path to the wire `X + 1`, so that its claims add up at each cut. -/
def said (path : List ℕ) (l : Fin 4) : ZMod 7 :=
  (if path = [] then 3 * four.x l + 1 else if path = [0] then 2 * four.x l + 1 else if path = [1, 0] then four.x l + 1 else four.x l) +
    if l = 0 ∧ (path = [] ∨ path = [0] ∨ path = [1, 0]) then 1 else 0
theorem basics_lie (b : Bool) : Lies four Set.univ 1 (basics b) :=
  ⟨X + C (if b then 0 else 1), natDegree_add_le_of_degree_le natDegree_X_le ((natDegree_C _).le.trans zero_le_one), fun _ _ => by
    rw [eval_add, eval_X, eval_C]; rfl⟩
theorem truthful : wire.Truthful {0} basics said [] := by
  simp only [wire, Cut.Truthful, Cut.point, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mem_singleton]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> intro l hl <;> simp [said, basics, hl] <;> ring
/-- A line is fixed by its two coefficients. -/
theorem line {g : (ZMod 7)[X]} (h : g.natDegree ≤ 1) (z : ZMod 7) : g.eval z = g.coeff 0 + g.coeff 1 * z := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]; simp [sum_range_succ]
theorem unfit : ¬ Lies four ↑(univ : Finset (Fin 4)) 1 (said []) := fun ⟨g, h1, h2⟩ => by
  have a := h2 0 (by simp)
  have b := h2 1 (by simp)
  have c := h2 2 (by simp)
  rw [line h1] at a b c
  generalize g.coeff 0 = u at a b c
  generalize g.coeff 1 = v at a b c
  revert u v
  simp only [said, four]
  decide
/-- The slot 0. -/
def one : Slots four Unit := ⟨fun _ => 0, fun _ => three.slot 0, fun _ _ h => absurd rfl h⟩
theorem lag_three : lag (Nat.cast : ℕ → ZMod 7) 3 0 3 ≠ 0 := by
  rw [lag, show (range 3).erase 0 = {1, 2} by decide, prod_pair (by decide), Ring.inverse_eq_inv']
  exact mul_ne_zero (mul_ne_zero (by decide) (inv_ne_zero (by decide))) (mul_ne_zero (by decide) (inv_ne_zero (by decide)))
end Search
open Search

/-- **Fit names a cheater two cuts down.** The claims on the whole wire do not fit, those of holder 0 add up at each cut, and the search
names holder 0. -/
theorem cutNames : wire.Truthful {0} basics said [] ∧ ¬ Lies four ↑(univ : Finset (Fin 4)) 1 (said []) ∧
    (∀ l, said [] l = said [0] l + said [1] l ∧ said [0] l = said [0, 0] l + said [1, 0] l) ∧
    wire.blame four 1 univ basics said [] = some 0 := by
  refine ⟨truthful, unfit, by simp only [said, four]; decide, ?_⟩
  obtain ⟨l, hl, e⟩ := (Proof.fitNames _ _ _ four 1 {0} univ basics said wire [] le_rfl (by decide) basics_lie truthful).2 unfit
  rw [e, show l = 0 by simpa using hl]

/-- **Control: `2f` claims.** With two preparers, one of them corrupt, false claims fit a line. -/
theorem twoClaimsFit : wire.Truthful {0} basics said [] ∧ Lies four ↑({0, 1} : Finset (Fin 4)) 1 (said []) ∧
    said [] 0 ≠ wire.point basics 0 := by
  refine ⟨truthful, ⟨C 2 * X + C 3, by compute_degree, fun l hl => ?_⟩, ?_⟩
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl <;> simp only [eval_add, eval_mul, eval_C, eval_X, said, four] <;> decide
  · simp only [wire, Cut.point, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, said, basics, four]
    decide

/-- **Control: the claim of one end alone.** Each message is its term plus the pad that its sender claims, and the reply is false. Only the
comparison of both ends of the pair shows it. -/
theorem oneEndAlone : let S : Finset (Fin 4) := {0, 1}
    let pad (j _ : Fin 4) : ZMod 7 := if j = 0 then 1 else 0
    (∀ j ∈ S, pad j j = 0 + ∑ l ∈ S.erase j, signed j l (pad j l)) ∧ ∑ j ∈ S, pad j j ≠ ∑ _j ∈ S, 0 ∧ pad 0 1 ≠ pad 1 0 := by
  simp only [signed]
  decide

/-- **Control: a set of `κ` members.** On one slot, the key of holder 0 alone gives a cover that changes the reply, though all claims agree. -/
theorem loneMember : one.decode univ (one.cover univ {{0}} fun _ => 1) () ≠ one.decode univ 0 () := by
  have e : one.cover univ {{0}} (fun _ => 1) = Pi.single 0 (one.word univ {0} 0) := funext fun j => by
    by_cases h : j = 0
    · subst h; simp [Slots.cover, filter_singleton]
    · simp [Slots.cover, filter_singleton, h]
  rw [e]
  simp only [Slots.decode, Pi.zero_apply, mul_zero, sum_const_zero, Pi.single_apply, mul_ite, sum_ite_eq', mem_univ, if_true]
  exact ((Points.isUnit_weight (one.slot ()) univ 0).mul (SeedEngine.Proof.Cover.word_unit one (mem_singleton_self 0))).ne_zero

/-- **The premises of step 3 can be met.** Two levels of two blocks each, with zero vectors, zero claims and `Z = 1`, on the coin 3. -/
theorem levelsMet : let c : Triple Unit (ZMod 7) := ⟨0, 0, 1⟩
    let step : ℕ → (ℕ → ZMod 7) × ZMod 7 := fun _ => (0, 3)
    let Γ : ℕ → ℕ → ZMod 7 := 0
    let d := Triple.levels Nat.cast () [2, 2] c step
    let out (i : ℕ) := ∑ m ∈ range 3, lag Nat.cast 3 m (step i).2 * Γ i m
    (∀ i m, Γ i m = (step i).1 m) ∧ ∑ m ∈ range 2, Γ 1 m = out 0 ∧ out 1 = ∑ s, d.X s 0 * d.Y s 0 ∧
    ∑ s, (d.X s 0 * d.Y s 0 - d.Z s) ≠ 0 ∧ ∑ m ∈ range 2, Γ 0 m - ∑ s, c.Z s ≠ 0 := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Triple.levels, Triple.next, SeedEngine.fold, lag_three]

end RobustTools.Witness

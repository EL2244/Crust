-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealSize`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeSized
import MoulinMajority.Counted.Proof.Programs.AlgVals
open MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {a b j k m m' m'' n s N : ℕ}
variable {t : Task G} (F : Facts t)

theorem per_four {a b : ℕ} (h : 4 ≤ b) : ceilDiv a b ≤ (a + 3) / 4 := by
  have := mul_per_le a b
  rcases e : ceilDiv a b with _ | q
  · omega
  · rw [e, Nat.mul_succ] at this; have := Nat.mul_le_mul_right q h; omega
include F
theorem width_four : 4 ≤ Packed.width t := by have := F.width_le; have := F.f1; have := F.k2; omega
theorem rest_le : rest t false ≤ 61312 ∧ rest t true ≤ 170669 := by
  obtain ⟨rf, -, -, rt, -, h⟩ := F.rests
  obtain ⟨-, -, p3, p4, p5, -⟩ := F.prods
  have := Nat.mul_le_mul_left t.slots h; have := F.k63
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm t.slots 242] at *; omega
theorem count_le : (count t false).1 ≤ 1230824 ∧ (count t true).1 ≤ 243797 ∧ (count t true).2 ≤ 112672 ∧ (count t false).2 = 0 := by
  have := rest_le F; have := F.B_le; have := F.T_le; have := F.K32; have := F.cands_le
  have := (Plan.k_le _ F.products.1 F.products.2).1
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp only [count, start_11, if_true, Bool.false_eq_true, if_false] <;> omega
theorem place_le : Packed.place t false 11 ≤ 3448824 ∧ Packed.place t true 11 ≤ 355733 := by
  have := count_le F; have := F.B_le; have := F.T_le; have := F.prods.2.1
  rw [place_false_11, place_true_11]; omega
def most (y : Bool) : ℕ := if y then 60950 else 307706
theorem dealings_le (y : Bool) : ceilDiv (count t y).1 (Packed.width t) ≤ most y := by
  have := count_le F; have := per_four (a := (count t y).1) (width_four F); cases y <;> simp only [most] <;> simp <;> omega
theorem second_le (y : Bool) : (count t y).2 ≤ (count t y).1 := by
  cases y; exacts [by rw [(count_le F).2.2.2]; exact Nat.zero_le _, F.counts.2.2.1]
theorem mixing_le : mixing t ≤ 11264 :=
  Nat.mul_le_mul F.c_le (show _ ≤ 88 by have := per_four (a := 11 * t.attempts) (width_four F); have := F.K32; omega)
theorem tied_le : tied t ≤ 15048 := by
  have := per_four (a := 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (width_four F); have := F.T_le
  have : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ F.c_le) F.cands_le.1
  unfold tied; omega
theorem slots_tied : t.slots * tied t ≤ 42667 := by
  have := (rest_le F).2; have := Nat.mul_le_mul_right (t.slots * tied t) (width_four F); simp only [rest, if_true] at *; omega
theorem coverings_le : coverDealings t ≤ 318692 := by
  have := mixing_le F; have := tied_le F; have := per_four (a := start t 12) (width_four F); have := F.B_le; have := F.T_le
  rw [start_12] at *; unfold coverDealings; rw [start_12]; omega
theorem told_le : (t.slots - 1) * coverDealings t ≤ 645639 := by
  have h1 := (rest_le F).1; have h2 := F.rests.2.2.2.2.2; have h3 := mul_per_le (start t 12) (Packed.width t)
  have : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ F.c_le) F.cands_le.1
  have := F.B_le; have := F.T_le; have hw := F.width_le; have := F.f1; have := F.k2
  have h4 := Nat.mul_le_mul_right (coverDealings t) (show 2 * (t.slots - 1) ≤ Packed.width t by omega)
  have h5 : Packed.width t * coverDealings t = rest t false + Packed.width t * tied t + Packed.width t * ceilDiv (start t 12) (Packed.width t) := by
    simp only [coverDealings, rest, Bool.false_eq_true, if_false]; ring
  rw [Nat.mul_assoc] at h4; rw [start_12] at h3 h5; omega
end MoulinMajority.Adaptive.Code.PkDeal

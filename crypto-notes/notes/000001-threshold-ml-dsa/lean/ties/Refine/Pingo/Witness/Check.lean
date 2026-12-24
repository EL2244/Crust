import Refine.Pingo.Proof.Shape.Cos
import Refine.Pingo.Proof.Shape.Consts
/-! # A rest passes the key check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Squares
namespace Witness.Check
def first : Coin.Row := Coin.rows[0]'(by decide)
def table (m : ℕ) : ℤ := let j := if m % 512 > 256 then 512 - m % 512 else m % 512
  if j > 128 then -(shape.COS.val[256 - j]!).val else (shape.COS.val[j]!).val
theorem cosine_table : cosine = table := funext Sh.cosine_eq
def lone (v : ℤ) (t : Fin 128) : ℤ := if t = 0 then v else 0

end Witness.Check
open Witness.Check

set_option maxHeartbeats 800000 in
/-- On each of the ten rows the rest zero passes the key check. -/
theorem Witness.Check.zero_passes (r : Coin.Row) (m : r ∈ Coin.rows.take 10) : checked r 0 = .ok (lone 5910) := by
  have goal_zero (D : ℤ) : goal r 0 D = fun _ => 25380159564675 := funext fun k => by
    have l : load r 0 D = 0 := funext fun t => by simp [load, energy, Relation.spin]
    have c : ∀ r ∈ Coin.rows.take 10, 512 * Sh.coverOf r / 2 ^ 56 = 0 := by decide +kernel
    have a : atRoots 0 k = 0 := by simp [atRoots]
    rw [goal, l, a, Sh.cover_eq m, Sh.least_eq, show max ((0 : ℤ) / 2 ^ 120 + 512) 0 = 512 by norm_num, c r m]
    decide +kernel
  have draft_zero (D : ℤ) : draft r 0 D = lone 5909 := by
    have : ∀ t : Fin 128, (∑ k : Fin 128, 25380159564675 * table ((2 * k + 1) * t) + 2 ^ 158) / 2 ^ 159 = lone 5909 t := by decide +kernel
    funext t
    rw [draft, goal_zero, fromRoots, cosine_table]; exact this t
  have shaped_zero (D : ℤ) : shaped r 0 D = lone 5910 := funext fun t => by
    have a (k : Fin 128) : atRoots (lone 5909) k = 5909 * 2 ^ 120 := by
      have z : table 0 = 2 ^ 120 := by decide +kernel
      rw [atRoots, cosine_table, Finset.sum_eq_single 0 (fun b _ h => by simp [lone, h]) (by simp)]
      simp only [lone, if_pos, Fin.val_zero, mul_zero, z]; norm_num
    simp only [shaped, goal_zero, draft_zero, a, Finset.sup'_const, lone]
    split_ifs <;> norm_num
  have g : Ranged r 0 := fun j t => by
    have : 0 ≤ scaleOf r := by unfold scaleOf; positivity
    simp only [Pi.zero_apply, abs_zero]; positivity
  have s : ∀ r ∈ Coin.rows.take 10, Spread r (lone 5910) := by unfold Spread; decide +kernel
  have b : ¬ ∃ t, 2 ^ 18 < |lone 5910 t| := by decide +kernel
  rw [checked, shaped_zero, if_neg (by simp only [g, b]; simp), if_pos (s r m)]
theorem Witness.restPasses : ∀ r ∈ Coin.rows.take 10, ∃ κ, checked r 0 = .ok κ := fun r m => ⟨_, zero_passes r m⟩

end Refine.Pingo

import LowerBounds.Exact.Proof.View
import Common.Regularity.Main
import LowerBounds.Exact.Proof.Assemble
import LowerBounds.Exact.Proof.Asks
import Common.LowBits.Main
import LowerBounds.Exact.Witness.Zero
import LowerBounds.Exact.Witness.Side
import LowerBounds.Exact.Witness.Game
/-! # The claims on exact secret tests -/
namespace LowerBounds.Exact
open Common Common.Regularity Finset
open scoped BigOperators

theorem stock_attempt : StockAttempt := stockAttempt
theorem one_attempt : OneAttempt :=
  oneAttempt_of Common.Regularity.Main.pieces Common.Regularity.sameSizes Common.Regularity.Main.envY
    Common.Regularity.Main.envF
theorem cell_mass : CellMass :=
  cellMass_of Common.Regularity.Main.oneMatrix Common.Regularity.Main.envY Common.Regularity.Main.envF
theorem mean_small : MeanSmall := Common.Regularity.Main.meanFine.2
theorem unforgeable : Unforgeable := by
  intro H e full N L B hB
  exact ⟨main_le H e full N L B hB (fun log m _ => m ∉ log.map Prod.fst) (fun l1 l2 m _ hr h hm => h (hr.1 m hm)),
    main_le H e full N L B hB (fun log m sg => (m, some sg) ∉ log) (fun l1 l2 m sg hr h hm => h (hr.2 m sg hm))⟩
theorem reduction_asks : Asks := asks
theorem reduction_hashes : Hashes := hashes
theorem uniform_loss : UniformLoss := by
  intro N
  have h0 := Common.Regularity.Main.meanFine
  calc 𝔼 A, min 1 ((N : ℝ) * fine A / 2) ≤ 𝔼 A, (N : ℝ) / 2 * fine A :=
        Finset.expect_le_expect fun A _ => (min_le_right _ _).trans_eq (by ring)
    _ = (N : ℝ) / 2 * 𝔼 A, fine A := by rw [Finset.mul_expect]
    _ ≤ (N : ℝ) / 2 * (1 / 2 ^ 395) := mul_le_mul_of_nonneg_left h0.2 (div_nonneg (Nat.cast_nonneg _) zero_le_two)
    _ = N / 2 ^ 396 := by rw [pow_succ]; field_simp
theorem standard_key : StandardKey := by
  intro H e full N L M B pre S hB
  have h1 := unforgeable H e full N L B hB
  have h2 := Common.LowBits.Main.forTypicalKeys H e Stock.key (L + 1) pre S M (toStock (plainWorld H e) L B)
    (fun s hs => Stock.key_short hs)
  have a : (plainWorld H e).euf65 true (L + 1) (toStock (plainWorld H e) L B) ≤
      (plainWorld H e).euf65 false (L + 1) (LowBits.reduce (plainWorld H e) pre S M (toStock (plainWorld H e) L B)) +
        (LowBits.atypical (plainWorld H e) pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512) := h2.1
  have b : (plainWorld H e).suf65 true (L + 1) (toStock (plainWorld H e) L B) ≤
      (plainWorld H e).suf65 false (L + 1) (LowBits.reduce (plainWorld H e) pre S M (toStock (plainWorld H e) L B)) +
        (LowBits.atypical (plainWorld H e) pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512) := h2.2
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem random_expand : RandomExpand := by
  intro N
  rw [Finset.expect_comm]
  refine le_trans (le_of_eq ?_) (uniform_loss N)
  rw [show (fun rho : Rho => 𝔼 e : Rho → Mat, min 1 ((N : ℝ) * fine (e rho) / 2)) =
    fun _ => 𝔼 A, min 1 ((N : ℝ) * fine A / 2) from funext fun rho => expect_coord rho (fun A => min 1 ((N : ℝ) * fine A / 2))]
  exact Finset.expect_const Finset.univ_nonempty _
theorem every_seed : EverySeed := everySeed fineLe Common.Regularity.Main.meanFine.2

/-- Witnesses: a regular matrix exists, and at the zero matrix the view is far from its simulation. -/
theorem regular_exists : ∃ A : Mat, fine A ≤ 1 / 2 ^ 395 := exists_regular
theorem zero_matrix_far (H : Bytes → Out) (s : Pair) (mu : Bytes) :
    1 - ((523777 : ℝ) / 8380417) ^ 1536 ≤
      statDist (law (Prod.fst <$> attempt (fixedHash H) 0 s mu)) (law (simulate (fixedHash H) (image 0 s) mu)) :=
  zero_far H s mu
/-- Control: under a constant hash, the chance that a coefficient fails on the high side moves with the key by `2^-20`. -/
theorem side_leaks : ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ ∀ (A : Mat) (mu : Bytes),
    |highChance (fun y => scale (cAt (fun _ => 0) mu (highBits (A.app y))) (modq s.1)) 0 - highChance (fun _ => 0) 0| =
      1 / 2 ^ 20 := side_gap
/-- Witnesses: under a constant hash the game is won with no message given, and lost once the message was given. -/
theorem won_and_lost (e : Rho → Mat) (full strong : Bool) :
    law (game (plainWorld flatHash e) full strong (idle e full)) = PMF.pure True ∧
      law (game (plainWorld flatHash e) full false (echo e full)) = PMF.pure False :=
  ⟨idle_wins e full strong, echo_loses e full⟩

end LowerBounds.Exact

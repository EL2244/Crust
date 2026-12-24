import MoulinHelped.Probed.Statement
import MoulinHelped.Probed.Proof.All
import MoulinHelped.Proof.Forms
/-! # From the bound with tests to the forms of the statement -/
open Common Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.Probed
open MoulinHelped.KeyOnly hiding AgainstClassical AgainstQuantum
open Classical Finset Shared.Games Moulin.Proof Common Real
open Moulin.Proof.Chain (law21 eTable eTable_le psibar psibar_nonneg eCell eMatrix swapped dithered swapped_nonneg dithered_nonneg near_le steps_below root_le swapped_le dithered_le tilted_le)
open Moulin.Proof.Box (Caps Output)
open Common (Gains)
open Common.Hop (tools)
open Common.Hop (chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
set_option exponentiation.threshold 6000
theorem againstQuantum : AgainstQuantum := fun G M n d h P A ok hs hn hA hM hP => by
  refine wins_ofTested ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM hP (fun j hj => ?_) fun j hj => ⟨?_, ?_, le_rfl⟩
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (4096 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · simp only [Gains.quantum]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum]; exact_mod_cast this
theorem againstClassical : AgainstClassical := fun G M n P A ⟨ok, hs, hn, hA, hM⟩ hP all => by
  unfold fixedPoint collision
  have := wins_ofTested ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) A _ ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM hP (e := (n + 4096 * (M + 2)) / 2 ^ 512) (fun j hj => ?_)
    (fun j hj => ⟨?_, ?_, sqrt_nonneg _⟩) all
  · refine ⟨this.1, this.2.trans (add_le_add le_rfl ?_)⟩
    simp only [Gains.counted]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
  · simp only [Gains.counted]
    have : (j : ℝ) ≤ 4096 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.1
    simp only [Gains.counted]; exact_mod_cast this
theorem bound_eq (G A P e) : boundTested G false A P e = P / 2 ^ 183 + loss G fun κ => World.rom.nma65 true (forgerProbed G κ A) + e := by
  unfold boundTested loss
  refine congrArg _ (congrArg _ (sum_congr rfl fun κ _ => ?_))
  rw [advantageProbed, if_neg Bool.false_ne_true, add_zero]
  exact congrArg (fun x : ℝ => 1.07 * (x + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) (Forms.nma_eq _)
theorem classical : Unforgeable := fun G A n M P h t => bound_eq G A P _ ▸ (againstClassical G M n P A h t false).2
theorem fromLattices : UnforgeableFromLattices := fun G A n M P h t => (classical G A n M P h t).trans (add_le_add (add_le_add le_rfl
  (Forms.loss_mono (fun κ => add_nonneg (Forms.nma_eq _ ▸ nma_nonneg _) (by unfold fixedPoint; positivity)) fun κ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl)) le_rfl)
theorem quantum : UnforgeableQuantum := fun G A n d h M P ok s c a m t =>
  (againstQuantum G M n d h P A ok s c a m t false).2.trans_eq (congrArg (· + _) (bound_eq G A.shadow P _))
theorem secret : SecretFromKeyOnly := fun G A n M P pre h t => by
  refine (againstClassical G M n P A h t true).2.trans (add_le_add ?_ le_rfl)
  unfold boundTested loss
  refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl))
  · exact add_nonneg (add_nonneg (nma_nonneg _) (recover_nonneg _)) (by unfold fixedPoint; positivity)
  · exact add_le_add (add_le_add (Forms.nma_eq _).le (Forms.recover_le _ pre)) le_rfl
theorem fromStock : UnforgeableFromStock := fun G A n M P h t L pre S l₁ l₂ => (classical G A n M P h t).trans (add_le_add (add_le_add le_rfl
  (Forms.loss_mono (fun κ => add_nonneg (Forms.nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity)) fun κ => add_le_add
    (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans
      (add_le_add le_rfl LowBits.Main.total)) le_rfl)) le_rfl)
end MoulinHelped.Probed

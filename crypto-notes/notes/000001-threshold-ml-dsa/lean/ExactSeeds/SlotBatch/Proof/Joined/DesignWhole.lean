import ExactSeeds.SlotBatch.Statement.WholeCalls
import SeedEngine.Main
/-! # The figure of the whole protocol at the design -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Common.Regularity Fips204 Suite

/-- The bound of the engine for key generation, at the number of values that whole or short verdicts keep. -/
theorem keys_figure {G : SeedEngine.Setting} {X : G.Profile} {l : ℕ} (s : G.Paired l) (r : G.Rings l X.rowed)
    {N : SeedEngine.Setting.Counts} (cap : N.Capped X) (brief : Bool) (few : brief → N.tests ≤ 2 ^ 72) :
    SeedEngine.Setting.bound X N (SlotRuns.Engine.least brief) 1 ≤ machinery brief := by
  have whole := (SeedEngine.Proof.whole_paired s r cap).le
  cases brief
  · exact whole
  have t : (N.tests : ℝ) ≤ 2 ^ 72 := by exact_mod_cast few rfl
  have t₀ : (0 : ℝ) ≤ N.tests := Nat.cast_nonneg _
  have k : (N.tests : ℝ) * (1 / ((1021 ^ 16 : ℕ) : ℝ)) ≤ 2 ^ 72 * (1 / 1021 ^ 16) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  have k' : (0 : ℝ) ≤ N.tests * (1 / ((SeedEngine.q ^ 11 : ℕ) : ℝ)) := by positivity
  have n : (1 : ℝ) / 2 ^ 120 + 2 ^ 72 * (1 / 1021 ^ 16) ≤ 1 / 2 ^ 86 := by norm_num
  simp only [SeedEngine.Setting.bound, SlotRuns.Engine.least, machinery, if_true, mul_add] at whole ⊢
  linarith

theorem wholeAtDesign_of (hr : WholeReduces) (hc : WholeCounted) (hd : AtDesign) : WholeAtDesign := by
  intro X Γ G S h Y P T F W C strong brief Q l l' r pairs apart δ η B m n pre solver ok key batches runs reads keeps names price
    paired rings capped few sized hQ V U B' D hard premises
  have top := hr X.out (matrixOf X.G .least) Γ G S Y P T F W C Q _ r pairs apart δ η strong B m n ok key batches runs reads keeps
    names price
  have one := hd X Γ G S.J h C strong brief Q l' (toOne Y T F W X.out C r B) n pre solver batches runs
    (hc X.out Γ G S Y P T F W C r pairs B m n keeps) sized hQ
  obtain ⟨-, -, c⟩ := sized.batches 0
  have gen := keys_figure paired (SeedEngine.Proof.rings_mono key.rings.2.2.1 rings) capped brief few
  have calls : n.batch.hashes + n.hashes ≤ 2 ^ 129 := by
    have a : n.batch.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) c.1.1
    have b : n.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) c.2.1
    omega
  have seed : ((n.batch.hashes + n.hashes : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 127 := by
    have : ((n.batch.hashes + n.hashes : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast calls
    calc _ ≤ (2 : ℝ) ^ 129 / 2 ^ 256 := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  refine ⟨top.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))), one.2⟩
  · unfold once forKeys; dsimp only; linarith
  · have e : (World.plain X.out (matrixOf X.G .least)).Pr (game S.J X.out (matrixOf X.G .least) C Q strong
        (toOne Y T F W X.out C r B)) ≤ machinery brief + 1.07 * (hard + premises + 1 / 2 ^ 123) := one.1
    linarith
end ExactSeeds.SlotBatch.Joined.Proof

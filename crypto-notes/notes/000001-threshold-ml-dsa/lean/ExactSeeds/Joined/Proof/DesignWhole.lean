import ExactSeeds.Joined.Statement.WholeDeployed
/-! # The figure of the whole protocol at the design -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Common.Regularity Fips204 Suite

theorem wholeAtDesign_of (hr : WholeReduces) (hc : WholeCounted) (hd : AtDesign) (hk : KeysSize) : WholeAtDesign := by
  intro X Γ G S h Y P T F W C strong Q l l' r pairs apart δ η B m n pre solver ok key batches runs reads keeps names price
    paired rings capped sized hQ V U B' D hard premises
  have top := hr X.out (matrixOf X.G .least) Γ G S Y P T F W C Q _ r pairs apart δ η strong B m n ok key batches runs reads keeps
    names price
  have one := hd X Γ G S.J h C strong Q l' (toOne Y T F W X.out C r B) n pre solver batches runs
    (hc X.out Γ G S Y P T F W C r pairs B m n keeps) sized hQ
  obtain ⟨p, g, c⟩ := sized.batches 0
  have rowed : S.E.Rings l S.X.rowed := ⟨rings.1, fun x hx => ⟨(rings.2 x (key.rings.2.2.1 hx)).1,
    fun y hy => (rings.2 x (key.rings.2.2.1 hx)).2 y (key.rings.2.2.1 hy)⟩⟩
  have gen := (hk Γ G S 0 l l' m n paired rowed capped p g (batches 0).rings.2.2.1 sized.runs.1 c sized.runs.2.1
    sized.runs.2.2.1 sized.runs.2.2.2).1
  have calls : n.batch.hashes + n.hashes ≤ 2 ^ 129 := by
    have a : n.batch.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) c.1
    have b : n.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) sized.runs.2.1
    omega
  have seed : ((n.batch.hashes + n.hashes : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 127 := by
    have : ((n.batch.hashes + n.hashes : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast calls
    calc _ ≤ (2 : ℝ) ^ 129 / 2 ^ 256 := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  refine top.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · unfold once forKeys; dsimp only; linarith
  · have e : (World.plain X.out (matrixOf X.G .least)).Pr (game S.J X.out (matrixOf X.G .least) C Q strong
        (toOne Y T F W X.out C r B)) ≤ 1 / 2 ^ 120 + 1.07 * (hard + premises + 1 / 2 ^ 123) := one.1
    linarith
end ExactSeeds.Joined.Proof

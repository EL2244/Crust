import ExactSeeds.SlotBatch.Statement.Written
import ExactSeeds.SlotBatch.Proof.Joined.Written
import ExactSeeds.SlotBatch.Proof.Joined.Size
import ExactSeeds.SlotBatch.Proof.Joined.Deploy
import ExactSeeds.SlotBatch.Proof.Joined.DesignWhole
import ExactSeeds.Proof.Whole
/-! # The figure at the design, with the written draw -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Common.Regularity Fips204 ExactSeeds.Proof

theorem writtenAtDesign : WrittenAtDesign := by
  intro X Γ G J h C strong brief Q l B n pre solver batches runs keeps sized hQ
  let W := Fixed.plain X .least
  obtain ⟨slots, f12⟩ := sized.slots
  have fits : Fits J C B n (SlotRuns.Engine.least brief) (machinery brief - G.bound n.runs (SlotRuns.Engine.least brief)) :=
    ⟨batches, runs, keeps, fun A => le_sub_iff_add_le.2 (size Γ G (J A) l n brief (sized.batches A).1 (sized.batches A).2.1
      (batches A).rings.2.2.1 sized.runs (sized.batches A).2.2).le⟩
  have e : Γ.setting = ⟨design, Γ.f, Γ.carry⟩ := by rw [Profile.setting, slots]
  have s := sizes_of designDelta meanWide meanKept Γ.f Q Γ.carry f12 hQ
  have d : Γ.σ.delta < 1 := by rw [slots]; exact s.1
  obtain ⟨top, asks⟩ := writtenStandard X .least Γ G J h C strong Q 813 (2 ^ 38) _ B n _ pre solver fits d rfl (by decide)
  have w := (ExactSeeds.Proof.asWritten X .least Γ.setting strong Q 813 (2 ^ 38)
    (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B)) pre solver (ExactSeeds.bounded _ Γ _ C Q _) d rfl (by decide)).1
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have key := whole_arith (k := 1) (le_trans ENNReal.toReal_nonneg w) one_pos (one_le_pow₀ (Terms.one_le_theta Γ.setting d))
    (by rw [e]; exact s.2.1) (one_mul _).ge (by
      have r : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
      have r' : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 / 2 ^ 256 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 / 2 ^ 256 :=
        div_le_div_of_nonneg_right r (by positivity)
      have v : (Q : ℝ) / 2 ^ 299 ≤ 5.14 * 2 ^ 64 / 2 ^ 299 := div_le_div_of_nonneg_right hQ (by positivity)
      have n : (5.14 * 2 ^ 64 + 2 ^ 38 : ℝ) ^ 2 / 2 ^ 256 + 1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512 +
          5.14 * 2 ^ 64 / 2 ^ 299 ≤ 1 / 2 ^ 123 := by
        push_cast; norm_num
      linarith)
  rw [mul_one] at key
  rw [sub_add_cancel] at top
  exact ⟨top.trans (add_le_add le_rfl key), asks⟩
theorem writtenDeployed : WrittenDeployed := fun X Γ P strong brief Q l n pre solver ok sized hQ C U within =>
  let ⟨runs, batches, sizes⟩ := (deploys Γ P _ ok).1 C U within
  ⟨fun A => Prep.Proof.deals _ _ (batches A).1.design, fun B keeps => writtenAtDesign X Γ _ (P.under C U) _ C strong brief Q l B n
    pre solver (fun A => (batches A).1) runs keeps (sizes l n brief sized) hQ⟩
open Suite in
theorem writtenWholeAtDesign : WrittenWholeAtDesign := by
  intro X Γ G S h Y P T F W C strong brief Q l l' r pairs apart δ η B m n pre solver ok key batches runs reads keeps names price
    paired rings capped few sized hQ V U B' D hard premises
  have top := wholeReduces X.out (matrixOf X.G .least) Γ G S Y P T F W C Q _ r pairs apart δ η strong B m n ok key batches runs reads keeps
    names price
  have one := writtenAtDesign X Γ G S.J h C strong brief Q l' (toOne Y T F W X.out C r B) n pre solver batches runs
    (wholeCounted X.out Γ G S Y P T F W C r pairs B m n keeps) sized hQ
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

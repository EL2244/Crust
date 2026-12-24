import ExactSeeds.SlotBatch.Statement.Claims
import ExactSeeds.Proof.Whole
/-! # The figure at the design -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Common.Regularity Fips204 ExactSeeds.Proof

theorem atDesign_of (hw : AsWritten) (hs : Size) : AtDesign := by
  intro X Γ G J h C strong brief Q l B n pre solver batches runs keeps sized hQ W S F hard premises
  obtain ⟨slots, f12⟩ := sized.slots
  have fits : Fits J C B n (SlotRuns.Engine.least brief) (machinery brief - G.bound n.runs (SlotRuns.Engine.least brief)) :=
    ⟨batches, runs, keeps, fun A => le_sub_iff_add_le.2 (hs Γ G (J A) l n brief (sized.batches A).1 (sized.batches A).2.1
      (batches A).rings.2.2.1 sized.runs (sized.batches A).2.2).le⟩
  have e : Γ.setting = ⟨design, Γ.f, Γ.carry⟩ := by rw [Profile.setting, slots]
  have s := sizes_of designDelta meanWide meanKept Γ.f Q Γ.carry f12 hQ
  have d : Γ.σ.delta < 1 := by rw [slots]; exact s.1
  obtain ⟨top, asks⟩ := hw X .least Γ G J h C strong Q 813 (2 ^ 38) _ B n _ pre solver fits d rfl (by decide)
  have w := (asWritten X .least Γ.setting strong Q 813 (2 ^ 38) (Joined.toOnline J h W C Q B) pre solver
    (bounded _ Γ _ C Q _) d rfl (by decide)).1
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
end ExactSeeds.SlotBatch.Joined.Proof

import ExactSeeds.Statement.Whole
import ExactSeeds.Proof.FurtherWritten
import ExactSeeds.Proof.Reduce
import ExactSeeds.Proof.Keys
import ExactSeeds.Proof.BatchRounds
import ExactSeeds.Proof.GameSizes
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Kept
import ExactSeeds.Proof.Delta
import Common.LowBits.Main
/-! # The parties, down to FIPS 204 as written -/
set_option exponentiation.threshold 600
namespace ExactSeeds.Proof
open Common Online Further Finset Fips204

theorem whole : Further.Whole := fun X b Γ ρ C strong Q n L M B pre solver valid few small runs tries ball =>
  have h := asWritten X b Γ.setting strong Q L M _ pre solver (bounded _ Γ ρ C Q (Keys.guess _ Γ ρ C Q n B)) small tries ball
  ⟨(keysReduces _ _ Γ ρ C Q n strong B runs).trans (mul_le_mul_of_nonneg_left
    ((reduces _ _ Γ ρ C Q strong _ valid few).trans h.1) (by positivity)), h.2⟩
theorem inRounds : InRounds := fun X b Γ G Δ C strong Q L M B pre solver valid sound slots gf few small tries ball =>
  have h := asWritten X b Γ.setting strong Q L M _ pre solver (bounded _ Γ Δ.rule C Q (Batch.toIdeal _ Γ Δ B)) small tries ball
  ⟨(simulated _ Γ G Δ C Q strong B valid sound slots gf).le.trans
    ((reduces _ _ Γ Δ.rule C Q strong _ valid few).trans h.1), h.2⟩
theorem whole_arith {g k θ c a r m o t z u e v : ℝ} (g0 : 0 ≤ g) (k0 : 0 < k) (t1 : 1 ≤ θ) (t2 : θ ≤ 1.07)
    (h : g ≤ k * (θ * (c + (-a + r + m + o) + (t + z + u) + e + v))) (s : r + z + u + v ≤ 1 / 2 ^ 123) :
    g ≤ 1.07 * k * (c - a + o + (m + t + e) + 1 / 2 ^ 123) := by
  have x0 : 0 ≤ c + (-a + r + m + o) + (t + z + u) + e + v :=
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (g0.trans h) k0 |> fun w => w) (by linarith)
  have : θ * (c + (-a + r + m + o) + (t + z + u) + e + v) ≤ 1.07 * (c - a + o + (m + t + e) + 1 / 2 ^ 123) :=
    mul_le_mul t2 (by linarith) x0 (by norm_num)
  calc g ≤ k * (1.07 * (c - a + o + (m + t + e) + 1 / 2 ^ 123)) := h.trans (mul_le_mul_of_nonneg_left this k0.le)
    _ = _ := by ring

theorem atDesign : AtDesign := by
  intro X Γ ρ C strong Q n B pre solver valid few slots f12 hQ runs W S B' F hard premises
  have e : Γ.setting = ⟨design, Γ.f, Γ.carry⟩ := by rw [Profile.setting, slots]
  have s := sizes_of designDelta meanWide meanKept Γ.f Q Γ.carry f12 hQ
  have d : Γ.σ.delta < 1 := by rw [slots]; exact s.1
  have h := (whole X .least Γ ρ C strong Q n 813 (2 ^ 38) B pre solver valid few d runs rfl (by decide)).1
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  refine whole_arith ENNReal.toReal_nonneg (by positivity) (one_le_pow₀ (Terms.one_le_theta Γ.setting d)) (by rw [e]; exact s.2.1) h ?_
  have r : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have r' : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 / 2 ^ 256 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 / 2 ^ 256 := div_le_div_of_nonneg_right r (by positivity)
  have v : (Q : ℝ) / 2 ^ 299 ≤ 5.14 * 2 ^ 64 / 2 ^ 299 := div_le_div_of_nonneg_right hQ (by positivity)
  have n : (5.14 * 2 ^ 64 + 2 ^ 38 : ℝ) ^ 2 / 2 ^ 256 + 1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512 + 5.14 * 2 ^ 64 / 2 ^ 299 ≤ 1 / 2 ^ 123 := by
    push_cast; norm_num
  linarith
end ExactSeeds.Proof

import Graupel.Proof.NoiseJoinRead
import Graupel.Proof.NoiseWitRun
import Graupel.Proof.PassesReadSizes
import Graupel.Proof.PassesSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Finset Graupel.Proof.Noise Graupel.Proof.Rows

theorem norm_le {k : Claim} {A B E L : ℝ} {l : Emb → ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hL : 0 ≤ L) (h : Sized k A B E)
    (hl : ∀ σ, ‖l σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ L) : k.norm l ≤ L * (240 * (A + E) + 20800 * B) := by
  have step (σ : Emb) {x c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c * ‖σ Rows.tp‖ ^ 4) : ‖l σ‖ * x ≤ L * c :=
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
      ((mul_left_comm ..).trans_le ((mul_le_mul_of_nonneg_left (hl σ) hc).trans_eq (mul_comm ..)))
  have a := Noise.Wit.rms_le (f := (‖k.open0 l ·‖)) (A := 240 * (L * A)) (by positivity) (fun _ => norm_nonneg _) fun z =>
    (norm_sum_le ..).trans (Noise.Wit.above_le (by positivity) (fun σ => (norm_mul ..).trans_le (step σ hA (h σ).1)) z)
  have e := Noise.Wit.rms_le (f := k.rest l) (A := 240 * (L * E)) (by positivity)
    (fun _ => sum_nonneg fun σ _ => mul_nonneg (norm_nonneg _) (h σ).2.2.2.1)
    (Noise.Wit.above_le (by positivity) fun σ => step σ hE (h σ).2.2.2.2.1)
  have top : most (k.ownSquares l) ≤ 240 * (L * B) ^ 2 := (fold_max_le _).2 ⟨by positivity, fun z _ =>
    Noise.Wit.above_le (by positivity) (fun σ => by
      rw [Claim.own, (h σ).2.2.1, add_zero]
      exact pow_le_pow_left₀ (by positivity) (step σ hB (h σ).2.1) 2) z⟩
  have b : √(most (k.ownSquares l) * (2 * etot) / 256) ≤ 20800 * (L * B) := Real.sqrt_le_iff.2 ⟨by positivity, by
    unfold etot; nlinarith [sq_nonneg (L * B)]⟩
  have far : rms (k.farSum l) = 0 := by simp [rms, Claim.farSum, above, fun σ => (h σ).2.2.2.2.2]
  have := min_le_right (rms (k.ownSum l)) √(most (k.ownSquares l) * (2 * etot) / 256)
  have := min_le_left (rms (k.farSum l)) √(most (k.farSquares l) * k.ms.length * (2 * etot) / 256)
  unfold Claim.norm; linarith

theorem float_u : float 0x3960000000000000 = 2 ^ (-105 : ℤ) := by norm_num [float, mantissa]
theorem float_short : float 0x3800000000000000 = 2 ^ (-127 : ℤ) := by norm_num [float, mantissa]
theorem passing : Passing := ⟨by unfold Bits.Pass bits; decide +kernel, float_u, float_short⟩
theorem q6_eq : (Q : ℝ) = 164050502856966476885512268697044973636617432048641 := by
  exact_mod_cast (by decide +kernel : Q = 164050502856966476885512268697044973636617432048641)

theorem above_u {k : Claim} (h : Sized k (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12)) : k.norm (lam 1) / Q ≤ float bits.u := by
  have := norm_le (by norm_num) (by norm_num) (by norm_num) zero_le_one h lam_one
  rw [div_le_iff₀ q6_pos, show bits.u = 0x3960000000000000 from rfl, float_u, q6_eq]
  exact this.trans (by norm_num)
theorem short_le {k : Claim} (h : Sized k 760 0 0) {W : Weights}
    (hW : ∀ σ : Emb, ‖lam W σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 240 * 681118 * 8 / 385) : k.norm (lam W) / Q ≤ float 0x3800000000000000 := by
  have := norm_le (by norm_num) le_rfl le_rfl (by norm_num) h hW
  rw [div_le_iff₀ q6_pos, float_short, q6_eq]
  exact this.trans (by norm_num)
theorem above_short {k : Claim} (h : Sized k 760 0 0) : (∀ i, k.first (lam (headWeights i)) / Q ≤ float bits.head) ∧
    (∀ i, k.norm (lam (hotWeights i)) / Q ≤ float bits.hot) ∧ ∀ i j, k.norm (lam (xWeights i j)) / Q ≤ float (bits.x j) :=
  ⟨fun i => (div_le_div_of_nonneg_right (min_le_right ..) q6_pos.le).trans (short_le h (lam_head i)),
    fun i => short_le h (lam_hot i), fun i j => short_le h (lam_x i j)⟩
end Graupel.Proof.Passes

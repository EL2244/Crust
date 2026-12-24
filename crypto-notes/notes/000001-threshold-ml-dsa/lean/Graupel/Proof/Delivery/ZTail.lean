import Graupel.Proof.Delivery.IdealSpec
import Graupel.Proof.Delivery.NarrowNoise
import Graupel.Proof.Delivery.ZTailNonce
/-! # Graupel: the tail of z in the clear

A coordinate of z in the clear is the scaled nonce plus the signers' noise, which are independent. Their generating
functions multiply, and Chernoff's bound on both sides, with a union over the 1,280 coordinates, gives the tail. -/
noncomputable section
namespace Graupel.Luck.ZTail
open Classical Finset Real Common Graupel.Luck.Ideal Graupel.Luck.Tail
open Common (mean ind mean_mono mean_mul mean_add mean_sum mean_le mean_bind' mean_pure')
open scoped ENNReal

/-- Chernoff's bound on both sides, with a union over the coordinates. -/
theorem two_sided {α ι : Type} [Fintype ι] (p : PMF α) (Z : ι → α → ℝ) {l t B : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B)
    (h : ∀ i m, |m| = l → mean p (fun x => .ofReal (exp (m * Z i x))) ≤ .ofReal B) :
    Ideal.chance p (fun x => ∃ i, t < |Z i x|) ≤ 2 * Fintype.card ι * (exp (-(l * t)) * B) := by
  have outer (P : α → Prop) : p.toOuterMeasure {x | P x} = mean p fun x => ind (P x) := by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun x => by by_cases h : P x <;> simp [h, ind]
  let c : ℝ≥0∞ := .ofReal (exp (-(l * t)))
  have one {y : ℝ} (hy : t < y) : 1 ≤ c * .ofReal (exp (l * y)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((outer _).trans_le ((mean_mono p (g' := fun x =>
    ∑ i, (c * .ofReal (exp (l * Z i x)) + c * .ofReal (exp (-l * Z i x)))) fun x _ => ?_).trans ?_))
  · by_cases e : ∃ i, t < |Z i x|
    · obtain ⟨i, hi⟩ := e
      refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ i))
      rw [ind, if_pos ⟨i, hi⟩]
      rcases lt_abs.1 hi with a | a
      · exact (one a).trans le_self_add
      · exact ((one a).trans_eq (by rw [mul_neg, neg_mul])).trans le_add_self
    · rw [ind, if_neg e]; exact zero_le
  · rw [mean_sum]
    simp only [mean_add, mean_mul]
    refine (sum_le_sum fun i _ => add_le_add (mul_le_mul' le_rfl (h i l (abs_of_nonneg hl)))
      (mul_le_mul' le_rfl (h i (-l) (by rw [abs_neg, abs_of_nonneg hl])))).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- A bound on the variance of a coordinate of z in the clear, for n signers. -/
def zProxy (n : ℕ) : ℝ := 7475760874 + n * 62214615
theorem z_mgf (S : Finset Party) (k : Fin 7) (i : Fin (5 * 256)) {m : ℝ} (hm : |m| ≤ 705 / 10 ^ 7) :
    mean (do let φ ← unif Residues; let u ← unif (Party → Use.Coins .wideNoise); pure (φ, u))
      (fun x => .ofReal (exp (m * zClear S (nonce (plainBlock x.1) k) x.2 i))) ≤
    .ofReal (1.00001 * exp (m ^ 2 * zProxy #S / 2)) := by
  let Δ : ℝ := 8380417 * 197256 / 349707832321
  have split (φ : Residues) (u : Party → Use.Coins .wideNoise) :
      ENNReal.ofReal (exp (m * zClear S (nonce (plainBlock φ) k) u i)) =
        .ofReal (exp (m * Δ * nonceCoefficient (Proof.Plan.blockOf φ) k (i.divNat.castAdd 6) i.modNat)) *
        .ofReal (exp (m * ∑ j ∈ S, (Noise.wide.value (u j i) : ℝ) / 2 ^ Noise.wide.bits)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, zClear, mul_add, mul_assoc]
    congr 4
  have small : |m * Δ| ≤ 1 / 3000 := by
    rw [abs_mul, abs_of_pos (show 0 < Δ by norm_num [Δ])]
    exact (mul_le_mul_of_nonneg_right hm (by norm_num [Δ])).trans (by norm_num [Δ])
  simp only [mean_bind', mean_pure', split, mean_mul]
  refine (mean_mono _ fun φ _ => mul_le_mul' le_rfl (noise_mgf .wide S i m)).trans ?_
  simp only [mul_comm _ (ENNReal.ofReal (1.00001 * _)), mean_mul]
  refine (mul_le_mul' le_rfl (nonce_mgf k _ _ small)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
  have a : Δ ^ 2 * nonceProxy ≤ 7475760874 := by norm_num [Δ, nonceProxy]
  have b := mul_le_mul_of_nonneg_left variance_wide (Nat.cast_nonneg (α := ℝ) #S)
  rw [zProxy, mul_pow]
  exact le_trans (le_of_eq (by ring))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add a b) (sq_nonneg m)) zero_le_two)

/-- The tail for each number of signers. -/
theorem ztail (n : ℕ) : ZTail n (2560.03 * exp (-(523250 ^ 2 / (2 * zProxy n)))) := fun S k hS => by
  have low : 7475760874 ≤ zProxy n := le_add_of_nonneg_right (by positivity)
  have pos : 0 < zProxy n := by linarith
  have more : zProxy #S ≤ zProxy n := by
    have : (#S : ℝ) ≤ n := by exact_mod_cast hS
    rw [zProxy, zProxy]; linarith
  let l := 523250 / zProxy n
  have small : l ≤ 705 / 10 ^ 7 := by rw [div_le_iff₀ pos]; linarith
  refine (two_sided _ (fun i (x : Residues × (Party → Use.Coins .wideNoise)) => zClear S (nonce (plainBlock x.1) k) x.2 i)
    (l := l) (B := 1.00001 * exp (l ^ 2 * zProxy n / 2)) (by positivity) (by positivity) fun i m hm => ?_).trans ?_
  · refine (z_mgf S k i (hm.trans_le small)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← sq_abs m, hm]
    gcongr
  · have e : exp (-(l * zRoom)) * exp (l ^ 2 * zProxy n / 2) = exp (-(523250 ^ 2 / (2 * zProxy n))) := by
      rw [← exp_add, zRoom]
      congr 1
      simp only [l]
      field_simp
      ring
    rw [mul_left_comm (exp _), e, Fintype.card_fin]
    have := exp_pos (-(523250 ^ 2 / (2 * zProxy n)))
    push_cast
    linarith
theorem ztail_of {n : ℕ} {x δ : ℝ} (hx : 0 ≤ x) (h : x * (2 * zProxy n) ≤ 523250 ^ 2)
    (hδ : 2560.03 ≤ δ * ∑ i ∈ range 45, x ^ i / i.factorial) (pos : 0 ≤ δ) : ZTail n δ := fun S k hS => by
  have low : 0 < zProxy n := add_pos_of_pos_of_nonneg (by norm_num) (by positivity)
  refine (ztail n S k hS).trans ?_
  have a : exp (-(523250 ^ 2 / (2 * zProxy n))) ≤ exp (-x) :=
    exp_le_exp.2 (neg_le_neg ((le_div_iff₀ (by positivity)).2 h))
  have b := hδ.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx 45) pos)
  rw [exp_neg x] at a
  refine (mul_le_mul_of_nonneg_left a (by norm_num)).trans ?_
  rwa [← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
end Graupel.Luck.ZTail

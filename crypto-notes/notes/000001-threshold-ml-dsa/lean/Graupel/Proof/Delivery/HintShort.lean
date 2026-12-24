import Graupel.Proof.Delivery.HintPlan
import Graupel.Proof.Delivery.HintShortForm
import Graupel.Proof.Delivery.HintShortSquare
import Graupel.Proof.Delivery.RoundsBase
open Graupel.Luck.Ideal Graupel.Proof
/-! # Graupel: the second part of the response is seldom long

Before the signers round, the second part y2 + c s2 is the scaled nonce plus the noise plus c s2. Its linear forms have at
most the exponential moments of normal values, so its squared length has a Chernoff bound. Rounding moves each
coefficient by at most half a unit for each signer. -/
noncomputable section
namespace Graupel.Luck.Hint.Short
open Classical Finset Real Common Graupel.Luck.Ideal Graupel.Luck.Tail
open Common (mean mean_mono mean_mul mean_bind' mean_pure')
open scoped ENNReal
set_option exponentiation.threshold 1600

theorem keyed_second {s : Pair} (hs : s ∈ testedKey.support) (i : Place) : |s.2 i| ≤ 4 := by
  have h : s ∈ Stock.key.support := by
    simp only [testedKey, testedKey, given] at hs
    split_ifs at hs with h
    · rw [PMF.support_filter] at hs; exact hs.2
    · exact hs
  have h' : s ∈ ((boxInt 5 (-4) 8).bind fun a => (boxInt 6 (-4) 8).map (Prod.mk a)).support := h
  obtain ⟨a, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 h'
  obtain ⟨b, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  simp only [boxInt, PMF.monad_map_eq_map] at hv
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  have := (v i).isLt
  simp only
  rw [abs_le]; constructor <;> omega
/-- The law of the residues and the noise. -/
abbrev law : PMF (Residues × (Party → Use.Coins .narrowNoise)) :=
  do let φ ← unif Residues; let u' ← unif (Party → Use.Coins .narrowNoise); pure (φ, u')
/-- The second part before rounding, for the centre b. -/
def clear (S : Finset Party) (k : Fin 7) (b : Place → ℝ) (z : Residues × (Party → Use.Coins .narrowNoise)) (i : Place) : ℝ :=
  (scaledNonce (nonce (plainBlock z.1) k)).2 i + ∑ j ∈ S, (Noise.narrow.value (z.2 j i) : ℝ) / 2 ^ Noise.narrow.bits + b i
/-- A bound on the variance of a coefficient, for n signers. -/
def proxy (n : ℕ) : ℝ := 207142500 + n * 1729333
theorem clear_form (S : Finset Party) (k : Fin 7) (b g : Place → ℝ) {n : ℕ} (hn : #S ≤ n) :
    mean law (fun z => .ofReal (exp (∑ i, g i * clear S k b z i))) ≤
      .ofReal 1.008 * .ofReal (exp (∑ i, (proxy n * g i ^ 2 / 2 + b i * g i))) := by
  let Δ : ℝ := 8380417 * 32876 / 349707832321
  have split (φ : Residues) (u : Party → Use.Coins .narrowNoise) :
      ENNReal.ofReal (exp (∑ i, g i * clear S k b (φ, u) i)) = .ofReal (exp (∑ i, b i * g i)) *
        (.ofReal (exp (∑ i, g i * Δ * (nonce (Plan.blockOf φ) k).2 i)) *
        .ofReal (exp (∑ i, g i * ∑ j ∈ S, (Noise.narrow.value (u j i) : ℝ) / 2 ^ Noise.narrow.bits))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← sum_add_distrib,
      ← sum_add_distrib]
    refine congrArg (fun r => ENNReal.ofReal (exp r)) (sum_congr rfl fun i _ => ?_)
    have : (scaledNonce (nonce (plainBlock φ) k)).2 i = Δ * (nonce (Plan.blockOf φ) k).2 i := by
      show _ * _ = _
      congr 2
    rw [clear, this]; ring
  simp only [law, mean_bind', mean_pure', split, mean_mul]
  refine (mul_le_mul' le_rfl (mean_mono _ fun φ _ => mul_le_mul' le_rfl (noise_form .narrow S g))).trans ?_
  simp only [mul_comm _ (ENNReal.ofReal (1.008 * _)), mean_mul]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (nonce_form k fun i => g i * Δ))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    mul_assoc, mul_left_comm, ← exp_add, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
  have a : 8147.62 * 20480 * Δ ^ 2 ≤ 207142500 / 2 := by norm_num [Δ]
  have few : (#S : ℝ) ≤ n := by exact_mod_cast hn
  have c := mul_le_mul few variance_narrow (variance_nonneg _) (Nat.cast_nonneg _)
  have G : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sum_add_distrib, mul_pow, ← sum_div, ← mul_sum, ← sum_mul, proxy]
  nlinarith [mul_le_mul_of_nonneg_right a G, mul_le_mul_of_nonneg_right c G]
/-- Rounding moves the squared length by a factor and a term. -/
theorem rounded_le {S : Finset Party} (hS : S.Nonempty) {n : ℕ} (hn : #S ≤ n) (k : Fin 7) (s : Pair) (c : Challenge)
    (u : Party → Use.Coins .wideNoise) (z : Residues × (Party → Use.Coins .narrowNoise)) {η : ℝ} (hη : 0 < η) :
    ∑ i, (rest S s c (sharesClear S (nonce (plainBlock z.1) k) u z.2) i : ℝ) ^ 2 ≤
      (1 + η) * ∑ i, clear S k (fun i => (scale c s.2 i : ℤ)) z i ^ 2 + 1536 * ((1 + 1 / η) * (n / 2 + 1) ^ 2) := by
  have one (i : Place) : (rest S s c (sharesClear S (nonce (plainBlock z.1) k) u z.2) i : ℝ) ^ 2 ≤
      (1 + η) * clear S k (fun i => (scale c s.2 i : ℤ)) z i ^ 2 + (1 + 1 / η) * (n / 2 + 1) ^ 2 := by
    have e := sum_rounded hS Noise.narrow.bits ((scaledNonce (nonce (plainBlock z.1) k)).2 i)
      fun j => Noise.narrow.value (z.2 j i)
    have tiny : (1 : ℝ) / 2 ^ (Noise.narrow.bits + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have few : (#S : ℝ) ≤ n := by exact_mod_cast hn
    have near : |(rest S s c (sharesClear S (nonce (plainBlock z.1) k) u z.2) i : ℝ) -
        clear S k (fun i => (scale c s.2 i : ℤ)) z i| ≤ n / 2 + 1 := by
      refine le_trans (le_of_eq (congrArg _ ?_)) (e.trans (by linarith))
      simp only [rest, clear, Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum, add_sub_add_right_eq_sub]
      rfl
    generalize (rest S s c (sharesClear S (nonce (plainBlock z.1) k) u z.2) i : ℝ) = x at near ⊢
    generalize clear S k (fun i => (scale c s.2 i : ℤ)) z i = y at near ⊢
    have sq : (x - y) ^ 2 ≤ (n / 2 + 1) ^ 2 := by rw [← sq_abs]; gcongr
    have mix : x ^ 2 ≤ (1 + η) * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 := by
      have : (1 + η) * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 - x ^ 2 = (η * y - (x - y)) ^ 2 / η := by field_simp; ring
      linarith [div_nonneg (sq_nonneg (η * y - (x - y))) hη.le]
    exact mix.trans (by gcongr)
  refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
theorem markov {α : Type} (p : PMF α) (X : α → ℝ) {P : α → Prop} {t B : ℝ} (hB : 0 ≤ B) (hP : ∀ a, P a → t ≤ X a)
    (h : mean p (fun a => .ofReal (exp (X a))) ≤ .ofReal B) : Ideal.chance p P ≤ exp (-t) * B := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul' le_rfl h)
  rw [← mean_mul, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  beta_reduce
  by_cases e : P a
  · rw [Set.indicator_of_mem (show a ∈ {x | P x} from e), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith [hP a e])))
  · rw [Set.indicator_of_notMem (show a ∉ {x | P x} from e)]; exact zero_le
/-- The bound for each slope θ and each margin η. The number x bounds the exponent for each pair of coefficients. -/
theorem short_of {n : ℕ} {L δ θ η x : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (hη : 0 < η) (hx : 0 ≤ x)
    (room : 768 * x * (2 * proxy n) ≤ θ * ((L - 1536 * ((1 + 1 / η) * (n / 2 + 1) ^ 2)) / (1 + η) - 1536 * 196 ^ 2 / (1 - θ)))
    (hδ : 1.008 * ((1 - θ) * ∑ i ∈ range 6, x ^ i / i.factorial)⁻¹ ^ 768 ≤ δ) : ShortOften n L δ := by
  intro S k s c u hS hn hs hc
  obtain ⟨⟨o, ho⟩, -⟩ := hc
  have pos : 0 < proxy n := add_pos_of_pos_of_nonneg (by norm_num) (by positivity)
  have gap : 0 < 1 - θ := by linarith
  let l := θ / (2 * proxy n)
  have hl : 0 ≤ l := by positivity
  have back : 2 * l * proxy n = θ := by simp only [l]; field_simp
  have centre : ∑ i, ((scale c s.2 i : ℤ) : ℝ) ^ 2 ≤ 1536 * 196 ^ 2 := by
    have one (i : Place) : ((scale c s.2 i : ℤ) : ℝ) ^ 2 ≤ 196 ^ 2 := by
      have csum : ∑ m, |c m| ≤ 49 := ho ▸ sampleInBall_sum o
      have : |scale c s.2 i| ≤ 196 := (Ideal.abs_scale_le _ _ (keyed_second hs) i).trans (by linarith)
      have : |((scale c s.2 i : ℤ) : ℝ)| ≤ 196 := by exact_mod_cast this
      rw [← sq_abs]; gcongr
    exact (sum_le_card_nsmul univ _ _ fun i _ => one i).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
  have mgf := square_mgf law (clear S k fun i => (scale c s.2 i : ℤ)) (fun i => (scale c s.2 i : ℤ)) hl (back ▸ hθ')
    ENNReal.ofReal_ne_top fun g => clear_form S k _ g hn
  rw [back, ← ENNReal.ofReal_mul (by norm_num), Fintype.card_fin] at mgf
  let R := (L - 1536 * ((1 + 1 / η) * (n / 2 + 1) ^ 2)) / (1 + η)
  refine (markov law _ (t := l * R) (by positivity) (fun z hz => mul_le_mul_of_nonneg_left ?_ hl) mgf).trans
    (le_trans ?_ hδ)
  · rw [div_le_iff₀' (by positivity)]
    linarith [rounded_le hS hn k s c u z hη]
  · have root : (√(1 - θ))⁻¹ ^ (6 * 256) = (1 - θ)⁻¹ ^ 768 := by
      rw [show 6 * 256 = 2 * 768 from rfl, pow_mul, inv_pow, sq_sqrt gap.le]
    have series : 0 < ∑ i ∈ range 6, x ^ i / i.factorial :=
      sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
    have fall : exp (-(l * R)) * exp (l * (∑ i, ((scale c s.2 i : ℤ) : ℝ) ^ 2) / (1 - θ)) ≤
        (∑ i ∈ range 6, x ^ i / i.factorial)⁻¹ ^ 768 := by
      have a : 768 * x ≤ l * (R - 1536 * 196 ^ 2 / (1 - θ)) := by
        rw [show l * (R - 1536 * 196 ^ 2 / (1 - θ)) = θ * (R - 1536 * 196 ^ 2 / (1 - θ)) / (2 * proxy n) by
          simp only [l]; ring, le_div_iff₀ (by positivity)]
        exact room
      have b : l * (∑ i, ((scale c s.2 i : ℤ) : ℝ) ^ 2) / (1 - θ) ≤ l * (1536 * 196 ^ 2 / (1 - θ)) := by
        rw [mul_div_assoc]; gcongr
      calc _ ≤ exp ((768 : ℕ) * -x) := by rw [← exp_add]; exact exp_le_exp.2 (by push_cast; linarith)
        _ = (exp x)⁻¹ ^ 768 := by rw [exp_nat_mul, exp_neg]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_anti₀ series (sum_le_exp_of_nonneg hx 6)) _
    rw [root, mul_inv, mul_pow, mul_left_comm, mul_left_comm (exp _)]
    gcongr
/-- The same where L is 1.12 times the mean. -/
theorem shorts' : ShortOften 8 3.8e11 0.007 ∧ ShortOften 32 4.51e11 0.0085 ∧ ShortOften 64 5.46e11 0.01 := by
  refine ⟨short_of (θ := 0.106) (η := 0.0003) (x := 0.11855) ?_ ?_ ?_ ?_ ?_ ?_,
    short_of (θ := 0.104) (η := 0.001) (x := 0.11608) ?_ ?_ ?_ ?_ ?_ ?_,
    short_of (θ := 0.103) (η := 0.0017) (x := 0.11477) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [proxy, sum_range_succ, Nat.factorial]
end Graupel.Luck.Hint.Short

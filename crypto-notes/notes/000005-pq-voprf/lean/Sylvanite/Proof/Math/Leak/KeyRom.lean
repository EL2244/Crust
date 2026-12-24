import Sylvanite.Proof.Math.Leak.KeyMain
import Sylvanite.Proof.Math.Leak.HopRom
/-! The one-key core with leakage in the random-oracle model. -/
open ENNReal
namespace Sylvanite.Leak
open Final Suite Seeding Scheme
open Sylvanite.Comp hiding pure

theorem rate_factor : (1 - (19 / 20 : ℝ≥0∞) ^ 256)⁻¹ ≤ 1 + 1 / 2 ^ 18 := by
  have e : ((19 / 20 : ℝ≥0∞)) = ((19 / 20 : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h : (19 / 20 : NNReal) ^ 256 ≤ 1 / (2 ^ 18 + 1) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
  have e2 : (1 + 1 / 2 ^ 18 : ℝ≥0∞) = ((1 + 1 / 2 ^ 18 : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (by norm_num)]; norm_num
  rw [e, e2, ← ENNReal.coe_pow, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.inv_le_iff_le_mul
    (by simp) (by simp), ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (tsub_le_tsub_left h 1) _)
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_sub (by rw [div_le_one (by positivity)]; norm_num)]
  norm_num

theorem rate_tail {x : ℝ≥0∞} (h : x ≤ (901 / 1000) ^ 4096) :
    ((19 / 20 : ℝ≥0∞) ^ 4096)⁻¹ * x ≤ 1 / 2 ^ 256 := by
  have e : (901 / 1000 : ℝ≥0∞) ^ 16 ≤ (19 / 20) ^ 16 * (1 / 2) := by
    have : ((901 / 1000 : NNReal)) ^ 16 ≤ (19 / 20) ^ 16 * (1 / 2) := by
      rw [← NNReal.coe_le_coe]; norm_num
    have := ENNReal.coe_le_coe.2 this
    simpa [ENNReal.coe_div] using this
  have e' := pow_le_pow_left' e 256
  rw [← pow_mul, mul_pow, ← pow_mul] at e'
  refine (mul_le_mul_right (h.trans e') _).trans (le_of_eq ?_)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ (by simp)) (pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))),
    one_mul, one_div, one_div, ENNReal.inv_pow]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {L : N.Shows}
  {kept : Kept C N} {n : ℕ}

theorem keyTapes : KeyTapes T.model fun q =>
    ((P.keyTries + 1) * (P.keyTries + q) : ℕ) / Fintype.card Digest :=
  fun K _ h => keyTapes_romT T.β K h

theorem qb_attempt (t) : ((C.seeding N).keyAttempt t).QBound (T.cpk + 2) := by
  refine .bind' (m := T.cpk + 1) (Cost.ask _) (fun r => ?_) (by omega)
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (Cost.subst (fun _ => Cost.ask _)
          ((T.faithful.pk .. ▸ T.costPk.prove ..).of_sample _)) fun π => ?_
        split
        exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

/-- The typed game of `cache X` against the protocol with ideal coins. -/
theorem typed_le (t₀) {X : OneAdv T.model ℕ} {qH qE qV} (h : X.Bounded qH qE qV) :
    T.model.run (typedOmu (cache T.W t₀ X)) true ≤
      (C.suite N).omuAdv (T.forger t₀ X) + (C.seeding N).keyErr T.ε (qH + (T.cv + 1) * qE + 4) :=
  (typedOmu_byte ..).trans_le
    (byte_omu_le _ T.faithful (byteForger_bounded T.β (cache_bounded (W := T.W) T.costCl t₀ h)))

/-- If 4096 attempts all fail with chance at most `0.901^4096`, the leakage costs a factor
`1 + 2^-18` and two small terms. -/
theorem one_le_rom (h : KeyShows L kept n) (hk : P.keyTries = 256)
    (hf : T.model.run (allFail T.model 4096) true ≤ (901 / 1000) ^ 4096) (t₀)
    {A : OneAdv T.model Shown} {qH qE qV q} (hA : A.Bounded qH qE qV) (hq : qH + 256 ≤ q) :
    (freshL L T.W T.Good).omuAdv (one A) ≤ (1 + 1 / 2 ^ 18) *
      T.model.run (typedOmu (cache T.W t₀ (redKey L T.W kept A))) true + q / 2 ^ num(digestBits - 10) + 1 / 2 ^ 256 := by
  refine (one_le_rate h T.W_ok T.ctFirst T.pk_inj T.pointwise (keyTapes T) t₀ (fun k => (hA k).1)
    (θ := 19 / 20) (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num) (by simp)
    (by omega) 4096).trans ?_
  have e : (((P.keyTries + 1) * (P.keyTries + qH) : ℕ) : ℝ≥0∞) / Fintype.card Digest
      ≤ (257 * q : ℕ) / 2 ^ num(digestBits) := by
    rw [Nizk.KeyCfg.card_digest, hk]; gcongr; omega
  have f : (1 - (19 / 20 : ℝ≥0∞) ^ P.keyTries)⁻¹ ≤ 1 + 1 / 2 ^ 18 := hk ▸ rate_factor
  have two : (1 + 1 / 2 ^ 18 : ℝ≥0∞) ≤ 2 := by
    rw [← one_add_one_eq_two]; gcongr; rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
  have g : (2 : ℝ≥0∞) * ((257 * q : ℕ) / 2 ^ num(digestBits)) + (257 * q : ℕ) / 2 ^ num(digestBits) ≤ q / 2 ^ num(digestBits - 10) := by
    calc _ = 771 * ((q : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹) := by push_cast; rw [div_eq_mul_inv]; ring
      _ ≤ 2 ^ 10 * (q * (2 ^ 10 * 2 ^ num(digestBits - 10))⁻¹) := by rw [← pow_add]; gcongr; norm_num
      _ = _ := by
        rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ← mul_assoc (2 ^ 10),
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, div_eq_mul_inv]
  grw [rate_tail hf, e, f, mul_add, ← g]
  grw [mul_le_mul_left two ((257 * q : ℕ) / 2 ^ num(digestBits))]
  exact le_of_eq (by ring)

theorem closed_leak {K U : ℕ} (hK : K ≤ 2 ^ 13) (hU : 1 ≤ U) {X y : ℝ≥0∞}
    (h : y ≤ K * X + K * U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200) :
    (1 + 1 / 2 ^ 18) * y + U / 2 ^ num(digestBits - 10) + 1 / 2 ^ 256 ≤
      (K + 1 : ℕ) * X + (K + 1 : ℕ) * U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 := by
  have pw (a b c : ℕ) (e : a + b = c) : ((2 : ℝ≥0∞) ^ c)⁻¹ = (2 ^ a)⁻¹ * (2 ^ b)⁻¹ := by
    rw [← e, pow_add, ENNReal.mul_inv (by simp) (by simp)]
  have q (a : ℕ) (e : 2 ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ 4⁻¹ :=
    ENNReal.inv_le_inv.2 (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two e))
  have four : (4⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ : ℝ≥0∞) = 1 := by
    rw [← ENNReal.mul_inv_cancel (a := 4) (by simp) (by simp)]; ring
  have k : (2 ^ 18 : ℝ≥0∞)⁻¹ * K ≤ 4⁻¹ := by
    calc _ ≤ (2 ^ 18 : ℝ≥0∞)⁻¹ * 2 ^ 13 := by gcongr; exact_mod_cast hK
      _ = (2 ^ 5)⁻¹ := by
        rw [pw 5 13 18 rfl, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
      _ ≤ _ := q 5 (by norm_num)
  have u : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast hU
  have k1 : (2 ^ 18 : ℝ≥0∞)⁻¹ * K ≤ 1 := k.trans (ENNReal.inv_le_one.2 (by norm_num))
  have e1 : (2 ^ 18 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have e2 : ((2 : ℝ≥0∞) ^ num(digestBits - 5))⁻¹ = 2 * (2 ^ num(digestBits - 4))⁻¹ := by
    rw [pw 1 num(digestBits - 5) num(digestBits - 4) rfl, ← mul_assoc, pow_one, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  rw [e2, pw num(digestBits - 10 - level) num(level) num(digestBits - 10) rfl, pw num(256 - level) num(level) 256 rfl]
  set v := ((2 : ℝ≥0∞) ^ num(level))⁻¹
  have e3 : (2 ^ 18 : ℝ≥0∞)⁻¹ * (2 ^ 200)⁻¹ ≤ 4⁻¹ * (U * v) := by
    rw [← pw 18 200 218 rfl, pw num(218 - level) num(level) 218 rfl]
    exact mul_le_mul' (q _ (by norm_num)) (le_mul_of_one_le_left' u)
  calc _ ≤ (1 + (2 ^ 18)⁻¹) * (K * X + K * U * v + U ^ 2 * (2 ^ num(digestBits - 4))⁻¹ + (2 ^ 200)⁻¹)
        + U * (4⁻¹ * v) + 4⁻¹ * (U * v) := by
        gcongr
        exacts [ENNReal.inv_le_inv.1 (q num(digestBits - 10 - level) (by norm_num)), ENNReal.inv_le_inv.1 (q num(256 - level) (by norm_num)),
          le_mul_of_one_le_left' u]
    _ = K * X + K * U * v + U ^ 2 * (2 ^ num(digestBits - 4))⁻¹ + (2 ^ 200)⁻¹ + ((2 ^ 18)⁻¹ * K * X
        + (2 ^ 18)⁻¹ * K * (U * v) + (2 ^ 18)⁻¹ * (U ^ 2 * (2 ^ num(digestBits - 4))⁻¹) + (2 ^ 18)⁻¹ * (2 ^ 200)⁻¹)
        + U * (4⁻¹ * v) + 4⁻¹ * (U * v) := by ring
    _ ≤ K * X + K * U * v + U ^ 2 * (2 ^ num(digestBits - 4))⁻¹ + (2 ^ 200)⁻¹ + (1 * X
        + 4⁻¹ * (U * v) + 1 * (U ^ 2 * (2 ^ num(digestBits - 4))⁻¹) + 4⁻¹ * (U * v))
        + U * (4⁻¹ * v) + 4⁻¹ * (U * v) := by gcongr
    _ = K * X + X + (K * U * v + (4⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹) * (U * v)) + U ^ 2 * (2 * (2 ^ num(digestBits - 4))⁻¹)
        + (2 ^ 200)⁻¹ := by ring
    _ = _ := by rw [four]; ring

end Sylvanite.Leak

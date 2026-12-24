import MoulinTables.Statement.Honest
import Common.Tools.Mean

/-! # The verdict passes often -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Finset Function Classical Real
open MoulinCores (Chal bits)
open scoped ENNReal

theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by rw [bits, rpow_neg two_pos.le, rpow_natCast, one_div]
theorem bits_le {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : bits x ≤ 1 / 2 ^ n := by
  rw [← bits_nat]; exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos two_pos _
theorem circle_three : Row.three.circle = 2 ^ 17 / (8 / 3 * (516 * 8380417 / 2 ^ 17)) := by
  simp only [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, Common.q]; norm_num
theorem level_three : Row.three.level ≤ 0.5322 := by
  have r : 1.63299 ≤ √Row.three.v₁ := le_sqrt_of_sq_le (by simp only [Row.v₁, Row.v₂]; norm_num)
  have s : Row.three.step₁ = 516 * 8380417 / 2 ^ 17 := by simp only [Row.step₁, Row.k₁, Row.k₂, Row.n, Common.q]; norm_num
  have : 3140 / (√Row.three.v₁ * Row.three.step₁) ≤ 3140 / (1.63299 * (516 * 8380417 / 2 ^ 17)) := by rw [s]; gcongr
  show 9.13 * _ ≤ _
  norm_num at this ⊢; linarith
/-- The gap `ω₀` is within the range of the bounds on the tables. -/
theorem widest_le {m : ℕ} (hm : m + 1 ≤ 5200300) : widest m ≤ Row.three.mostWide := by
  have hm' : (m : ℝ) + 1 ≤ 5200300 := by exact_mod_cast hm
  have r : √((m : ℝ) + 1) ≤ 2280.42 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have L0 : 0 < Row.three.circle := by rw [circle_three]; positivity
  have L1 : Row.three.circle ≤ 1.48984 := by rw [circle_three]; norm_num
  have c : lead m ≤ Row.three.level / Row.three.circle + (10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime + 1 / 2 ^ 40) := by
    rw [lead, div_le_iff₀ (by positivity)]
    have := Int.ceil_lt_add_one (2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime) : ℝ)
    linarith
  have e : (prime : ℝ) = 506115506930881 := by norm_num [prime, Common.q]
  have x : 10.9 * √((m : ℝ) + 1) / 2 ^ 22 + 25 * (m + 2) / prime + 1 / 2 ^ 40 ≤ 0.005927 := by
    rw [e]; have : 25 * ((m : ℝ) + 2) / 506115506930881 ≤ 3e-7 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have y : margin m ≤ Row.three.circle * 0.005927 := by
    have := mul_le_mul_of_nonneg_left (c.trans (add_le_add_right x _)) L0.le
    rw [mul_add, mul_div_cancel₀ _ L0.ne'] at this
    rw [margin]; linarith
  show Row.three.circle / 128 + 2 * margin m ≤ 0.0294
  linarith

/-- The part of `e^θ` that the verdict surely gives. -/
def kept (r : Row) (ω θ : ℝ) : ℝ := if -r.farEnd ω ≤ θ ∧ θ ≤ r.topEnd then min (exp θ) (exp (r.level - bits 14)) else 0
theorem kept_nonneg (r : Row) (ω θ : ℝ) : 0 ≤ kept r ω θ := by unfold kept; split_ifs; exacts [by positivity, le_rfl]
theorem mean_kept (ht : TableBounds) (r : Row) {ν : Pair} {ω : ℝ} (hν : ShortShift ν) (hω : ω ≤ r.mostWide) :
    .ofReal 0.999 ≤ mean r.table fun x => .ofReal (kept r ω (logRatio r ν x)) := by
  obtain ⟨N, -, -, lack', -⟩ := ht r ν ω hν hω
  have b1 := bits_le (x := 52) (n := 20) (by norm_num); have b2 := bits_le (x := 68.1) (n := 20) (by norm_num)
  have lo : ENNReal.ofReal (1 - bits 52) ≤ mean r.table fun x => .ofReal (exp (logRatio r ν x)) :=
    (ENNReal.ofReal_le_ofReal (show _ ≤ tiltTotal r ν by linarith [(abs_le.1 N).1])).trans ENNReal.ofReal_toReal_le
  have hi : (mean r.table fun x => .ofReal (exp (logRatio r ν x))) ≤
      (mean r.table fun x => .ofReal (kept r ω (logRatio r ν x))) + lack r ν ω := by
    rw [lack, ← mean_add]
    refine mean_mono _ fun x _ => ?_
    simp only [kept]
    split_ifs
    · rw [add_zero]
      rcases le_total (exp (logRatio r ν x)) (exp (r.level - bits 14)) with h | h
      · rw [min_eq_left h]; exact le_self_add
      · rw [min_eq_right h]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    · exact le_add_left le_add_self
  have := lo.trans (hi.trans (add_le_add_right lack' _))
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (bits_pos _).le] at this
  exact (ENNReal.ofReal_le_ofReal (by norm_num at b1 b2 ⊢; linarith)).trans this

variable {m : ℕ}
/-- Under a small face, the chance over the coin and the hidden `υ`. -/
theorem pass_at (hv : Verdict) (hm : m + 1 ≤ 5200300) {s : Pair} {c : Chal} (hc : Fit c) (hν : ShortShift (shift c s)) (n : Nonce m)
    (hn : n.reply = (fun i => (product n.x s i : Short)) - ∑ U, n.known U - n.hidden) (φ : Face m) (hφ : φ.Small) (a : Fp) :
    .ofReal (0.563 * kept .three (widest m) (logRatio .three (shift c s) n.x)) ≤ mean (unif Fp) fun y => mean Row.three.coin fun E =>
      ind ((Kit.mk φ (a, y) E).Passes .three (index m (statistic s n c + (Kit.mk φ (a, y) E).mask))) := by
  obtain ⟨⟨r0, -⟩, h⟩ := hv m s c n φ a hm hc hν hφ hn
  set rate := passRate n.toCover φ c (statistic s n c + (Kit.mk φ (a, 0) 0).mask)
  set θ := logRatio .three (shift c s) n.x
  have ε := bits_le (x := Row.three.testBits) (n := 20) (by norm_num [Row.testBits])
  have low : 0.564 ≤ rate := by
    refine le_trans ?_ r0
    have w : widest m ≤ 0.0294 := widest_le hm
    have l := level_three
    have : (1 - 0.0351 : ℝ) ^ 16 ≤ exp (-0.0351) ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-0.0351 : ℝ)]) _
    rw [← exp_nat_mul] at this
    exact le_trans (by norm_num) (this.trans (exp_le_exp.2 (by push_cast; linarith)))
  have f (x : ℝ) (hx : 0 ≤ x) : 0.563 * x ≤ rate * x * (1 - bits Row.three.testBits) := by
    have : 0.563 ≤ rate * (1 - bits Row.three.testBits) := by norm_num at ε ⊢; nlinarith [bits_pos Row.three.testBits]
    nlinarith
  have e : (mean (unif Fp) fun y => mean Row.three.coin fun E =>
      ind ((Kit.mk φ (a, y) E).Passes .three (index m (statistic s n c + (Kit.mk φ (a, y) E).mask)))) =
      (do pure (← unif Fp, ← Row.three.coin) : PMF (Fp × ℕ × ℕ)).toOuterMeasure
        {y | (Kit.mk φ (a, y.1) y.2).Passes .three (index m (statistic s n c + (Kit.mk φ (a, 0) 0).mask))} := by
    rw [← mean_ind]; simp only [mean_bind', mean_pure']; rfl
  rw [e]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  unfold kept
  split_ifs with k
  · obtain ⟨-, b, c'⟩ := h k.1
    rcases le_total θ (Row.three.level - bits 15) with t | t
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ((f _ (exp_pos _).le).trans (b t))
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ((f _ (exp_pos _).le).trans (c' t k.2))
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

/-- The same chance over all draws of a kit. -/
theorem pass_kit (hv : Verdict) (hk : KnownErrors) (hm : m + 1 ≤ 5200300) {s : Pair} {c : Chal} (hc : Fit c) (hν : ShortShift (shift c s))
    (n : Nonce m) (hn : n.reply = (fun i => (product n.x s i : Short)) - ∑ U, n.known U - n.hidden) (pool : Fin m → Fp) :
    .ofReal (0.562 * kept .three (widest m) (logRatio .three (shift c s) n.x)) ≤
      mean (unif (Fin m → Fp)) fun υ => mean (unif (Fp × Fp)) fun hid => mean Row.three.coin fun E => mean (unif Dial) fun o =>
        let κ := Kit.mk ⟨fun U => (pool U, υ U), o - E.1 - scaledSum (fun U => (pool U, υ U)) hid⟩ hid E
        ind (κ.Passes .three (index m (statistic s n c + κ.mask))) := by
  set K := kept .three (widest m) (logRatio .three (shift c s) n.x)
  have K0 : 0 ≤ K := kept_nonneg ..
  have small : ENNReal.ofReal 0.999 ≤ mean (unif (Fin m → Fp)) fun υ => ind (Face.Small ⟨fun U => (pool U, υ U), 0⟩) := by
    have a := mean_ind_add_not (unif (Fin m → Fp)) fun υ => Face.Small ⟨fun U => (pool U, υ U), 0⟩
    have b := (hk m).1 pool 0
    rw [← mean_ind] at b
    have := a.ge.trans (add_le_add_right b _)
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (bits_pos _).le] at this
    have b1 := bits_le (x := 340) (n := 20) (by norm_num)
    exact (ENNReal.ofReal_le_ofReal (by norm_num at b1 ⊢; linarith)).trans this
  calc _ ≤ ENNReal.ofReal (0.563 * K) * .ofReal 0.999 := by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ mean (unif (Fin m → Fp)) fun υ => .ofReal (0.563 * K) * ind (Face.Small ⟨fun U => (pool U, υ U), 0⟩) := by
        rw [mean_mul]; exact mul_le_mul_right small _
    _ ≤ _ := mean_mono _ fun υ _ => ?_
  by_cases hs : Face.Small ⟨fun U => (pool U, υ U), 0⟩
  swap; · rw [ind_neg hs, mul_zero]; exact zero_le
  rw [ind_pos hs, mul_one]
  set P : Fin m → Fp × Fp := fun U => (pool U, υ U)
  have shiftO (hid : Fp × Fp) (E : ℕ × ℕ) (g : Dial → ℝ≥0∞) :
      (mean (unif Dial) fun o => g (o - E.1 - scaledSum P hid)) = mean (unif Dial) g := by
    simpa only [sub_sub, Equiv.subRight_apply] using mean_unif_equiv (Equiv.subRight ((E.1 : Dial) + scaledSum P hid)) g
  have e (hid : Fp × Fp) (E : ℕ × ℕ) := shiftO hid E fun e =>
    ind ((Kit.mk ⟨P, e⟩ hid E).Passes .three (index m (statistic s n c + (Kit.mk ⟨P, e⟩ hid E).mask)))
  simp only [e]
  rw [mean_unif_prod]
  refine le_mean _ fun a _ => ?_
  simp only [mean_comm Row.three.coin (unif Dial)]
  rw [mean_comm (unif Fp) (unif Dial)]
  exact le_mean _ fun e _ => pass_at hv hm hc hν n hn ⟨P, e⟩ hs a

end MoulinTables.Honest

namespace MoulinTables
open Common Common.KeyOnly Function
open scoped ENNReal
open Honest in
theorem passRate_of (hv : Verdict) (hk : KnownErrors) (hs : Shifts) (ht : TableBounds) : PassRate := by
  intro p key c known pool ok h1 h2 hkey hc
  have hν := hs key.2 c h1 h2 hkey hc
  have hm := ok.sizes.2.1
  rw [← mean_ind]
  simp only [Vault.answer, mean_bind', mean_pure', Vault.Passes, update_self]
  calc _ ≤ ENNReal.ofReal 0.562 * .ofReal 0.999 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ mean Row.three.table fun x => .ofReal 0.562 * .ofReal (kept .three (widest p.seeds) (logRatio .three (shift c key.2) x)) := by
        rw [mean_mul]; exact mul_le_mul_right (mean_kept ht .three hν (widest_le hm)) _
    _ ≤ _ := mean_mono _ fun x _ => le_mean _ fun r _ => le_mean _ fun μ _ => by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact pass_kit hv hk hm hc hν ⟨⟨known, _⟩, x, r, μ⟩ rfl pool

end MoulinTables

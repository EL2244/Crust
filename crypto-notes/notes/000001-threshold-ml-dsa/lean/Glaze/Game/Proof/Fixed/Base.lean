import Glaze.Game.Proof.Fixed.Plan
import Glaze.Game.Proof.Fixed.BaseA
import Glaze.Game.Proof.Fixed.BaseB
import Glaze.Game.Proof.Fixed.BaseC
import Glaze.Game.Proof.Fixed.BaseD
import Pingo.Scores.Proof.Fixed.Sharp

/-! # The price of the sampler at the variances of the rows -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Classical Real JointTest JointTest.Proof
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants
open scoped ENNReal
set_option exponentiation.threshold 900

theorem close_under {a b n : ℕ} (b0 : 0 < b) (lo : 496 * b < a) (hi : a ≤ 496 * 4 ^ 12 * b) (h : Under ((a, b), n)) :
    SampClose a b (16384 : ℕ) (n / 2 ^ 131) (2 ^ (-23 : ℝ)) := by
  obtain ⟨r, hr, hm, h1, h2⟩ := cover a b b0 lo hi
  have b1 : (0 : ℝ) < b := Nat.cast_pos.2 b0
  obtain ⟨par, chi, db, -⟩ := cert_all r hr ((a : ℝ) / b) (by rw [le_div_iff₀ b1]; exact_mod_cast h1)
    (by rw [div_le_iff₀ b1]; exact_mod_cast h2)
  obtain ⟨g, hg, hgr⟩ := List.any_eq_true.1 (List.all_eq_true.1 cover_bool r hr)
  rw [Bool.and_eq_true, beq_iff_eq] at hgr
  have ok := groups_ok g hg
  rw [full, Bool.and_eq_true, hgr.1, ← hm] at ok
  rw [← hm] at par chi db
  have c := chiR_le _ _ _ (K.heavy_sound_of K.partB _ ok.1) (a / b) (Nat.div_pos (by omega) b0) ((a : ℝ) / b) Nat.cast_div_le
  refine Asm.asm_of Fix.sNear ladEx a b b0 par (WAll.weightsOK_all a b b0 (by omega) hi) (Fix.fixErr a b b0 par) _ _
    (S.core _ _ par) chi db (a / b + 1) ((Nat.lt_mul_div_succ a b0).le.trans_eq (mul_comm ..)) 16384 (by norm_num) le_rfl _ ?_
  have k := (Nat.cast_le (α := ℝ)).2 h
  simp only [boundAt] at k
  generalize chiU _ (a / b) = U at c k
  generalize linOf _ (a / b + 1) = L at k ⊢
  generalize chiR _ _ = x at c ⊢
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k ⊢
  calc _ ≤ 16384 / 2 * 1.007 * (1.001 * (U / 2 ^ 264) + 1 / 2 ^ 118) + 16384 / 2 ^ 114 + 1.001 * (L : ℝ) / 2 ^ 104 := by linarith
    _ = (16384 * 1007 * (1001 * U + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 + 2002000 * L * 2 ^ 160) / (2000000 * 2 ^ 264) := by
      ring
    _ ≤ n * (2000000 * 2 ^ 133) / (2000000 * 2 ^ 264) := div_le_div_of_nonneg_right k (by norm_num)
    _ = _ := by ring

/-- The variances of the rows with their bounds. -/
def baseBounds : List ((ℕ × ℕ) × ℕ) := [
  ((13224998720, 5), 98990974052), ((4585845360, 60), 90391767381), ((13806248464, 6), 142352064182),
  ((4764864432, 72), 242103682689), ((14399998208, 7), 289619398837), ((4949883504, 84), 99394416817),
  ((15006247952, 8), 207847813923), ((5272152576, 96), 138757228255), ((15624997696, 9), 291492224034),
  ((5472171648, 108), 205588948764), ((16256247184, 11), 189085833130), ((5890209792, 132), 31076567702),
  ((17556246672, 13), 212421293435), ((6185997936, 156), 83553843968), ((17556246416, 14), 332936972090),
  ((6413017008, 168), 45144285043), ((13224997952, 8), 92875446987), ((4507152576, 96), 22033376198),
  ((15006246928, 12), 338693330536), ((5004228864, 144), 91458608852), ((16256245904, 16), 338552461311),
  ((5415055152, 192), 54681636522), ((16899994880, 20), 190446093822), ((5863381440, 240), 130175475296)]

theorem baseBounds_under : ∀ p ∈ baseBounds, Under p := by
  simp only [baseBounds, List.forall_mem_cons]
  obtain ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, _, _, _, _, _, _⟩ := And.intro underA (And.intro underB (And.intro underC underD))
  simp only [*, true_and]
  nofun

theorem rows_baseBounds : ∀ ρ ∈ rows, Rime.Constants.Fits (Spec.variance ρ false) (Spec.variance ρ true) ∧
    (0 < ρ.T ∧ 256 * ρ.T ≤ ρ.dev₁ ^ 2 ∧ 256 * (12 * ρ.T) + ρ.T * 8184 ^ 2 ≤ 12 * ρ.dev₂ ^ 2) ∧
    ∃ p ∈ baseBounds, ∃ p' ∈ baseBounds, p.1 = Spec.variance ρ false ∧ p'.1 = Spec.variance ρ true ∧
      496 * p.1.2 < p.1.1 ∧ 496 * p'.1.2 < p'.1.1 ∧ 1280 * p.2 + 1536 * p'.2 + 2 ^ 13 ≤ 690000000000000 := by decide +kernel

theorem devs_variance {ρ : Row} (T : 0 < ρ.T) (h₁ : 256 * ρ.T ≤ ρ.dev₁ ^ 2) (h₂ : 256 * (12 * ρ.T) + ρ.T * 8184 ^ 2 ≤ 12 * ρ.dev₂ ^ 2)
    (i : Fin (11 * 256)) : let v := Spec.variance ρ (decide (5 * 256 ≤ i.val)); ρ.devs i = √(v.1 / v.2) := by
  have T' : (0 : ℝ) < ρ.T := Nat.cast_pos.2 T
  have k : (ρ.T : ℝ) * 8184 ^ 2 ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast le_of_add_le_right h₂
  have e : i.divNat.val < 5 ↔ ¬ 5 * 256 ≤ i.val := by rw [Fin.coe_divNat]; omega
  simp only [Row.devs, Row.checked, Row.dev, e]
  by_cases h : 5 * 256 ≤ i.val
  · simp only [h, not_true, if_false, decide_true, Spec.variance]
    rw [sq_sqrt (div_nonneg (sub_nonneg.2 k) (by positivity)), Nat.cast_sub (Nat.le_sub_of_add_le h₂),
      Nat.cast_sub (le_of_add_le_right h₂)]
    congr 1; push_cast; field_simp; ring
  · simp only [h, not_false_iff, if_true, decide_false, Spec.variance]
    rw [sq_sqrt (by positivity), Nat.cast_sub h₁]
    congr 1; push_cast; field_simp; ring

theorem baseProgram : BaseProgram := by
  intro ρ hρ
  obtain ⟨fit, ⟨T, h₁, h₂⟩, ⟨v, n⟩, hp, ⟨v', n'⟩, hp', rfl, rfl, lo, lo', sum⟩ := rows_baseBounds ρ hρ
  have e1 : Spec.sampled ρ = (Rime.sampLaw (Spec.variance ρ false) (Spec.variance ρ true)).map (partsEquiv ℤ).symm := by
    rw [Rime.sampLaw, PMF.map_comp]; rfl
  have e2 : gaussVec ρ.devs = (gauss₂ √((Spec.variance ρ false).1 / (Spec.variance ρ false).2)
      √((Spec.variance ρ true).1 / (Spec.variance ρ true).2)).map (partsEquiv ℤ).symm := by
    ext y
    rw [JointTest.Proof.map_equiv_apply, Equiv.symm_symm, gauss₂_apply, gaussVec, indep_apply,
      prod_split (a := 5 * 256) (b := 6 * 256) rfl]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by rw [devs_variance T h₁ h₂, decide_eq_false (not_le.2 i.2)]; rfl)
      (prod_congr rfl fun i _ => by rw [devs_variance T h₁ h₂, decide_eq_true (Nat.le_add_right ..)]; rfl)
  have m := Pingo.Scores.Fixed.moment_at fit.1 fit.2.1.pos fit.2.2.pos (close_under fit.2.1.1 lo fit.2.1.2.2 (baseBounds_under _ hp))
    (close_under fit.2.2.1 lo' fit.2.2.2.2 (baseBounds_under _ hp'))
  rw [e1, e2]
  have fig : (690000000000000 : ℝ) / 2 ^ 131 ≤ 2 ^ (-81.7 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-81.7 : ℝ)), ← rpow_mul zero_le_two, show (-81.7 * (10 : ℕ) : ℝ) = -(817 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  refine (renyi_map (by norm_num) _ _ _).trans ((renyi_eq_sum _ _ _).trans_le (m.trans (ENNReal.ofReal_le_ofReal
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ?_ fig) (by norm_num))))))
  have a : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2⁻¹ ^ 118 := Glaze.Proof.two_rpow_le 118 (by norm_num)
  have s := (Nat.cast_le (α := ℝ)).2 sum
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at s
  calc _ ≤ 1280 * ((n : ℝ) / 2 ^ 131) + 1536 * (n' / 2 ^ 131) + 2⁻¹ ^ 118 := by linarith
    _ = (1280 * n + 1536 * n' + 2 ^ 13) / 2 ^ 131 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right s (by norm_num)

end Glaze.Game.Fixed

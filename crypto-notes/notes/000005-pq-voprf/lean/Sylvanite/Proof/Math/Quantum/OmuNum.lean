import Sylvanite.Proof.Math.Quantum.Omu
import Sylvanite.Proof.Math.Quantum.G9
import Sylvanite.Proof.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Protocol.HeadlineNum
/-! The terms of quantum unforgeability that KeyGen's restarts multiply, in closed form. -/
open ENNReal
namespace Sylvanite
open Quantum Suite Seeding

/-- The key proof's error: resampling against `T₀` classical calls, hiding against `T` queries. -/
noncomputable abbrev deltaPk (T₀ T : ℕ) : ℝ≥0∞ := (2 * T₀ + 2) / 2 ^ num(digestBits) + T / 2 ^ 1198

/-- The factor of `A² / 2 ^ level` in the bound for guessing symbols. -/
def Suite.guessFactor (S : Suite) : ℕ := if S.P.nChk = 0 then 3 else 11

theorem add_sq_le_17 (a b : ℝ≥0∞) : 16 * (a + b) ^ 2 ≤ 17 * a ^ 2 + 272 * b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha; · simp
  rcases eq_or_ne b ∞ with rfl | hb; · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  have : (16 * (a + b) ^ 2 : ℝ) ≤ 17 * a ^ 2 + 272 * b ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - 16 * b)]
  exact_mod_cast this

theorem wideMax_tiny {P : Params} (h : 2 ^ num(fpBits) ≤ P.p) : Consts.wideMax P ≤ (2 ^ num(fpBits - 1))⁻¹ := by
  have h1 : (P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast h)
  have h2 : ((2 : ℝ≥0∞) ^ num(64 * wideWords))⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  calc Consts.wideMax P ≤ (2 ^ num(fpBits))⁻¹ + (2 ^ num(fpBits))⁻¹ := by unfold Consts.wideMax; gcongr
    _ = 2 * (2 * 2 ^ num(fpBits - 1))⁻¹ := by rw [← pow_succ', two_mul]
    _ = _ := by
      rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_mul]

/-- Guessing a symbol, a check point or an output. -/
theorem guess_closed {S : Suite} {A qE qV T : ℕ} (hl : 2 ^ num(digestBits) ≤ S.P.l * (5 * 2 ^ num(digestBits - level - 3)))
    (hE : qE ≤ A) (hV : qV + 1 ≤ T) :
    (2 * A * rt (S.P.l : ℝ≥0∞)⁻¹ +
      2 * rt ((if S.P.nChk = 0 then 0 else qE : ℕ) * A * (S.P.l : ℝ≥0∞)⁻¹) +
      rt ((qV + 1 : ℕ) * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹)) ^ 2
      ≤ (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level) + 17 * T) * (2 ^ num(digestBits))⁻¹ := by
  have hl' : (S.P.l : ℝ≥0∞)⁻¹ ≤ 5 * 2 ^ num(digestBits - level - 3) * (2 ^ num(digestBits))⁻¹ := by
    have l0 : (S.P.l : ℝ≥0∞) ≠ 0 := by
      have : S.P.l ≠ 0 := by rintro e; rw [e] at hl; omega
      exact_mod_cast this
    calc (S.P.l : ℝ≥0∞)⁻¹ = (S.P.l : ℝ≥0∞)⁻¹ * (2 ^ num(digestBits) * (2 ^ num(digestBits))⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ ≤ (S.P.l : ℝ≥0∞)⁻¹ * (S.P.l * (5 * 2 ^ num(digestBits - level - 3)) * (2 ^ num(digestBits))⁻¹) := by gcongr; exact_mod_cast hl
      _ = _ := by
        rw [mul_assoc (S.P.l : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel l0 (by simp), one_mul]
  generalize (S.P.l : ℝ≥0∞)⁻¹ = u at *
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = κ at *
  obtain ⟨m, hm, hg⟩ : ∃ m : ℕ, 2 * A * rt u + 2 * rt ((if S.P.nChk = 0 then 0 else qE : ℕ) * A * u)
      ≤ m * A * rt u ∧ 17 * m ^ 2 * 5 ≤ 16 * 8 * S.guessFactor := by
    unfold guessFactor
    split
    · exact ⟨2, by simp [rt], by norm_num⟩
    · refine ⟨4, ?_, by norm_num⟩
      have : rt ((qE : ℝ≥0∞) * A * u) ≤ A * rt u := by
        rw [← rt_sq_mul, sq]; refine rt_mono ?_; gcongr
      grw [this]; exact le_of_eq (by push_cast; ring)
  rw [← ENNReal.mul_le_mul_iff_right (a := 16) (by simp) (by simp)]
  grw [hm, add_sq_le_17, mul_pow, rt_sq, rt_sq, hl', hV]
  have : (17 * (m * A) ^ 2 * (5 * 2 ^ num(digestBits - level - 3)) : ℝ≥0∞) ≤ 16 * (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level)) := by
    have : 17 * (m * A) ^ 2 * (5 * 2 ^ num(digestBits - level - 3)) ≤ 16 * (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level)) := by
      have := Nat.mul_le_mul_right (A ^ 2 * 2 ^ num(digestBits - level - 3)) hg
      nlinarith
    exact_mod_cast this
  calc _ = (17 * (m * A) ^ 2 * (5 * 2 ^ num(digestBits - level - 3)) + 16 * (17 * T)) * κ := by ring
    _ ≤ (16 * (S.guessFactor * A ^ 2 * 2 ^ num(digestBits - level)) + 16 * (17 * T)) * κ := by gcongr
    _ = _ := by ring

theorem two_pow_inv_le {a b : ℕ} (n : ℝ≥0∞) (c : ℕ) (h : n ≤ 2 ^ c) (e : b + c = a) :
    n * ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ (2 ^ b)⁻¹ := by
  subst e
  rw [add_comm, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  refine mul_le_of_le_one_left' ?_
  grw [h, ENNReal.mul_inv_cancel (by simp) (by simp)]

theorem two_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha; · simp
  rcases eq_or_ne b ∞ with rfl | hb; · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  have : ((a + b) ^ 2 : ℝ) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- The failure of extraction when the steps that can reach a stream weigh at most `4 h`. -/
theorem extract_at {cc cv H h qH qE T : ℕ} (hH : H ≤ 4 * h) (hcc : cc ≤ 32) (hcv : cv ≤ 512)
    (hT : qH + 2 ^ 9 * qE + 2 ≤ T) (hT' : h ≤ T) :
    T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + Nizk.dlAt Digest Digest (2 ^ num(level))⁻¹ cc cv H qH qE ^ 2
        ≤ 34 * h ^ 2 / 2 ^ num(level) + T ^ 3 / 2 ^ num(digestBits - 13) := by
  rw [Nizk.dlAt, Nizk.mC, Nizk.mH, Nizk.ClientCfg.card_digest]
  simp only [div_eq_mul_inv]
  have a4 : ((2 : ℝ≥0∞) ^ num(fpBits / 2 * 2 - 24))⁻¹ ≤ (2 ^ num(digestBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  have a5 : (6138 : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 13))⁻¹ := two_pow_inv_le _ 13 (by norm_num) rfl
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = κ at *
  generalize ((2 : ℝ≥0∞) ^ num(level))⁻¹ = ε at *
  have s1 : 3 * qH + (cc + cv) * qE ≤ 3 * T := by nlinarith
  have n1 : (H : ℝ≥0∞) ≤ 4 * h := by exact_mod_cast hH
  have n2 : (H : ℝ≥0∞) ≤ 4 * T := by exact_mod_cast (by omega : H ≤ 4 * T)
  have n3 : ((2 * qH + cv * qE : ℕ) : ℝ≥0∞) ≤ 2 * T := by
    exact_mod_cast (by nlinarith : 2 * qH + cv * qE ≤ 2 * T)
  have b1 : 4 * rt (2 * (((3 * qH + (cc + cv) * qE : ℕ) : ℝ≥0∞) * κ)) ≤ 10 * rt (T * κ) := by
    rw [← rt_sq_mul, ← rt_sq_mul]
    refine rt_mono ?_
    have : (4 ^ 2 * (2 * (3 * qH + (cc + cv) * qE : ℕ)) : ℝ≥0∞) ≤ 10 ^ 2 * T := by
      exact_mod_cast (by omega : 4 ^ 2 * (2 * (3 * qH + (cc + cv) * qE)) ≤ 10 ^ 2 * T)
    simpa only [mul_assoc] using mul_le_mul_left this κ
  have b2 : 2 * rt (2 * (((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) : ℝ≥0∞) * κ))
      ≤ 9 * rt (T * κ) := by
    rw [← rt_sq_mul, ← rt_sq_mul]
    refine rt_mono ?_
    have : (2 ^ 2 * (2 * (3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ)) : ℝ≥0∞) ≤ 9 ^ 2 * T := by
      exact_mod_cast (by omega : 2 ^ 2 * (2 * (3 * (3 * qH + (cc + cv) * qE) + 2)) ≤ 9 ^ 2 * T)
    simpa only [mul_assoc] using mul_le_mul_left this κ
  have d : (H : ℝ≥0∞) * rt (2 * (ε + (3 * qH + (cc + cv) * qE : ℕ) * κ)) +
      (2 * qH + cv * qE : ℕ) * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ))
      ≤ 4 * h * rt (2 * ε) + 19 * T * rt (T * κ) :=
    calc _ ≤ (4 * h * rt (2 * ε) +
          4 * T * rt (2 * ((3 * qH + (cc + cv) * qE : ℕ) * κ))) +
          2 * T * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ)) := by
          grw [mul_add 2, rt_add_le, mul_add]; gcongr
      _ = 4 * h * rt (2 * ε) +
          T * (4 * rt (2 * ((3 * qH + (cc + cv) * qE : ℕ) * κ)) +
            2 * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ))) := by ring
      _ ≤ 4 * h * rt (2 * ε) + T * (10 * rt (T * κ) + 9 * rt (T * κ)) := by gcongr
      _ = _ := by ring
  rw [← ENNReal.mul_le_mul_iff_right (a := 16) (by simp) (by simp), mul_add]
  grw [d, add_sq_le_17, a4, ← a5]
  simp only [mul_pow, rt_sq]
  exact le_of_eq (by ring)

/-- The terms of online extraction for the client proof. -/
theorem extract_closed {cc cv qH qE T : ℕ} (hcc : cc ≤ 32) (hcv : cv ≤ 512)
    (hT : qH + 2 ^ 9 * qE + 2 ≤ T) :
    T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + Nizk.dl192 cc cv qH qE ^ 2
        ≤ 64 * (qH + 8 * qE : ℕ) ^ 2 / 2 ^ num(level) + T ^ 3 / 2 ^ num(digestBits - 10) ∧
      Nizk.cm384 cv qH qE ≤ 12 * T * rt qE / 2 ^ num(digestBits / 2) := by
  have e192 : ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = ((2 ^ num(digestBits / 2))⁻¹) ^ 2 := by rw [← ENNReal.inv_pow, ← pow_mul]
  have r : ∀ (x : ℝ≥0∞) (a : ℕ) (y : ℝ≥0∞), x ≤ a ^ 2 * y → rt x ≤ a * rt y := fun x a y h =>
    (rt_mono h).trans_eq (rt_sq_mul _ _)
  constructor
  · rw [Nizk.dl192_eq]
    simp only [div_eq_mul_inv]
    have a4 : ((2 : ℝ≥0∞) ^ num(fpBits / 2 * 2 - 24))⁻¹ ≤ (2 ^ num(digestBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
    have a5 : (723 : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 10))⁻¹ := two_pow_inv_le _ 10 (by norm_num) rfl
    generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = κ at *
    generalize ((2 : ℝ≥0∞) ^ num(level))⁻¹ = ε at *
    have s1 : 3 * qH + (cc + cv) * qE ≤ 3 * T := by nlinarith
    have n1 : ((4 * qH + cc * qE : ℕ) : ℝ≥0∞) ≤ 4 * (qH + 8 * qE : ℕ) := by
      exact_mod_cast (by nlinarith : 4 * qH + cc * qE ≤ 4 * (qH + 8 * qE))
    have n2 : ((4 * qH + cc * qE : ℕ) : ℝ≥0∞) ≤ 4 * T := by
      exact_mod_cast (by nlinarith : 4 * qH + cc * qE ≤ 4 * T)
    have n3 : ((2 * qH + cv * qE : ℕ) : ℝ≥0∞) ≤ 2 * T := by
      exact_mod_cast (by nlinarith : 2 * qH + cv * qE ≤ 2 * T)
    have b1 : 4 * rt (2 * (((3 * qH + (cc + cv) * qE : ℕ) : ℝ≥0∞) * κ)) ≤ 10 * rt (T * κ) := by
      rw [← rt_sq_mul, ← rt_sq_mul]
      refine rt_mono ?_
      have : (4 ^ 2 * (2 * (3 * qH + (cc + cv) * qE : ℕ)) : ℝ≥0∞) ≤ 10 ^ 2 * T := by
        exact_mod_cast (by omega : 4 ^ 2 * (2 * (3 * qH + (cc + cv) * qE)) ≤ 10 ^ 2 * T)
      simpa only [mul_assoc] using mul_le_mul_left this κ
    have b2 : 2 * rt (2 * (((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) : ℝ≥0∞) * κ))
        ≤ 9 * rt (T * κ) := by
      rw [← rt_sq_mul, ← rt_sq_mul]
      refine rt_mono ?_
      have : (2 ^ 2 * (2 * (3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ)) : ℝ≥0∞) ≤ 9 ^ 2 * T := by
        exact_mod_cast (by omega : 2 ^ 2 * (2 * (3 * (3 * qH + (cc + cv) * qE) + 2)) ≤ 9 ^ 2 * T)
      simpa only [mul_assoc] using mul_le_mul_left this κ
    have d : ((4 * qH + cc * qE : ℕ) : ℝ≥0∞) * rt (2 * (ε + (3 * qH + (cc + cv) * qE : ℕ) * κ)) +
        (2 * qH + cv * qE : ℕ) * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ))
        ≤ 4 * (qH + 8 * qE : ℕ) * rt (2 * ε) + 19 * T * rt (T * κ) :=
      calc _ ≤ (4 * (qH + 8 * qE : ℕ) * rt (2 * ε) +
            4 * T * rt (2 * ((3 * qH + (cc + cv) * qE : ℕ) * κ))) +
            2 * T * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ)) := by
            grw [mul_add 2, rt_add_le, mul_add]; gcongr
        _ = 4 * (qH + 8 * qE : ℕ) * rt (2 * ε) +
            T * (4 * rt (2 * ((3 * qH + (cc + cv) * qE : ℕ) * κ)) +
              2 * rt (2 * ((3 * (3 * qH + (cc + cv) * qE) + 2 : ℕ) * κ))) := by ring
        _ ≤ 4 * (qH + 8 * qE : ℕ) * rt (2 * ε) + T * (10 * rt (T * κ) + 9 * rt (T * κ)) := by gcongr
        _ = _ := by ring
    grw [d, two_sq_le, a4, ← a5]
    simp only [mul_pow, rt_sq]
    exact le_of_eq (by ring)
  · rw [Nizk.cm384_eq, div_eq_mul_inv, div_eq_mul_inv, e192]
    have n1 : ((qH + cv * qE : ℕ) : ℝ≥0∞) ≤ T := by exact_mod_cast (by nlinarith : qH + cv * qE ≤ T)
    have b : 8 * rt (2 * (qE : ℝ≥0∞)) ≤ 12 * rt qE := by
      rw [← rt_sq_mul, ← rt_sq_mul, ← mul_assoc]
      exact rt_mono (by gcongr; norm_num)
    rw [mul_comm (2 * (qE : ℝ≥0∞)), rt_sq_mul, mul_left_comm 8]
    grw [n1, b]
    exact le_of_eq (by ring)

end Sylvanite

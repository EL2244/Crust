import Sylvanite.Proof.Math.Uc.QMixMiddle
import Sylvanite.Proof.Math.Uc.QMixFitted
/-! The errors for mixed keys in closed form. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Nizk Mix QF

theorem rt_inv (a : ℕ) : rt ((2 : ℝ≥0∞) ^ (2 * a))⁻¹ = (2 ^ a)⁻¹ := by
  rw [mul_comm, pow_mul, ENNReal.inv_pow (n := 2), rt_of_sq]

theorem rt_kap {m c T : ℕ} (h : m ≤ c ^ 2 * T) :
    rt (m * (2 ^ num(digestBits) : ℝ≥0∞)⁻¹) ≤ c * (rt T * (2 ^ num(digestBits / 2))⁻¹) := by
  rw [← rt_inv num(digestBits / 2), ← rt_mul, ← rt_sq_mul, ← mul_assoc]
  exact rt_mono (by gcongr; exact_mod_cast h)

theorem hop_le {P : Params} (k : KeyCfg P) {q n nO T : ℕ} (h : q + loadCalls k * n + 3 * nO + 1 ≤ 16 * T) :
    hopErr k q n nO ≤ qextract T := by
  have hn : 9 * n ≤ loadCalls k * n := Nat.mul_le_mul_right _ (by unfold loadCalls; omega)
  simp only [hopErr, Foreign.dRen, dlKey, cmKey, capM, mH, mC, Foreign.calls, KeyCfg.card_digest]
  generalize loadCalls k * n = x at *
  generalize hs : 3 * (q + x + (2 + 1) * nO) = s
  have a : rt (2 * (((q + nO : ℕ) : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹)) ≤ (6 : ℕ) * (rt T * (2 ^ num(digestBits / 2))⁻¹) :=
    le_trans (le_of_eq (by congr 1; push_cast; ring)) (rt_kap (m := 2 * (q + nO)) (by omega))
  have b : rt (2 * (n : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹) ≤ (2 : ℕ) * (rt T * (2 ^ num(digestBits / 2))⁻¹) :=
    le_trans (le_of_eq (by congr 1; push_cast; ring)) (rt_kap (m := 2 * n) (by omega))
  have c : rt (8 * (((3 * s + 2 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) + ((2 ^ num(level))⁻¹ + s / 2 ^ num(digestBits)) + s * (2 ^ num(digestBits))⁻¹)) ≤
      3 * (2 ^ num(level / 2))⁻¹ + (46 : ℕ) * (rt T * (2 ^ num(digestBits / 2))⁻¹) := by
    refine le_trans (le_of_eq (congrArg rt (?_ : _ = (8 : ℕ) * (2 ^ num(level))⁻¹ +
      ((8 * (5 * s + 2) : ℕ) : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹))) ((rt_add_le ..).trans (add_le_add ?_ (rt_kap (by omega))))
    · simp only [div_eq_mul_inv]; push_cast; ring
    · rw [← rt_inv num(level / 2)]; exact rt_mul_le (by norm_num)
  have d : rt (8 * ((q + x + (2 + 1) * nO + 1 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 2048)⁻¹) ≤ 48 * T * (2 ^ num(level / 2))⁻¹ := by
    have e : ((q + x + (2 + 1) * nO + 1 : ℕ) : ℝ≥0∞) ≤ 16 * T := by exact_mod_cast (by omega)
    refine rt_le_of_le_sq ?_
    calc _ ≤ 9 * (16 * T : ℝ≥0∞) ^ 2 * (2 ^ num(level))⁻¹ := by gcongr <;> norm_num
      _ = _ := by rw [show num(level) = num(level / 2) * 2 from rfl, pow_mul, ENNReal.inv_pow (n := 2)]; ring
  have e₁ : ((q + x : ℕ) : ℝ≥0∞) ≤ 16 * T := by exact_mod_cast (by omega)
  have e₂ : (s : ℝ≥0∞) ≤ 48 * T := by exact_mod_cast (by omega)
  grw [a, b, c, d, e₁, e₂]
  simp only [qextract, div_eq_mul_inv]
  grw [← two_pow_inv_le (a := num(level / 2)) (b := num(level / 2 - 8)) (2 ^ 8) 8 le_rfl rfl,
    ← two_pow_inv_le (a := num(digestBits / 2)) (b := num(digestBits / 2 - 12)) (2 ^ 12) 12 le_rfl rfl]
  push_cast
  calc _ = (T : ℝ≥0∞) * (192 * (2 ^ num(level / 2))⁻¹) + T * rt T * (3744 * (2 ^ num(digestBits / 2))⁻¹) := by ring
    _ ≤ _ := by gcongr <;> norm_num

variable {n : Count} {g m u T : ℕ}

example : 4 * num(encUnits_P192T) * 2 ^ num(simBits_P192T) ≤ 2 ^ 116 ∧ 4 * num(encUnits_V192) * 2 ^ num(simBits_V192) ≤ 2 ^ 116 ∧
    4 * num(encUnits_V192T) * 2 ^ num(simBits_V192T) ≤ 2 ^ 116 ∧ 4 * num(encUnits_B192) * 2 ^ num(simBits_B192) ≤ 2 ^ 116 := by decide

/-- The typed queries of the game, with all that the bounds add to them. -/
theorem price_le {p : Prices} {s b l o cT x : ℕ} (w : qmixWork n g m ≤ T) (hu : n.key = u + 1) (hs : 16 ≤ s)
    (hl : l ≤ 31) (ho : o ≤ 3) (hT : cT ≤ 2 ^ 20) (hb : b ≤ (u + 1) * 2 ^ 41) (hx : x ≤ s) (h₀ : p.hash ≤ x)
    (h₁ : p.key ≤ 2 ^ 11 * s) (h₂ : p.corrupt ≤ 2 ^ 11 * s) (h₃ : p.upkeep ≤ 2 ^ 11 * s)
    (h₄ : p.accept + p.respond ≤ 2 ^ 32 * s) (h₅ : p.permit + p.verdict ≤ 2 ^ 12 * s)
    (h₆ : p.note + p.load ≤ 2 ^ 31 * s) (h₇ : p.start ≤ 2 ^ 38 * s) (h₈ : p.finish ≤ 2 ^ 32 * s) :
    gamePrice p (2 * b) l 0 o (2 ^ 30) (2 ^ 38) 32 (u + 1) (n.hash + g) m n.upkeep n.eval (n.value + n.check)
      n.load n.start n.finish + n.start * cT * x + (2 ^ 11 * n.load + 2 ^ 7 * n.finish + 32 * n.start + 2 ^ 10)
      ≤ s * T := by
  have := Nat.mul_le_mul hl ho
  have y := Nat.mul_le_mul hT hx
  refine le_trans ?_ (Nat.mul_le_mul_left s w)
  have a₀ := Nat.mul_le_mul_right (n.hash + g) (h₀.trans hx)
  have a₁ := Nat.mul_le_mul_left (u + 1) (show 2 ^ 42 + p.key ≤ s * 2 ^ 43 by omega)
  have a₂ := Nat.mul_le_mul_right m h₂
  have a₃ := Nat.mul_le_mul_right n.upkeep (show p.upkeep ≤ s * 2 ^ 43 by omega)
  have a₄ := Nat.mul_le_mul_right n.eval h₄
  have a₅ := Nat.mul_le_mul_right (n.value + n.check) h₅
  have a₆ := Nat.mul_le_mul_right n.load (show 2 ^ 30 * p.hash + (p.note + p.load) + 2 ^ 11 ≤ s * 2 ^ 32 by omega)
  have a₇ := Nat.mul_le_mul_right n.start (show 2 ^ 38 * p.hash + p.start + cT * x + 32 ≤ s * 2 ^ 41 by omega)
  have a₈ := Nat.mul_le_mul_right n.finish
    (show 32 * p.hash + (p.finish + l * o) + 2 ^ 7 ≤ s * 2 ^ 33 by omega)
  simp only [gamePrice, qmixWork, qucWork, hu, zero_add]
  linarith [Nat.zero_le (s * n.value), Nat.zero_le (s * n.check), Nat.zero_le (s * n.finish),
    Nat.zero_le (s * n.load), Nat.zero_le (s * n.start)]

end Sylvanite.Final.Uc

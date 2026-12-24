import Sylvanite.Spec.Passwords.Numbers
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Passwords.LawsInst
import Sylvanite.Proof.Math.Quantum.Rt
/-! Two units that bound every statistical term of a proof: `A` for collisions and `B` for guessed keys. -/
open ENNReal
namespace Sylvanite.Pw
open Quantum

structure Terms (L : Loss) (lossP A : ℕ → ℝ≥0∞) (B : ℕ → ℕ → ℝ≥0∞) : Prop where
  coll : ∀ {t T}, t + 2 ≤ T → L.coll t ≤ A T
  collP : ∀ {t T}, t + 2 ≤ T → lossP t ≤ A T
  search : ∀ {t T}, t + 2 ≤ T → L.search t (1 / 2 ^ num(digestBits)) ≤ A T
  keys : ∀ {t T N q : ℕ} {lam}, t ≤ T → q + 1 ≤ T → (N + 1 : ℝ≥0∞) * lam ≤ (q + 1) * (1 / 2 ^ 256) →
    (N + 1 : ℝ≥0∞) ^ 2 * lam ≤ (q + 1) ^ 2 * (1 / 2 ^ 256) → L.keys t N lam ≤ B q T
  sq : ∀ {q T : ℕ}, q + 1 ≤ T → (q + 1 : ℝ≥0∞) ^ 2 / 2 ^ 256 ≤ B q T

theorem halves (a : ℝ≥0∞) (k m : ℕ) : a / 2 ^ m = 2 ^ k * (a / 2 ^ (k + m)) := by
  rw [pow_add, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

variable {L lossP A B} (u : Terms L lossP A B) {t T N q : ℕ}
include u in
theorem Terms.keys256 (h : t ≤ T) (hq : q + 1 ≤ T) (hN : N ≤ q) : L.keys t N (1 / 2 ^ 256) ≤ B q T :=
  u.keys h hq (by gcongr) (by gcongr)
include u in
theorem Terms.keys384 (h : t ≤ T) (hq : q + 1 ≤ T) (hN : N + 1 ≤ 2 ^ 64 * (q + 1)) :
    L.keys t N (1 / 2 ^ num(digestBits)) ≤ B q T := by
  have a : (N + 1 : ℝ≥0∞) ≤ 2 ^ 64 * (q + 1) := by exact_mod_cast hN
  have e : (2 ^ 64) ^ 2 * (1 / 2 ^ num(digestBits)) ≤ (1 / 2 ^ 256 : ℝ≥0∞) := by
    rw [← pow_mul, halves 1 128 256]; first | done | (gcongr <;> norm_num)
  have o : (1 : ℝ≥0∞) ≤ 2 ^ 64 := one_le_pow₀ one_le_two
  refine u.keys h hq (le_trans ?_ (mul_le_mul_right e _)) (le_trans ?_ (mul_le_mul_right e _)) <;> generalize (2 : ℝ≥0∞) ^ 64 = y at * <;>
    generalize (1 / 2 ^ num(digestBits) : ℝ≥0∞) = z
  · calc _ ≤ y ^ 2 * (q + 1) * z := by
          gcongr; exact a.trans (mul_le_mul_left (le_self_pow o two_ne_zero) _)
      _ = _ := by ring
  · calc _ ≤ (y * (q + 1)) ^ 2 * z := by gcongr
      _ = _ := by ring

theorem terms_rom : Terms Loss.rom (fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits))) (fun T => T ^ 2 / 2 ^ num(digestBits))
    fun q T => (q + 1) * T / 2 ^ 255 := by
  have e (x : ℝ≥0∞) : x / 2 ^ 255 = x * (1 / 2 ^ 256) + x * (1 / 2 ^ 256) := by
    rw [halves x 1 255, mul_one_div, pow_one, two_mul]
  refine ⟨fun {t T} h => ?_, fun {t T} h => ?_, fun {t T} h => ?_, fun {t T N q lam} h hq a b => ?_,
    fun {q T} h => ?_⟩ <;> (try simp only [Loss.rom]) <;> try rw [e]
  · gcongr; exact_mod_cast h
  · rw [mul_one_div]; gcongr; exact_mod_cast h
  · rw [mul_one_div]; gcongr; exact_mod_cast (by nlinarith : t + 1 ≤ T ^ 2)
  · refine add_le_add ?_ (b.trans ?_)
    · rw [mul_comm (q + 1 : ℝ≥0∞), mul_assoc]; gcongr
    · rw [sq]; gcongr; exact_mod_cast hq
  · refine le_add_right ?_
    rw [sq, mul_one_div]; gcongr; exact_mod_cast h

theorem terms_qrom : Terms Loss.qrom (fun T => 8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 3 * (1 / 2 ^ num(digestBits)))
    (fun T => T ^ 3 / 2 ^ num(digestBits - 3)) fun q T => rt (q + 1) * T / 2 ^ 126 + (q + 1) ^ 2 / 2 ^ 256 := by
  have e (T : ℝ≥0∞) : T / 2 ^ num(digestBits - 3) = 8 * T * (1 / 2 ^ num(digestBits)) := by
    rw [halves T 3 num(digestBits - 3), mul_assoc, mul_one_div]; norm_num
  refine ⟨fun {t T} h => ?_, fun {t T} h => ?_, fun {t T} h => ?_, fun {t T N q lam} h hq a b => ?_,
    fun _ => le_add_self⟩ <;> try simp only [Loss.qrom]
  · gcongr; exact_mod_cast h
  · rw [e]; gcongr
  · rw [e]; gcongr ?_ * _
    gcongr 8 * ?_
    exact_mod_cast (Nat.pow_le_pow_left (by omega : t + 1 ≤ T) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine add_le_add ?_ (b.trans_eq (mul_one_div ..))
    rw [halves _ 2 126, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    gcongr
    refine rt_le_of_le_sq ?_
    calc _ ≤ T * (T * ((q + 1) * (1 / 2 ^ 256) : ℝ≥0∞)) := by gcongr
      _ = _ := by
        rw [div_eq_mul_inv (_ * _), mul_pow, mul_pow, rt_sq, ← ENNReal.inv_pow, ← pow_mul, one_div]; ring

theorem romErr_eq : romErr = fun q T : ℕ => 8 * (T ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞) + 8 * ((q + 1) * T / 2 ^ 255) := by
  funext q T; rw [romErr, halves _ 3 num(digestBits - 3), halves _ 3 252]; norm_num
theorem qromErr_eq : qromErr = fun q T : ℕ => 8 * (T ^ 3 / 2 ^ num(digestBits - 3) : ℝ≥0∞) +
    8 * (rt (q + 1) * T / 2 ^ 126 + (q + 1) ^ 2 / 2 ^ 256) := by
  funext q T; rw [qromErr, halves _ 3 num(digestBits - 6), halves _ 3 123, halves _ 3 253, mul_add]; norm_num

theorem le_eight {a b x : ℝ≥0∞} (i j : ℕ) (h : x ≤ i * a + j * b) (hi : i ≤ 8 := by omega) (hj : j ≤ 8 := by omega) :
    x ≤ 8 * a + 8 * b := h.trans (by gcongr <;> exact_mod_cast ‹_›)

end Sylvanite.Pw

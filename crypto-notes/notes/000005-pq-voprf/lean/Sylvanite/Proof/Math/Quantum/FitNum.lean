import Sylvanite.Proof.Math.Quantum.ZkSuites
import Sylvanite.Proof.Math.Quantum.OmuNum
/-! The terms of client simulation that do not concern the key proof. -/
open ENNReal
namespace Sylvanite.Final
open Quantum

/-- Sessions, zero knowledge and coins, seeds, collisions; `U` bounds all calls. -/
noncomputable def qsimFit (b qH qS U : ℕ) : ℝ≥0∞ :=
  qS / 2 ^ b + qS / 2 ^ 111 + qS * (qH + 65 * qS + 64 : ℕ) / 2 ^ num(digestBits / 2 - 9) + U ^ 3 / 2 ^ num(digestBits - 13)

theorem nat_div_le {a b m n : ℕ} (h : a * 2 ^ n ≤ b * 2 ^ m) :
    (a : ℝ≥0∞) / 2 ^ m ≤ b / 2 ^ n := by
  rw [ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem rt_le_div {x y k : ℕ} (h : x * 2 ^ (k * 2) ≤ y ^ 2) : rt x ≤ y / 2 ^ k := by
  refine (rt_mono ?_).trans (rt_of_sq _).le
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

/-- The zero-knowledge term is at most `3 / 2^113` per session plus a collision term. -/
theorem zk_split {a q T U : ℕ} (ha : a = 1 ∨ a = 2) (hT : q ≠ 0 → T + 1 ≤ a ^ 2 * U)
    (hq : 2 ^ 39 * a * q ≤ U) :
    q * (65 * Nizk.epsQzk T) ≤ (3 * q : ℕ) / 2 ^ 113 + (3 * U ^ 3 : ℕ) / 2 ^ num(digestBits - 11) := by
  rcases eq_or_ne q 0 with rfl | h0
  · simp
  have hT := hT h0
  have a4 : a ^ 2 ≤ 4 := by rcases ha with rfl | rfl <;> norm_num
  have T4 : T + 1 ≤ 4 * U := hT.trans (by gcongr)
  have e : ∀ y k : ℕ, rt (T + 1 : ℕ) ≤ y / 2 ^ k → q * (65 * Nizk.epsQzk T) ≤
      (65 * q * T : ℕ) / 2 ^ 1198 + (325 * q * y : ℕ) / 2 ^ (k + num(digestBits / 2 - 16)) := fun y k h => by
    rw [Nizk.epsQzk]
    grw [h]
    simp only [div_eq_mul_inv, pow_add, ENNReal.mul_inv (a := 2 ^ k) (b := 2 ^ num(digestBits / 2 - 16)) (by simp) (by simp)]
    push_cast
    exact le_of_eq (by ring)
  have two : ∀ n k : ℕ, ((n : ℕ) : ℝ≥0∞) / 2 ^ (k + 2) + (11 * n : ℕ) / 2 ^ (k + 2) = (3 * n : ℕ) / 2 ^ k :=
    fun n k => by
      rw [← ENNReal.add_div, ← Nat.cast_add]
      exact le_antisymm (nat_div_le (by ring_nf; rfl)) (nat_div_le (by ring_nf; rfl))
  rcases le_total U (2 ^ num(digestBits - 274)) with h | h
  · refine (e (2 ^ num(digestBits / 2 - 136)) 0 (rt_le_div (by omega))).trans (le_add_right ?_)
    rw [← two q 113]
    refine add_le_add (nat_div_le ?_) (nat_div_le (by omega))
    calc _ ≤ 65 * q * 2 ^ num(digestBits - 272) * 2 ^ (113 + 2) := by gcongr; omega
      _ = q * (65 * 2 ^ num(digestBits - 157)) := by
          set_option exponentiation.threshold 800 in ring
      _ ≤ _ := by gcongr; decide +kernel
  · have r : (T + 1) * 2 ^ (num(3 * digestBits / 2 - 411) * 2) ≤ (a * U ^ 2) ^ 2 :=
      calc _ ≤ a ^ 2 * U * (2 ^ num(digestBits - 274)) ^ 3 := by rw [← pow_mul]; gcongr
        _ ≤ a ^ 2 * U * U ^ 3 := by gcongr
        _ = _ := by ring
    refine (e _ num(3 * digestBits / 2 - 411) (rt_le_div r)).trans (le_add_left ?_)
    rw [← two (U ^ 3) num(digestBits - 11)]
    have qU : q ≤ U := le_trans (by rcases ha with rfl | rfl <;> omega) hq
    refine add_le_add (nat_div_le ?_) (nat_div_le ?_)
    · calc _ ≤ 65 * U * (4 * U) * 2 ^ (num(digestBits - 11) + 2) := by gcongr; omega
        _ = U ^ 2 * 1 * (260 * 2 ^ num(digestBits - 9)) := by ring
        _ ≤ U ^ 2 * U * 2 ^ 1198 := by gcongr; exacts [by omega, by decide +kernel]
        _ = _ := by ring
    · calc _ = 325 * (2 ^ 39 * a * q) * U ^ 2 * 2 ^ num(digestBits - 48) := by
            rw [show num(digestBits - 11) + 2 = 39 + num(digestBits - 48) from rfl, pow_add]; generalize 2 ^ num(digestBits - 48) = x; ring
        _ ≤ 325 * U * U ^ 2 * 2 ^ num(digestBits - 48) := by gcongr
        _ = U ^ 3 * (325 * 2 ^ num(digestBits - 48)) := by ring
        _ ≤ U ^ 3 * (11 * 2 ^ (num(3 * digestBits / 2 - 411) + num(digestBits / 2 - 16))) := by gcongr U ^ 3 * ?_; decide +kernel
        _ = _ := by ring

/-- The sum of the terms: `z` is zero knowledge, `c` coins and `n` the count for zero values. -/
theorem qsimFit_ge {b qH qS U n : ℕ} {z c : ℝ≥0∞}
    (hz : z ≤ (3 * qS : ℕ) / 2 ^ 113 + (3 * U ^ 3 : ℕ) / 2 ^ num(digestBits - 11)) (hc : c ≤ qS / 2 ^ 113) (hn : n ≤ U) :
    qS * (qH + 65 * qS + 64 : ℕ) / 2 ^ num(digestBits / 2 - 9) + c + (qS * (2 ^ b)⁻¹ + z) + 9 * (n : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits) ≤
      qsimFit b qH qS U := by
  have a : (qS : ℝ≥0∞) / 2 ^ 113 + (3 * qS : ℕ) / 2 ^ 113 ≤ qS / 2 ^ 111 := by
    rw [← ENNReal.add_div, ← Nat.cast_add]; exact nat_div_le (by omega)
  have d : 9 * (n : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits) ≤ (U ^ 3 : ℕ) / 2 ^ num(digestBits - 11) := by
    have : n ^ 3 ≤ U ^ 3 := by gcongr
    exact_mod_cast nat_div_le (a := 9 * n ^ 3) (b := U ^ 3) (m := num(digestBits)) (n := num(digestBits - 11)) (by omega)
  have e : ((3 * U ^ 3 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits - 11) + (U ^ 3 : ℕ) / 2 ^ num(digestBits - 11) ≤ U ^ 3 / 2 ^ num(digestBits - 13) := by
    rw [← ENNReal.add_div, ← Nat.cast_add, ← Nat.cast_pow]; exact nat_div_le (by omega)
  grw [hz, hc, d, qsimFit, ← a, ← e, ← div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem split_175 (q : ℕ) : (q : ℝ≥0∞) * (q + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) =
    q / 2 ^ 111 + ((q ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16) + (q ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16)) := by
  have a : ((q * 2 ^ num(digestBits / 2 - 128) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 17) = q / 2 ^ 111 :=
    le_antisymm (nat_div_le (by omega)) (nat_div_le (by omega))
  have b : ((q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 16) + (q ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16) = (q ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 17) := by
    rw [← ENNReal.add_div, ← Nat.cast_add]
    generalize q ^ 2 = x
    exact le_antisymm (nat_div_le (by omega)) (nat_div_le (by omega))
  rw [b, ← a, ← ENNReal.add_div]
  congr 1; push_cast; ring

/-- Without the key proof; `g` bounds the queries that can hit a seed. -/
theorem fit_le {b qH qS U V g : ℕ} (hg : qH + 64 ≤ g) (hV : V ≤ U) : qsimFit b qH qS V ≤
    qS * (2 ^ b)⁻¹ + qS * (qS + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + qS * g / 2 ^ num(digestBits / 2 - 9) + U ^ 3 / 2 ^ num(digestBits - 13) := by
  have s : (qS : ℝ≥0∞) * (qH + 65 * qS + 64 : ℕ) / 2 ^ num(digestBits / 2 - 9) ≤ qS * g / 2 ^ num(digestBits / 2 - 9) + (qS ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16) := by
    have : ((65 * qS ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 9) ≤ (qS ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16) := by
      generalize qS ^ 2 = x; exact nat_div_le (by omega)
    grw [← this, ← hg, ← ENNReal.add_div]
    exact le_of_eq (by congr 1; push_cast; ring)
  grw [qsimFit, split_175, s, hV, div_eq_mul_inv (qS : ℝ≥0∞) (2 ^ b)]
  generalize ((qS ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 16) = x
  calc _ = _ := by ring
    _ ≤ (qS * (2 ^ b)⁻¹ + qS / 2 ^ 111 + qS * g / 2 ^ num(digestBits / 2 - 9) + x + U ^ 3 / 2 ^ num(digestBits - 13)) + x := le_self_add
    _ = _ := by ring

/-- With the key proof, whose term covers the seeds. -/
theorem tight_le {b qH qS U V h g : ℕ} (hh : h ≤ g) (hg : qH + 64 ≤ g) (hV : V ≤ U) (hU : h ≤ U) :
    qsimFit b qH qS V + (34 * (h : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (h : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13)) ≤
      qS * (2 ^ b)⁻¹ + (35 * g ^ 2 / 2 ^ num(level) + qS * (qS + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + (U : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)) := by
  have s : (qS : ℝ≥0∞) * (qH + 65 * qS + 64 : ℕ) / 2 ^ num(digestBits / 2 - 9) ≤
      g ^ 2 / 2 ^ num(level) + ((qS ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16) + (qS ^ 2 : ℕ) / 2 ^ num(digestBits / 2 - 16)) := by
    have e : ((qS ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 16) = (qS ^ 2 * 2 ^ 16 : ℕ) / 2 ^ num(digestBits / 2) := by
      generalize qS ^ 2 = x; exact le_antisymm (nat_div_le (by omega)) (nat_div_le (by omega))
    refine le_trans ?_ (add_le_add (show (g : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits / 2) ≤ _ from
      ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _) le_rfl)
    refine le_trans ?_ (add_le_add (show (g : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits / 2) ≤ _ from
      ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _) le_rfl)
    rw [e, ← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_pow, ← Nat.cast_add, ← Nat.cast_add,
      ← Nat.cast_mul]
    have : qS * (qH + 65 * qS + 64) * 512 ≤ g ^ 2 + (qS ^ 2 * 2 ^ 16 + qS ^ 2 * 2 ^ 16) := by
      have : qS * (qH + 64) ≤ qS * g := by gcongr
      nlinarith [sq_nonneg ((g : ℤ) - 256 * qS)]
    have k : ∀ x y : ℕ, x * 512 ≤ y → x * 2 ^ num(digestBits / 2) ≤ y * 2 ^ num(digestBits / 2 - 9) := fun x y h =>
      calc x * 2 ^ num(digestBits / 2) = x * 512 * 2 ^ num(digestBits / 2 - 9) := by rw [mul_assoc]; congr 1
        _ ≤ _ := Nat.mul_le_mul_right _ h
    exact nat_div_le (k _ _ this)
  have c : (U : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13) + U ^ 3 / 2 ^ num(digestBits - 13) ≤ U ^ 3 / 2 ^ num(digestBits - 14) := by
    rw [← ENNReal.add_div, ← Nat.cast_pow, ← Nat.cast_add]
    generalize U ^ 3 = x; exact nat_div_le (by omega)
  have a : (h : ℝ≥0∞) ^ 3 ≤ U ^ 3 := by gcongr
  grw [qsimFit, split_175, s, ← c, hV, a, hh]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

end Sylvanite.Final

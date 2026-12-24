import Refine.MoulinUnaided.Statement.Core
/-! # The root psi, and the inverse of the map to slots -/
noncomputable section
namespace Refine.MoulinUnaided
open Common _root_.Moulin Finset

theorem psi_half : psi ^ 256 = -1 := by
  have h : (Moulin.P - 1) / 512 * 256 = 8238285127680 := by norm_num
  rw [psi, ← pow_mul, h]
  show (7 : ZMod 16476570255361) ^ 8238285127680 = -1
  reduce_mod_char
theorem psi_full : psi ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, psi_half, neg_one_sq]
theorem psi_root : IsPrimitiveRoot psi 512 := by
  have ne : (-1 : Fp) ≠ 1 := by
    show (-1 : ZMod 16476570255361) ≠ 1
    reduce_mod_char; decide
  have h := orderOf_eq_prime_pow (p := 2) (n := 8) (x := psi) (by rw [show 2 ^ 8 = 256 from rfl, psi_half]; exact ne) psi_full
  exact (show 2 ^ (8 + 1) = 512 from rfl) ▸ h ▸ IsPrimitiveRoot.orderOf psi
theorem psi_ne : psi ≠ 0 := psi_root.ne_zero (by norm_num)
theorem ne256 : (256 : Fp) ≠ 0 := (by decide : (256 : ZMod 16476570255361) ≠ 0)

theorem sum_pow (d : ℤ) (h1 : -256 < d) (h2 : d < 256) :
    ∑ k : Fin 256, (psi ^ (2 * d)) ^ k.val = if d = 0 then 256 else 0 := by
  split_ifs with h
  · simp [h]
  · have hw : psi ^ (2 * d) ≠ 1 := fun e => by
      have := (psi_root.zpow_eq_one_iff_dvd _).1 e
      omega
    have h0 : (psi ^ (2 * d)) ^ 256 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, (psi_root.zpow_eq_one_iff_dvd _)]
      exact ⟨d, by push_cast; ring⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => (psi ^ (2 * d)) ^ k) 256]
    have := geom_sum_mul (psi ^ (2 * d)) 256
    rw [h0, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw)
theorem pow_mul_inv_pow (a b : ℕ) : psi ^ a * psi⁻¹ ^ b = psi ^ ((a : ℤ) - b) := by
  rw [zpow_sub₀ psi_ne, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
theorem inverse_columns (i j : Fin 256) :
    ∑ k : Fin 256, psi⁻¹ ^ ((2 * k.val + 1) * i.val) * psi ^ ((2 * k.val + 1) * j.val) = if i = j then 256 else 0 := by
  have e (k : Fin 256) : psi⁻¹ ^ ((2 * k.val + 1) * i.val) * psi ^ ((2 * k.val + 1) * j.val) =
      psi ^ ((j.val : ℤ) - i.val) * (psi ^ (2 * ((j.val : ℤ) - i.val))) ^ k.val := by
    rw [mul_comm, pow_mul_inv_pow, ← zpow_natCast (psi ^ _), ← zpow_mul, ← zpow_add₀ psi_ne]
    congr 1; push_cast; ring
  have hi := i.2; have hj := j.2
  simp only [e, ← mul_sum]
  rw [sum_pow _ (by omega) (by omega)]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg (fun e => h (Fin.ext (by omega))), if_neg h, mul_zero]
theorem inverse_rows (k l : Fin 256) :
    ∑ i : Fin 256, psi ^ ((2 * k.val + 1) * i.val) * psi⁻¹ ^ ((2 * l.val + 1) * i.val) = if k = l then 256 else 0 := by
  have e (i : Fin 256) : psi ^ ((2 * k.val + 1) * i.val) * psi⁻¹ ^ ((2 * l.val + 1) * i.val) =
      (psi ^ (2 * ((k.val : ℤ) - l.val))) ^ i.val := by
    rw [pow_mul_inv_pow, ← zpow_natCast (psi ^ _), ← zpow_mul]
    congr 1; push_cast; ring
  have hk := k.2; have hl := l.2
  simp only [e]
  rw [sum_pow _ (by omega) (by omega)]
  exact if_congr ⟨fun e => Fin.ext (by omega), fun e => by rw [e, sub_self]⟩ rfl rfl
/-- The coefficients of the polynomial with the slots b. -/
def coefficients (b : Fin 256 → Fp) (i : Fin 256) : Fp := (256 : Fp)⁻¹ • ∑ k, psi⁻¹ ^ ((2 * k.val + 1) * i.val) • b k
theorem coefficients_slot (a : Fin 256 → Fp) : coefficients (slot a) = a := by
  funext i
  simp only [coefficients, slot, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← mul_sum, inverse_columns, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true,
    inv_mul_cancel₀ ne256, one_smul]
theorem slot_coefficients (b : Fin 256 → Fp) : slot (coefficients b) = b := by
  funext k
  simp only [coefficients, slot, smul_sum, smul_smul, mul_left_comm _ (256 : Fp)⁻¹]
  rw [sum_comm]
  simp only [← sum_smul, ← mul_sum, inverse_rows, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true,
    inv_mul_cancel₀ ne256, one_smul]
end Refine.MoulinUnaided

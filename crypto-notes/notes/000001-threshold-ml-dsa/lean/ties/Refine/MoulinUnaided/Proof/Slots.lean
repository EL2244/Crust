import Refine.MoulinUnaided.Proof.CoreFips
import Refine.MoulinUnaided.Proof.Roots
/-! # The factors of v on slots give the same sum as the model's factors on coefficients -/
noncomputable section
namespace Refine.MoulinUnaided
open Common _root_.Moulin _root_.MoulinUnaided Finset

/-- The slot at the other end is the value at the inverse root, so the columns of the transform are orthogonal. -/
theorem columns (i j : Fin 256) :
    ∑ k : Fin 256, psi ^ ((2 * k.rev.val + 1) * i.val) * psi ^ ((2 * k.val + 1) * j.val) = if i = j then 256 else 0 := by
  have e (k : Fin 256) : psi ^ ((2 * k.rev.val + 1) * i.val) * psi ^ ((2 * k.val + 1) * j.val) =
      psi ^ ((j.val : ℤ) - i.val) * (psi ^ (2 * ((j.val : ℤ) - i.val))) ^ k.val := by
    have hk := k.2
    have one : psi ^ ((512 : ℤ) * i.val) = 1 := by
      rw [zpow_mul, zpow_ofNat, psi_full, one_zpow]
    have hr : (k.rev.val : ℤ) = 255 - k.val := by rw [Fin.val_rev]; omega
    rw [← mul_one (_ * (_ : Fp) ^ k.val), ← one, ← pow_add, ← zpow_natCast, ← zpow_natCast (psi ^ _), ← zpow_mul,
      ← zpow_add₀ psi_ne, ← zpow_add₀ psi_ne]
    congr 1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hr]
    push_cast
    ring
  have hi := i.2; have hj := j.2
  simp only [e, ← mul_sum]
  rw [sum_pow _ (by omega) (by omega)]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg (fun e => h (Fin.ext (by omega))), if_neg h, mul_zero]

/-! ## Inner products and ring products in slots -/
variable {S : Type} [AddCommGroup S] [Module Fp S] {n : ℕ}
theorem slot_pair (a : Fin 256 → Fp) (u : Fin 256 → S) :
    ∑ k, slot a k.rev • slot u k = ∑ i, (256 * a i) • u i := by
  simp only [slot, smul_eq_mul, smul_sum, smul_smul, sum_mul, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have (i : Fin 256) : ∑ k : Fin 256, (psi ^ ((2 * k.rev.val + 1) * i.val) * a i * psi ^ ((2 * k.val + 1) * j.val)) • u j =
      ((if i = j then 256 else 0) * a i) • u j := by
    rw [← columns, sum_mul, sum_smul]
    exact sum_congr rfl fun k _ => by rw [mul_right_comm]
  simp only [this, ite_mul, zero_mul, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
theorem slot_pow (k : Fin 256) : (psi ^ (2 * k.val + 1)) ^ 256 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, psi_half]
  exact Odd.neg_one_pow ⟨k, rfl⟩
theorem shift_pow {x : Fp} (hx : x ^ 256 = -1) (y : Fp) (m e : Fin 256) :
    x ^ ((m + e : Fin 256) : ℕ) * (if e ≤ m + e then y else -y) = x ^ (m : ℕ) * y * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [mul_right_comm, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring
theorem slot_mul (a b : Fin 256 → Fp) (k : Fin 256) :
    slot (fun m => ∑ e, (if e ≤ m then a (m - e) else -a (m - e)) * b e) k = slot a k * slot b k := by
  simp only [slot, smul_eq_mul, pow_mul _ (2 * k.val + 1), mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← mul_assoc, shift_pow (slot_pow k)]
  ring
theorem divNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem modNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem sum_places {M : Type} [AddCommMonoid M] (f : Fin (n * 256) → M) :
    ∑ p, f p = ∑ j, ∑ k, f (finProdFinEquiv (j, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem cross_sum (c : Poly) (u : Fin 256 → S) : ∑ k, onCross c k • slot u k = ∑ i, (-12 * (c i : Fp)) • u i := by
  have h := congrArg ((-12 * (256 : Fp)⁻¹) • ·) (slot_pair (fun i => (c i : Fp)) u)
  simp only [smul_sum, smul_smul] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, ← mul_assoc _ 256, inv_mul_cancel₀ ne256, one_mul]
/-- The factors on the slots of one part of the nonce. -/
theorem nonce_sum (c : Poly) (g : Fp) (d : Vec n Fp) (x : Vec n S) :
    ∑ p, (onCross c p.modNat * g * slots d (finProdFinEquiv (p.divNat, p.modNat.rev))) • slots x p =
      ∑ p, (-12 * g * scale c d p) • x p := by
  rw [sum_places, sum_places]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg ((-12 * (256 : Fp)⁻¹ * g) • ·)
    (slot_pair (fun m => scale c d (finProdFinEquiv (j, m))) fun i => x (finProdFinEquiv (j, i)))
  simp only [smul_sum, smul_smul] at h
  refine Eq.trans (sum_congr rfl fun k _ => ?_) (h.trans (sum_congr rfl fun i _ => ?_))
  · have e : slot (fun m => scale c d (finProdFinEquiv (j, m))) k.rev =
        slot (fun i => (c i : Fp)) k.rev * slot (fun e => d (finProdFinEquiv (j, e))) k.rev := by
      rw [← slot_mul]
      refine congrArg (slot · k.rev) (funext fun m => ?_)
      rw [scale, divNat_pair, modNat_pair, ringMul]
    rw [e, slots, slots, onCross]
    simp only [divNat_pair, modNat_pair]
    refine congrArg₂ _ ?_ rfl
    ring
  · rw [mul_right_comm _ _ g, mul_assoc (-12 * g), ← mul_assoc _ 256, inv_mul_cancel₀ ne256, one_mul]

/-! ## The test row -/
/-- The factors that test_form gives: those on Γ' take g₁². -/
def testFactor (ρ : Row) (c : Poly) (d : KeyVec) (n : Fin 3201) : Fp :=
  let f := slotFactor ρ c (Fin.append (slots d.s1) (slots d.s2)) n
  if 3072 ≤ n.val ∧ n.val < 3200 then f * ((ρ.g₁ * ρ.g₁ : ℕ) : Fp) else f
theorem sum_row {M : Type} [AddCommMonoid M] (f : Fin 3201 → M) : ∑ n, f n =
    (∑ i : Fin (5 * 256), f ⟨i, by omega⟩ + ∑ i : Fin (6 * 256), f ⟨1280 + i, by omega⟩) +
      (∑ i : Fin 256, f ⟨2816 + i, by omega⟩ + (∑ i : Fin 128, f ⟨3072 + i, by omega⟩ + f ⟨3200, by omega⟩)) := by
  rw [Fin.sum_univ_add (a := 2816) (b := 385) f, Fin.sum_univ_add (a := 5 * 256) (b := 6 * 256),
    Fin.sum_univ_add (a := 256) (b := 129), Fin.sum_univ_add (a := 128) (b := 1), Fin.sum_univ_one]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ (sum_congr rfl fun i _ => congrArg f (Fin.ext ?_)) rfl))
  simp only [Fin.natAdd, Fin.castAdd, Fin.castLE]; omega
theorem gram_factor (ρ : Row) (c : Poly) (d : KeyVec) (j : Fin 128) :
    testFactor ρ c d ⟨3072 + j, by omega⟩ = vCoef ρ c d (.inr (.inr (.inl j))) := by
  have hj := j.2
  simp only [testFactor, slotFactor, vCoef]
  rw [if_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.add_eq_left]
  push_cast
  split_ifs <;> ring
theorem test_sum (ρ : Row) (c : Poly) (d : KeyVec) (x : TestMask → S) :
    ∑ n, testFactor ρ c d n • inSlots x n = ∑ k, vCoef ρ c d k • x k := by
  rw [sum_row]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_))
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (nonce_sum c ρ.g₁ d.s1 fun k => x (.inl (.inl k)))
    have hi := i.2
    simp only [testFactor, slotFactor, inSlots]
    rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega), if_pos (by omega)]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    refine Eq.trans (congrArg _ (Fin.ext ?_)) (Fin.append_left _ _ _)
    simp only [Fin.val_castAdd, finProdFinEquiv_apply_val, Fin.val_rev, Fin.coe_divNat, Fin.coe_modNat]; omega
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (nonce_sum c ρ.g₂ d.s2 fun k => x (.inl (.inr k)))
    have hi := i.2
    simp only [testFactor, slotFactor, inSlots]
    rw [if_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega), if_neg (by omega)]
    refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg _ (Fin.ext ?_)) rfl) ?_) (congrArg _ (Fin.ext ?_))
    · simp only [Fin.coe_modNat]; omega
    · refine Eq.trans (congrArg _ (Fin.ext ?_)) (Fin.append_right _ _ _)
      simp only [Fin.val_natAdd, finProdFinEquiv_apply_val, Fin.val_rev, Fin.coe_divNat, Fin.coe_modNat]; omega
    · simp only; omega
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (cross_sum c fun k => x (.inr (.inl k)))
    have hi := i.2
    simp only [testFactor, slotFactor, inSlots]
    rw [if_neg (by omega), dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun j _ => ?_
    have hj := j.2
    rw [gram_factor]
    simp only [inSlots]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · rfl
end Refine.MoulinUnaided

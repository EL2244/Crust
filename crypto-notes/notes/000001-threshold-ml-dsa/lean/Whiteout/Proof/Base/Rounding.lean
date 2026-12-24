import Mathlib
/-! # Decompose and UseHint -/

namespace Whiteout.Base.Rounding
def q : ℤ := 8380417
def τ : ℕ := 49
abbrev Poly := Fin 256 → ℤ

section
open Polynomial
abbrev Coeffs := Fin 256 → ℤ
abbrev Rq := AdjoinRoot ((X : (ZMod 8380417)[X]) ^ 256 + 1)
noncomputable def ρ : Rq := AdjoinRoot.root _
noncomputable def emb (f : Coeffs) : Rq := ∑ i : Fin 256, (f i : Rq) * ρ ^ (i : ℕ)

def nmul (f g : Coeffs) : Coeffs :=
  fun k => ∑ i : Fin 256, (if i ≤ k then 1 else -1) * f i * g (k - i)

theorem ρ_pow : ρ ^ 256 = -1 := by
  have h : AdjoinRoot.mk ((X : (ZMod 8380417)[X]) ^ 256 + 1) (X ^ 256 + 1) = 0 :=
    AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem q_cast : ((q : ℤ) : Rq) = 0 := by
  have : ((q : ℤ) : Rq) = algebraMap (ZMod 8380417) Rq ((q : ℤ) : ZMod 8380417) := by simp
  rw [this]
  have : ((q : ℤ) : ZMod 8380417) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_rfl
  rw [this, map_zero]

theorem emb_add (f g : Coeffs) : emb (f + g) = emb f + emb g := by
  simp [emb, add_mul, Finset.sum_add_distrib]

theorem emb_sub (f g : Coeffs) : emb (f - g) = emb f - emb g := by
  simp [emb, sub_mul, Finset.sum_sub_distrib]

theorem emb_congr {f g : Coeffs} (h : ∀ k, q ∣ f k - g k) : emb f = emb g := by
  unfold emb
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨j, hj⟩ := h k
  have : f k = g k + q * j := by linarith
  rw [this]; push_cast; rw [q_cast]; ring

theorem emb_nmul (f g : Coeffs) : emb (nmul f g) = emb f * emb g := by
  unfold emb nmul
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  show (if i ≤ i + j then (1 : Rq) else -1) * (f i : Rq) * (g j : Rq) * ρ ^ ((i + j : Fin 256) : ℕ)
    = (f i : Rq) * ρ ^ (i : ℕ) * ((g j : Rq) * ρ ^ (j : ℕ))
  have hv : ((i + j : Fin 256) : ℕ) = (i.val + j.val) % 256 := Fin.val_add i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases hlt : i.val + j.val < 256
  · have h1 : i ≤ i + j := by rw [Fin.le_def, hv]; omega
    have h2 : ((i + j : Fin 256) : ℕ) = i.val + j.val := by rw [hv]; omega
    rw [if_pos h1, h2, pow_add]; ring
  · have h1 : ¬ i ≤ i + j := by rw [Fin.le_def, hv]; omega
    have h2 : i.val + j.val = ((i + j : Fin 256) : ℕ) + 256 := by rw [hv]; omega
    have h3 : ρ ^ i.val * ρ ^ j.val = -ρ ^ ((i + j : Fin 256) : ℕ) := by
      rw [← pow_add, h2, pow_add, ρ_pow]; ring
    rw [if_neg h1]
    linear_combination (-((f i : Rq) * (g j : Rq))) * h3

theorem aux_zero {R : Type} [CommRing R] [Nontrivial R] (n : ℕ) (hn : n ≠ 0) (p : R[X])
    (hd : p.degree < (n : WithBot ℕ)) (h : AdjoinRoot.mk ((X : R[X]) ^ n + 1) p = 0) : p = 0 := by
  rw [AdjoinRoot.mk_eq_zero] at h
  have hmonic : ((X : R[X]) ^ n + 1).Monic := by
    rw [← C_1]; exact monic_X_pow_add_C 1 hn
  have hdeg : ((X : R[X]) ^ n + 1).degree = (n : WithBot ℕ) := by
    rw [← C_1]; exact degree_X_pow_add_C (Nat.pos_of_ne_zero hn) 1
  by_contra hne
  exact hmonic.not_dvd_of_degree_lt hne (hdeg ▸ hd) h

theorem emb_eq_iff (f g : Coeffs) : emb f = emb g ↔ ∀ k, q ∣ f k - g k := by
  refine ⟨fun h k => ?_, emb_congr⟩
  have h0 : emb (f - g) = 0 := by rw [emb_sub, h, sub_self]
  set p : (ZMod 8380417)[X] := ∑ i : Fin 256, C (((f - g) i : ℤ) : ZMod 8380417) * X ^ (i : ℕ)
    with hp
  have hmk : AdjoinRoot.mk ((X : (ZMod 8380417)[X]) ^ 256 + 1) p = 0 := by
    rw [← h0, hp, map_sum]
    unfold emb ρ
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X, map_intCast, map_intCast]
  have : Fact (1 < 8380417) := ⟨by norm_num⟩
  have hz : p = 0 := aux_zero 256 (by norm_num) p (degree_sum_fin_lt _) hmk
  have hk : p.coeff k = (((f - g) k : ℤ) : ZMod 8380417) := by
    rw [hp, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [if_neg]; intro e; exact hj (Fin.ext e).symm
    · simp
  rw [hz, coeff_zero] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8380417).1 hk.symm

def IsChallenge (c : Coeffs) : Prop :=
  (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ (Finset.univ.filter fun k => c k ≠ 0).card = τ

end
end Whiteout.Base.Rounding

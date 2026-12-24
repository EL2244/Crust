import Aggregate.Circuit.Statement.Constants

namespace Aggregate.Circuit
namespace Hint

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

theorem emb_smul (n : ℤ) (f : Coeffs) : emb (fun k => n * f k) = (n : Rq) * emb f := by
  simp [emb, Finset.mul_sum, mul_assoc]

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

theorem aux_ind {R : Type} [CommRing R] (F : R[X]) (P : AdjoinRoot F → Prop)
    (h1 : ∀ (c : R) (n : ℕ), P (AdjoinRoot.of F c * AdjoinRoot.root F ^ n))
    (h2 : ∀ x y, P x → P y → P (x + y)) (x : AdjoinRoot F) : P x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add]; exact h2 _ _ hp hr
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      exact h1 c n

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

theorem emb_surjective : Function.Surjective emb := by
  have hconst : ∀ n : ℤ, emb (Pi.single 0 n) = (n : Rq) := by
    intro n
    unfold emb
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hρ : emb (Pi.single 1 1) = ρ := by
    unfold emb
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hpow : ∀ n : ℕ, ∃ f, emb f = ρ ^ n := by
    intro n
    induction n with
    | zero => exact ⟨Pi.single 0 1, by rw [hconst, pow_zero, Int.cast_one]⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨nmul f (Pi.single 1 1),
        (emb_nmul f _).trans ((congrArg₂ (· * ·) hf hρ).trans (pow_succ ρ n).symm)⟩
  refine aux_ind _ (fun x => ∃ f, emb f = x) (fun c n => ?_) (fun x y hx hy => ?_)
  · obtain ⟨f, hf⟩ := hpow n
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨fun k => m * f k, by rw [emb_smul, hf, map_intCast]; rfl⟩
  · obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, emb_add f g⟩

def IsWApprox (A : Fin 6 → Fin 5 → Rq) (t1 : Fin 6 → Coeffs) (c : Coeffs) (z : Fin 5 → Coeffs)
    (w' : Fin 6 → Coeffs) : Prop :=
  ∀ i, emb (w' i) = ∑ j, A i j * emb (z j) - emb c * (emb (t1 i) * 2 ^ d)

end Hint
end Aggregate.Circuit

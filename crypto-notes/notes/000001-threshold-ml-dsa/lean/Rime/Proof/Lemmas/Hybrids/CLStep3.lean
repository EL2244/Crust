import Rime.Proof.Lemmas.Hybrids.CLStep2

open Finset Matrix

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000

lemma SA_add {a b : Fin 256 → ℝ} (ha : SA a) (hb : SA b) : SA (a + b) := by
  rw [SA_iff] at *; intro m hm; simp only [Pi.add_apply, ha m hm, hb m hm]; ring
lemma SA_smul {b : Fin 256 → ℝ} (s : ℝ) (hb : SA b) : SA (s • b) := by
  rw [SA_iff] at *; intro m hm; simp only [Pi.smul_apply, smul_eq_mul, hb m hm]; ring
lemma SA_sub {a b : Fin 256 → ℝ} (ha : SA a) (hb : SA b) : SA (a - b) := by
  rw [SA_iff] at *; intro m hm; simp only [Pi.sub_apply, ha m hm, hb m hm]; ring

lemma sum_abs_nega_col (x : Fin 256 → ℝ) (j : Fin 256) : ∑ m, |nega x m j| = ∑ i, |x i| := by
  rw [← Equiv.sum_comp (Equiv.subRight j) (fun i => |x i|)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.subRight_apply, nega]
  split_ifs <;> simp

lemma sum_abs_conj (x : Fin 256 → ℝ) : ∑ j, |conj x j| = ∑ i, |x i| := by
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) (fun i => |x i|)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.neg_apply, conj]
  split_ifs with h
  · simp [h]
  · simp

lemma sum_abs_rho (x : Fin 256 → ℝ) : ∑ m, |rmul x (conj x) m| ≤ (∑ i, |x i|) ^ 2 := by
  calc ∑ m, |rmul x (conj x) m| ≤ ∑ m, ∑ j, |nega x m j| * |conj x j| := by
        refine Finset.sum_le_sum fun m _ => ?_
        unfold rmul; simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ = ∑ j, ∑ m, |conj x j| * |nega x m j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = ∑ j, |conj x j| * ∑ m, |nega x m j| := by simp only [Finset.mul_sum]
    _ = (∑ i, |x i|) ^ 2 := by
        simp only [sum_abs_nega_col, ← Finset.sum_mul, sum_abs_conj]; ring

lemma sum_abs_cR {w : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball w) : ∑ i, |cR c i| = w := by
  rw [← sum_sq_ball hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (mem_ball.1 hc).1 i
  rcases this with h | h | h <;> simp [cR, h]

theorem step_ineq (cut : ℕ → ℤ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 49) (arr : Array ℤ)
    (hflag : (stepZ cut k arr).2.2 = true) (c : Fin 256 → ℤ) (hc : c ∈ ball (k - 1)) :
    Q (toR (2 ^ 30) arr) (cR c) + 2 * ((scOf cut k arr : ℝ) * (257 - k : ℕ) / 2 ^ 31) / (257 - k : ℕ) *
        ((nega (toR (2 ^ 30) arr) *ᵥ cR c) ⬝ᵥ (nega (toR (2 ^ 30) arr) *ᵥ cR c))
      ≤ Q (toR (2 ^ 30) (stepZ cut k arr).1) (cR c) + (((stepZ cut k arr).2.1 : ℝ) + (k - 1 : ℕ) ^ 2) / 2 ^ 30 := by
  have hfl := hflag
  simp only [stepZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hfl
  have hincr : (stepZ cut k arr).2.1 = (k - 1 : ℤ) * (shr (scOf cut k arr * square (eOf arr) 0) 60 + 1) := by
    rw [stepZ_eq]; rfl
  have hN : ∀ j : ℕ, ∀ hj : j < 128, (stepZ cut k arr).1.getD j 0 =
      if j = 0 then 0 else (eOf arr).getD j 0 + shr (scOf cut k arr * square (eOf arr) j) 60 := by
    intro j hj; rw [stepZ_eq, getD_ofFn _ j hj]
  have hae : toR (2 ^ 30) arr = toR (2 ^ 30) (eOf arr) := (toR_eOf hfl.1 _).symm
  rw [hincr, hae]
  generalize (stepZ cut k arr).1 = N at hN ⊢
  generalize scOf cut k arr = sc at hN ⊢
  generalize eOf arr = e at hN ⊢
  set s : ℝ := 2 ^ 30 with hs
  have hs0 : (0 : ℝ) < s := by positivity
  have hs2 : s ^ 2 = 2 ^ 60 := by rw [hs]; norm_num
  have hSA : SA (toR s e) := SA_toR s e
  generalize ha : toR s e = a at hSA ⊢
  have hm0 : ((257 - k : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((257 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 257 - k)
    exact this.ne'
  have hth : 2 * ((sc : ℝ) * (257 - k : ℕ) / 2 ^ 31) / (257 - k : ℕ) = (sc : ℝ) / s := by
    rw [hs]; field_simp
  rw [hth, sq_norm hSA]
  set sp : ℝ := (sc : ℝ) / s with hsp
  have h1 : Q a (cR c) + sp * Q (rmul a a) (cR c) =
      Q (toR s N) (cR c) + Q (a + sp • rmul a a - toR s N) (cR c) := by
    rw [← Q_smul, ← Q_add, ← Q_add]; congr 1; abel
  rw [h1, add_le_add_iff_left, corr_all]
  set d := a + sp • rmul a a - toR s N with hd
  have hdSA : SA d := SA_sub (SA_add hSA (SA_smul sp (SA_sq hSA))) (SA_toR s N)
  have hsq : ∀ m : Fin 256, rmul a a m = (square e m.1 : ℝ) / s ^ 2 := fun m => by
    rw [← ha]; exact square_eq s hs0.ne' e m
  have hd0 : d 0 = (sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90 := by
    have : a 0 = 0 := by rw [← ha]; exact toR_zero s e
    simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, toR_zero, this, hsp, hs2]
    simp only [Fin.val_zero]; rw [hs]; field_simp; ring
  have hlow : ∀ m : Fin 256, 1 ≤ m.1 → m.1 ≤ 127 → 0 ≤ d m ∧ d m < 1 / s := by
    intro m h1 h2
    have ham : a m = ((e.getD m.1 0 : ℤ) : ℝ) / s := by rw [← ha]; unfold toR; rw [if_pos ⟨h1, h2⟩]
    have hNm : toR s N m = (((e.getD m.1 0 + shr (sc * square e m.1) 60 : ℤ)) : ℝ) / s := by
      unfold toR; rw [if_pos ⟨h1, h2⟩, hN m.1 (by omega), if_neg (by omega)]
    have hdm : d m = ((sc * square e m.1 : ℤ) / 2 ^ 60 - (shr (sc * square e m.1) 60 : ℝ)) / s := by
      simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, ham, hNm, hsp, hs2]
      push_cast; field_simp; ring
    have l1 := shr_le (sc * square e m.1) 60
    have l2 := shr_add_one_gt (sc * square e m.1) 60
    rw [hdm]
    constructor
    · exact div_nonneg (by linarith) hs0.le
    · rw [div_lt_div_iff_of_pos_right hs0]; linarith
  have hdm : ∀ m : Fin 256, m ≠ 0 → |d m| ≤ 1 / s := by
    intro m hm
    have hm0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
    have hmv := m.2
    have hneg : (-m).1 = 256 - m.1 := by rw [Fin.val_neg']; omega
    rcases lt_trichotomy m.1 128 with hlt | heq | hgt
    · have := hlow m (by omega) (by omega); rw [abs_of_nonneg this.1]; exact this.2.le
    · have h := (SA_iff d).1 hdSA m hm
      have hmm : -m = m := Fin.ext (by rw [hneg]; omega)
      rw [hmm] at h
      have : d m = 0 := by linarith
      rw [this, abs_zero]; positivity
    · have h := (SA_iff d).1 hdSA m hm
      have hl := hlow (-m) (by omega) (by omega)
      rw [h] at hl
      rw [abs_of_nonpos (by linarith [hl.1])]; linarith [hl.2]
  have hrho0 : rmul (cR c) (conj (cR c)) 0 = (k - 1 : ℕ) := by rw [rho0, sum_sq_ball hc]
  have habs := sum_abs_rho (cR c)
  rw [sum_abs_cR hc] at habs
  rw [← Finset.add_sum_erase _ _ (mem_univ 0), hrho0, hd0]
  have hrest : ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m ≤ ((k - 1 : ℕ) : ℝ) ^ 2 / s := by
    calc ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m
        ≤ ∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m| * (1 / s) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdm m (Finset.mem_erase.1 hm).1) (abs_nonneg _)
      _ ≤ (∑ m, |rmul (cR c) (conj (cR c)) m|) * (1 / s) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => abs_nonneg _) (by positivity)
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ 2 / s := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right habs hs0.le
  have hd0le : (sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90 ≤ ((shr (sc * square e 0) 60 : ℤ) + 1 : ℝ) / s := by
    have := shr_add_one_gt (sc * square e 0) 60
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at this
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  have hk1 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
  have hcast : (((k : ℤ) - 1 : ℤ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  calc ((k - 1 : ℕ) : ℝ) * ((sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90)
        + ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m
      ≤ ((k - 1 : ℕ) : ℝ) * (((shr (sc * square e 0) 60 : ℤ) + 1 : ℝ) / s) + ((k - 1 : ℕ) : ℝ) ^ 2 / s :=
        add_le_add (mul_le_mul_of_nonneg_left hd0le hk1) hrest
    _ = (((((k : ℤ) - 1) * (shr (sc * square e 0) 60 + 1) : ℤ) : ℝ) + ((k - 1 : ℕ) : ℝ) ^ 2) / s := by
        push_cast; rw [← hcast]; push_cast; ring

end Rime.Lemmas.Hybrids.C

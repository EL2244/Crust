import Rime.Proof.Lemmas.Hybrids.CCode
import Rime.Proof.Lemmas.Hybrids.CDefs

open Finset

namespace Rime.Lemmas.Hybrids.C

def psiStep (x : ℤ) (p : ℤ) (i : ℕ) : ℤ :=
  ONE + shr ((shr (x * p) 30 + 1) *
    ((2 : ℤ) ^ 40 / ((2 * (24 - (i : ℤ)) + 1) * (2 * (24 - (i : ℤ)) + 2)) + 1)) 40 + 1

set_option maxRecDepth 100000 in
theorem psiZ_eq (u : ℤ) : psiZ u = (List.range 24).foldl (psiStep (shr (u * u) 30 + 1)) (2 * ONE) := by
  unfold psiZ psiStep
  rfl

lemma lt_ediv_add_one (y d : ℤ) (hd : 0 < d) : (y : ℝ) / d < ((y / d : ℤ) : ℝ) + 1 := by
  have h1 := Int.emod_add_mul_ediv y d
  have h2 := Int.emod_lt_of_pos y hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd']
  have e : (y : ℝ) = ((y % d : ℤ) : ℝ) + d * ((y / d : ℤ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : ((y % d : ℤ) : ℝ) < d := by exact_mod_cast h2
  have e2 : (((y / d : ℤ) : ℝ) + 1) * d = d * ((y / d : ℤ) : ℝ) + d := by ring
  rw [e2, e]
  linarith

lemma shr_gt (y : ℤ) (k : ℕ) : (y : ℝ) / 2 ^ k < (shr y k : ℝ) + 1 := by
  have := lt_ediv_add_one y (2 ^ k) (by positivity)
  simpa [shr] using this

lemma shr_nonneg {y : ℤ} (hy : 0 ≤ y) (k : ℕ) : 0 ≤ shr y k := Int.ediv_nonneg hy (by positivity)

noncomputable def Hr (X : ℝ) : ℕ → ℝ
  | 0 => 2
  | t + 1 => 1 + X * Hr X t / (((49 : ℝ) - 2 * t) * (50 - 2 * t))

lemma den_pos {t : ℕ} (ht : t < 24) : (0 : ℝ) < ((49 : ℝ) - 2 * t) * (50 - 2 * t) := by
  have : (t : ℝ) ≤ 23 := by exact_mod_cast (by omega : t ≤ 23)
  nlinarith

lemma step_bound {x p : ℤ} {X H : ℝ} {t : ℕ} (ht : t < 24) (hx : 0 ≤ x) (hp : 0 ≤ p) (hX : 0 ≤ X)
    (hH : 0 ≤ H) (hxX : X ≤ (x : ℝ) / 2 ^ 30) (hpH : H ≤ (p : ℝ) / 2 ^ 30) :
    0 ≤ psiStep x p t ∧ 1 + X * H / (((49 : ℝ) - 2 * t) * (50 - 2 * t)) ≤ (psiStep x p t : ℝ) / 2 ^ 30 := by
  set d : ℤ := (2 * (24 - (t : ℤ)) + 1) * (2 * (24 - (t : ℤ)) + 2) with hd
  have ht' : (t : ℤ) ≤ 23 := by exact_mod_cast (by omega : t ≤ 23)
  have hdpos : 0 < d := by rw [hd]; nlinarith
  have hdR : (d : ℝ) = ((49 : ℝ) - 2 * t) * (50 - 2 * t) := by rw [hd]; push_cast; ring
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  set A := shr (x * p) 30 + 1 with hAdef
  set B := (2 : ℤ) ^ 40 / d + 1 with hBdef
  have hA0 : 0 ≤ A := by have := shr_nonneg (mul_nonneg hx hp) 30; omega
  have hA : (x : ℝ) * p / 2 ^ 30 ≤ A := by
    have := shr_gt (x * p) 30; rw [hAdef]; push_cast at this ⊢ <;> linarith
  have hB : (2 : ℝ) ^ 40 / d ≤ B := by
    have := lt_ediv_add_one (2 ^ 40) d hdpos; rw [hBdef]; push_cast at this ⊢ <;> linarith
  have hB0 : 0 ≤ B := by
    have := Int.ediv_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 40) hdpos.le; omega
  have hC : ((A * B : ℤ) : ℝ) / 2 ^ 40 < (shr (A * B) 40 : ℝ) + 1 := shr_gt (A * B) 40
  have hC0 := shr_nonneg (mul_nonneg hA0 hB0) 40
  have e : psiStep x p t = ONE + shr (A * B) 40 + 1 := rfl
  have hpos : 0 ≤ psiStep x p t := by
    rw [e]; unfold ONE
    have : (0 : ℤ) ≤ 2 ^ 30 := by positivity
    omega
  refine ⟨hpos, ?_⟩
  have h1 : X * H ≤ (x : ℝ) / 2 ^ 30 * ((p : ℝ) / 2 ^ 30) := mul_le_mul hxX hpH hH (by
    have : (0 : ℝ) ≤ x := by exact_mod_cast hx
    positivity)
  have h2 : (x : ℝ) * p / 2 ^ 30 * ((2 : ℝ) ^ 40 / d) ≤ (A : ℝ) * B :=
    mul_le_mul hA hB (by positivity) (by exact_mod_cast hA0)
  have key : X * H / (((49 : ℝ) - 2 * t) * (50 - 2 * t)) ≤ ((shr (A * B) 40 : ℝ) + 1) / 2 ^ 30 := by
    rw [← hdR]
    calc X * H / d ≤ (x : ℝ) / 2 ^ 30 * ((p : ℝ) / 2 ^ 30) / d := div_le_div_of_nonneg_right h1 hd'.le
      _ = (x : ℝ) * p / 2 ^ 30 * ((2 : ℝ) ^ 40 / d) / 2 ^ 40 / 2 ^ 30 := by field_simp
      _ ≤ (A : ℝ) * B / 2 ^ 40 / 2 ^ 30 := by gcongr
      _ ≤ ((shr (A * B) 40 : ℝ) + 1) / 2 ^ 30 := by
          gcongr
          push_cast at hC
          exact hC.le
  have e3 : ((ONE + shr (A * B) 40 + 1 : ℤ) : ℝ) / 2 ^ 30 = 1 + ((shr (A * B) 40 : ℝ) + 1) / 2 ^ 30 := by
    simp only [ONE]; push_cast; field_simp; ring
  rw [e, e3]
  linarith

theorem loop_bound (x : ℤ) (X : ℝ) (hx : 0 ≤ x) (hX : 0 ≤ X) (hxX : X ≤ (x : ℝ) / 2 ^ 30) :
    ∀ t, t ≤ 24 → 0 ≤ (List.range t).foldl (psiStep x) (2 * ONE) ∧
      Hr X t ≤ (((List.range t).foldl (psiStep x) (2 * ONE) : ℤ) : ℝ) / 2 ^ 30 ∧ 0 ≤ Hr X t
  | 0, _ => by
    refine ⟨by simp [ONE], ?_, by simp [Hr]⟩
    simp [Hr, ONE]
    norm_num
  | t + 1, ht => by
    obtain ⟨h0, h1, h2⟩ := loop_bound x X hx hX hxX t (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨s0, s1⟩ := step_bound (t := t) (by omega) hx h0 hX h2 hxX h1
    refine ⟨s0, by simpa only [Hr] using s1, ?_⟩
    simp only [Hr]
    have := div_nonneg (mul_nonneg hX h2) (den_pos (t := t) (by omega)).le
    linarith

noncomputable def T (X : ℝ) (k : ℕ) : ℝ := 2 * X ^ k / ((2 * k + 2).factorial : ℝ)

lemma T_succ (X : ℝ) (k : ℕ) :
    T X (k + 1) = T X k * X / (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ)) := by
  unfold T
  rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma T_nonneg {X : ℝ} (hX : 0 ≤ X) (k : ℕ) : 0 ≤ T X k := by unfold T; positivity

lemma hasSum_T (v : ℝ) : HasSum (fun k => T (v ^ 2) k) (psi v) := by
  by_cases hv : v = 0
  · subst hv
    have e : (fun k => T ((0 : ℝ) ^ 2) k) = fun k => if k = 0 then 1 else 0 := by
      funext k
      cases k with
      | zero => simp [T]
      | succ k => simp [T]
    rw [e, psi, if_pos rfl]
    exact hasSum_ite_eq 0 1
  · have h := Real.hasSum_cosh v
    have h1 := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    have h2 := h1.mul_left (2 / v ^ 2)
    have e : (fun k => T (v ^ 2) k) = fun i => 2 / v ^ 2 * (v ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ)) := by
      funext k
      unfold T
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_mul]
      field_simp
    have e2 : psi v = 2 / v ^ 2 * (Real.cosh v - 1) := by
      rw [psi, if_neg hv]; ring
    rw [e, e2]
    exact h2

lemma Hr_mul (X : ℝ) : ∀ t, t ≤ 24 →
    Hr X t * T X (24 - t) = ∑ k ∈ Ico (24 - t) 24, T X k + 2 * T X 24
  | 0, _ => by simp [Hr]
  | t + 1, ht => by
    have ih := Hr_mul X t (by omega)
    have e1 : 24 - t = (23 - t) + 1 := by omega
    have e2 : 24 - (t + 1) = 23 - t := by omega
    have hT : T X (24 - t) = T X (23 - t) * X / (((49 : ℝ) - 2 * t) * (50 - 2 * t)) := by
      rw [e1, T_succ]
      have h23 : ((23 - t : ℕ) : ℝ) = 23 - t := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast [h23]
      ring_nf
    have hD := (den_pos (t := t) (by omega)).ne'
    rw [e2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 23 - t < 24), ← e1, add_assoc, ← ih, hT]
    simp only [Hr]
    field_simp

lemma T_half {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 64) {k : ℕ} (hk : 24 ≤ k) : T X (k + 1) ≤ T X k / 2 := by
  rw [T_succ]
  have hT := T_nonneg hX0 k
  have hk' : (24 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (128 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) := by push_cast; nlinarith
  have hD : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hD two_pos]
  nlinarith [mul_le_mul_of_nonneg_left (show X * 2 ≤ ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) by
    linarith) hT]

lemma T_geom {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 64) : ∀ i, T X (i + 25) ≤ T X 24 * (1 / 2) ^ (i + 1)
  | 0 => by simpa [div_eq_mul_inv, mul_comm] using T_half hX0 hX (le_refl 24)
  | i + 1 => by
    have := T_geom hX0 hX i
    have h := T_half hX0 hX (k := i + 25) (by omega)
    rw [show i + 1 + 25 = i + 25 + 1 by ring]
    calc T X (i + 25 + 1) ≤ T X (i + 25) / 2 := h
      _ ≤ T X 24 * (1 / 2) ^ (i + 1) / 2 := by gcongr
      _ = T X 24 * (1 / 2) ^ (i + 1 + 1) := by ring

lemma psi_le_Hr {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 8) : psi v ≤ Hr (v ^ 2) 24 := by
  set X := v ^ 2 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ 64 := by nlinarith
  have hs := hasSum_T v
  have hsum : Summable (fun k => T X k) := hs.summable
  rw [← hs.tsum_eq, ← hsum.sum_add_tsum_nat_add 25]
  have htail : ∑' i, T X (i + 25) ≤ T X 24 := by
    have hg : Summable fun i : ℕ => T X 24 * (1 / 2 : ℝ) ^ (i + 1) :=
      (summable_geometric_two.mul_left (T X 24 / 2)).congr fun i => by ring
    calc ∑' i, T X (i + 25) ≤ ∑' i : ℕ, T X 24 * (1 / 2 : ℝ) ^ (i + 1) :=
          Summable.tsum_le_tsum (T_geom hX0 hX) ((summable_nat_add_iff 25).2 hsum) hg
      _ = T X 24 := by
          rw [tsum_mul_left]
          have : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
            have h := tsum_geometric_two
            calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = ∑' i : ℕ, (1 / 2) * (1 / 2 : ℝ) ^ i := by
                  congr 1; funext i; ring
              _ = 1 := by rw [tsum_mul_left, h]; norm_num
          rw [this, mul_one]
  have hHr := Hr_mul X 24 le_rfl
  have hT0 : T X 0 = 1 := by simp [T]
  rw [Nat.sub_self, hT0, mul_one] at hHr
  rw [hHr, Finset.sum_range_succ, ← Finset.range_eq_Ico]
  linarith

theorem psiZ_nonneg {u : ℤ} (h0 : 0 ≤ u) : 0 ≤ psiZ u := by
  rw [psiZ_eq]
  have hx : 0 ≤ shr (u * u) 30 + 1 := by have := shr_nonneg (mul_self_nonneg u) 30; omega
  exact (loop_bound _ 0 hx le_rfl (by positivity) 24 le_rfl).1

theorem psiZ_ge {u : ℤ} (h0 : 0 ≤ u) (h8 : u ≤ 8 * ONE) :
    psi ((u : ℝ) / 2 ^ 30) ≤ (psiZ u : ℝ) / 2 ^ 30 := by
  set v : ℝ := (u : ℝ) / 2 ^ 30 with hv
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hv0 : 0 ≤ v := by positivity
  have hv8 : v ≤ 8 := by
    have : (u : ℝ) ≤ 8 * 2 ^ 30 := by unfold ONE at h8; exact_mod_cast h8
    rw [hv, div_le_iff₀ (by positivity)]; linarith
  have hx : 0 ≤ shr (u * u) 30 + 1 := by have := shr_nonneg (mul_self_nonneg u) 30; omega
  have hxX : v ^ 2 ≤ ((shr (u * u) 30 + 1 : ℤ) : ℝ) / 2 ^ 30 := by
    have h := shr_gt (u * u) 30
    push_cast at h ⊢
    have e : v ^ 2 = (u : ℝ) * u / 2 ^ 30 / 2 ^ 30 := by rw [hv]; ring
    rw [e]
    gcongr
  rw [psiZ_eq]
  exact (psi_le_Hr hv0 hv8).trans (loop_bound _ (v ^ 2) hx (by positivity) hxX 24 le_rfl).2.1

end Rime.Lemmas.Hybrids.C

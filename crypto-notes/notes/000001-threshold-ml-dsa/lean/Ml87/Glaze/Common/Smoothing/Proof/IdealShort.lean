import Ml87.Glaze.Common.Smoothing.Proof.Lift
import Ml87.Glaze.Common.Smoothing.Proof.Subspace
import Ml87.Glaze.Common.Smoothing.Proof.Slots
-- A copy of `Common.Smoothing.Proof.IdealShort`, cut to what is used here, with no constant changed.
/-! # Gaussian sums over ideals: the bound from the shortest vector -/
namespace Common.Smoothing
open Real Finset Matrix

/-- `λ₁ ≥ q^(j/n)`. -/
theorem lambda1' (J : Finset (Fin 256)) (x : Fin 256 → ℤ) (hx : x ≠ 0) (hJ : red x ∈ IJ J) :
    (q : ℤ) ^ (2 * #J) ≤ (∑ i, x i ^ 2) ^ 256 := by
  have hs0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJle : #J ≤ 256 := by simpa using Finset.card_le_univ J
  rcases Nat.eq_zero_or_pos #J with h0 | hpos
  · rw [h0, mul_zero, pow_zero]
    apply one_le_pow₀
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := hi
    have h1 : 0 < x i ^ 2 := by positivity
    have h2 : x i ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    omega
  · by_contra hlt
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hs0
    rw [hs] at hlt
    have hlt' : s ^ 256 < q ^ (2 * ((#J - 1) + 1)) := by
      rw [Nat.sub_add_cancel hpos]
      have := not_le.1 hlt
      exact_mod_cast this
    have h2 := rank_nega_ge x hx s (#J - 1) hs.le hlt'
    let e := J.equivFin.symm
    have h1 := slots_add_rank_le (j := #J) hJle (fun i => (x i : Fq))
      (fun i => root (e i)) (root_injective.comp (Subtype.val_injective.comp e.injective))
      (fun i => root_pow _) (fun i => hJ _ (e i).2)
    omega

theorem summable_gauss {u : ℝ} (hu : 0 < u) :
    Summable fun n : ℤ => exp (-(n : ℝ) ^ 2 / (2 * u)) := by
  simpa using summable_theta hu 0

open Classical in
/-- S(J) is the sum over the integer lift of I_J. -/
theorem SJ_eq_tsum {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J = ∑' x : Fin 256 → ℤ,
      if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0 := by
  have h := tsum_lift (ι := Fin 256) (g := fun _ n => exp (-(n : ℝ) ^ 2 / (2 * u)))
    (fun _ _ => (exp_pos _).le) (fun _ => summable_gauss hu) (fun y => y ∈ IJ J)
  rw [h]
  unfold SJ subSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ IJ J
  · rw [if_pos hy, if_pos hy]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold th
    refine tsum_congr fun k => ?_
    simp
  · rw [if_neg hy, if_neg hy]

open Classical in
theorem summable_lift {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    Summable fun x : Fin 256 → ℤ =>
      if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0 := by
  have hs := summable_pi_prod (ι := Fin 256) (g := fun _ n => exp (-(n : ℝ) ^ 2 / (2 * u)))
    (fun _ _ => (exp_pos _).le) (fun _ => summable_gauss hu)
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) hs
  · split_ifs
    · exact Finset.prod_nonneg fun _ _ => (exp_pos _).le
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun _ _ => (exp_pos _).le

theorem prod_gauss (u : ℝ) (x : Fin 256 → ℤ) :
    ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) = exp (-(∑ i, ((x i : ℤ) : ℝ) ^ 2) / (2 * u)) := by
  rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Banaszczyk's tail bound with a free scale `T ≥ 1`. -/
theorem SJ_le_ii' {u T r2 : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (q : ℝ) ^ (2 * #J)) :
    SJ (th u) J - 1 ≤ T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * u))) * SJ (th u) J := by
  classical
  have hT0 : 0 < T := by linarith
  have hTu : 0 < T * u := by positivity
  set K0 := exp (-(r2 * (1 - 1 / T) / (2 * u))) with hK0
  have hK0pos : 0 < K0 := exp_pos _
  have hone : Summable fun x : Fin 256 → ℤ => if x = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : Fin 256 → ℤ) (1 : ℝ)).summable
  have hterm : ∀ x : Fin 256 → ℤ,
      (if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0) ≤
        (if x = 0 then (1 : ℝ) else 0) +
          K0 * (if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * (T * u))) else 0) := by
    intro x
    by_cases hx : red x ∈ IJ J
    · rw [if_pos hx, if_pos hx, prod_gauss, prod_gauss]
      by_cases h0 : x = 0
      · subst h0
        simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, neg_zero, zero_div, exp_zero, if_true, mul_one]
        linarith
      · rw [if_neg h0, zero_add, hK0, ← exp_add]
        apply exp_le_exp.2
        set s : ℝ := ∑ i, ((x i : ℤ) : ℝ) ^ 2 with hs
        have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hl : (q : ℝ) ^ (2 * #J) ≤ s ^ 256 := by
          have := lambda1' J x h0 hx
          rw [hs]
          exact_mod_cast this
        have hrs : r2 ≤ s := by
          by_contra hlt
          have := pow_lt_pow_left₀ (not_le.1 hlt) hs0 (n := 256) (by norm_num)
          linarith
        have hT1 : 0 ≤ 1 - 1 / T := by
          rw [sub_nonneg, div_le_one hT0]; exact hT
        have e1 : -(r2 * (1 - 1 / T) / (2 * u)) + -s / (2 * (T * u)) - -s / (2 * u)
            = (s - r2) * (1 - 1 / T) / (2 * u) := by
          field_simp
          ring
        have e2 : 0 ≤ (s - r2) * (1 - 1 / T) / (2 * u) :=
          div_nonneg (mul_nonneg (sub_nonneg.2 hrs) hT1) (by positivity)
        linarith
    · rw [if_neg hx, if_neg hx, mul_zero, add_zero]
      split_ifs <;> norm_num
  have h1 : SJ (th u) J ≤ 1 + K0 * SJ (th (T * u)) J := by
    rw [SJ_eq_tsum hu, SJ_eq_tsum hTu]
    have hsum := (summable_lift hu J).tsum_le_tsum hterm
      (hone.add ((summable_lift hTu J).mul_left K0))
    rw [hone.tsum_add ((summable_lift hTu J).mul_left K0), tsum_mul_left, tsum_ite_eq] at hsum
    convert hsum using 2
  have h2 : SJ (th (T * u)) J ≤ T ^ 128 * SJ (th u) J := by
    have := subSum_scale (ι := Fin 256) hu hT (IJ J)
    have e : √T ^ 256 = T ^ 128 := by
      rw [show √T ^ 256 = (√T ^ 2) ^ 128 by ring, Real.sq_sqrt hT0.le]
    rw [Fintype.card_fin, e] at this
    exact this
  have h3 := mul_le_mul_of_nonneg_left h2 hK0pos.le
  nlinarith [h3]

end Common.Smoothing

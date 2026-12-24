import LowerBounds.Reject.Statement
/-! # The mean of a piece on a pass

The normalised coordinates of all pieces form an orthonormal system, and Bessel's inequality for `acc/p - 1` bounds the
sum of their squared means on a pass by `1/p - 1`. -/
namespace LowerBounds.Reject
open Finset

theorem bessel {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (w r : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (f : ι → Ω → ℝ)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (ho : ∀ i i', ∑ o, w o * (f i o * f i' o) = if i = i' then v i else 0) :
    ∑ i, (∑ o, w o * (r o * f i o)) ^ 2 / v i ≤ ∑ o, w o * r o ^ 2 := by
  set m : ι → ℝ := fun i => (∑ o, w o * (r o * f i o)) / v i with hm
  have h0 : 0 ≤ ∑ o, w o * (r o - ∑ i, m i * f i o) ^ 2 := sum_nonneg fun o _ => mul_nonneg (hw o) (sq_nonneg _)
  have h1 : ∑ o, w o * (r o * ∑ i, m i * f i o) = ∑ i, m i * ∑ o, w o * (r o * f i o) := by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun o _ => by ring
  have h2 : ∑ o, w o * (∑ i, m i * f i o) ^ 2 = ∑ i, m i ^ 2 * v i := by
    have : ∀ o, w o * (∑ i, m i * f i o) ^ 2 = ∑ i, ∑ i', m i * m i' * (w o * (f i o * f i' o)) := by
      intro o; rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun i' _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, ho]
    simp [sq]
  have h3 : ∑ o, w o * (r o - ∑ i, m i * f i o) ^ 2 = ∑ o, w o * r o ^ 2 -
      2 * ∑ o, w o * (r o * ∑ i, m i * f i o) + ∑ o, w o * (∑ i, m i * f i o) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun o _ => by ring
  have h4 : ∀ i, m i * ∑ o, w o * (r o * f i o) = (∑ o, w o * (r o * f i o)) ^ 2 / v i := fun i => by
    rw [hm]; ring
  have h5 : ∀ i, m i ^ 2 * v i = (∑ o, w o * (r o * f i o)) ^ 2 / v i := fun i => by
    have := (hv i).ne'; rw [hm]; field_simp
  rw [h3, h1, h2] at h0
  simp only [h4, h5] at h0
  linarith

theorem meanShift_holds : MeanShift := by
  intro Ω _ T n w acc y v V p hT hw hw1 hp hp0 hv hV hmean hcov
  have hb := bessel w (fun o => acc o / p - 1) (fun o => (hw o).1) (fun i : Fin T × Fin n => y i.1 i.2)
    (fun i => v i.1) (fun i => hv i.1) (fun i i' => by rw [hcov]; simp [Prod.ext_iff])
  have h1 : ∀ j k, ∑ o, w o * ((acc o / p - 1) * y j k o) = (∑ o, w o * acc o * y j k o) / p := by
    intro j k
    have : ∀ o, w o * ((acc o / p - 1) * y j k o) = w o * acc o * y j k o / p - w o * y j k o := fun o => by ring
    simp only [this]; rw [sum_sub_distrib, hmean, sub_zero, sum_div]
  have h2 : ∑ o, w o * (acc o / p - 1) ^ 2 ≤ 1 / p - 1 := by
    have e : ∀ o, w o * (acc o / p - 1) ^ 2 ≤ w o * acc o / p ^ 2 - 2 * (w o * acc o) / p + w o := by
      intro o
      obtain ⟨a, b, c⟩ := hw o
      have : w o * acc o ^ 2 ≤ w o * acc o := mul_le_mul_of_nonneg_left (by nlinarith) a
      have h : w o * acc o ^ 2 / p ^ 2 ≤ w o * acc o / p ^ 2 := by gcongr
      calc _ = w o * acc o ^ 2 / p ^ 2 - 2 * (w o * acc o) / p + w o := by ring
        _ ≤ _ := by linarith
    refine (sum_le_sum fun o _ => e o).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum, ← hp, hw1]
    field_simp; ring
  simp only [h1] at hb
  rw [Fintype.sum_prod_type] at hb
  simp only [← sum_div] at hb
  set a : Fin T → ℝ := fun j => ∑ k, ((∑ o, w o * acc o * y j k o) / p) ^ 2 with ha
  have hne : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨j, -, hj⟩ := exists_min_image univ a univ_nonempty
  refine ⟨j, ?_⟩
  have ha0 : 0 ≤ a j := sum_nonneg fun k _ => sq_nonneg _
  have hvs : 0 < ∑ i, v i := sum_pos (fun i _ => hv i) univ_nonempty
  have hcs := sq_sum_div_le_sum_sq_div univ (fun _ : Fin T => (1 : ℝ)) (fun i _ => hv i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow] at hcs
  have h3 : a j * ((T : ℝ) ^ 2 / V) ≤ 1 / p - 1 := by
    calc a j * ((T : ℝ) ^ 2 / V) ≤ a j * ∑ i, 1 / v i :=
          mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (by positivity) hvs hV).trans hcs) ha0
      _ = ∑ i, a j / v i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, a i / v i := sum_le_sum fun i _ => div_le_div_of_nonneg_right (hj i (mem_univ i)) (hv i).le
      _ ≤ _ := hb.trans h2
  have hV0 : 0 < V := hvs.trans_le hV
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  change a j ≤ _
  rw [le_div_iff₀ (by positivity)]
  calc a j * (T : ℝ) ^ 2 = V * (a j * ((T : ℝ) ^ 2 / V)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hV0.le

end LowerBounds.Reject

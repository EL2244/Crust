import MoulinTables.Statement.Test
import MoulinCores.Proof.Fit

/-! # Admitted challenges and short shifts -/
noncomputable section
namespace MoulinTables
open Common Common.Negacyclic Finset
open MoulinCores (Chal sideSquares conj_sum)

/-- An admitted value of SampleInBall is fit. -/
theorem fit_sampleInBall (o : Out) (h : Admitted (sampleInBall o)) : Fit (sampleInBall o) :=
  ⟨h, sampleInBall_abs o, sampleInBall_sum o⟩
/-- The filter here is narrower than that of Serac. -/
theorem Fit.cores {c : Chal} (hc : Fit c) : MoulinCores.Fit c := ⟨le_trans hc.1 (by norm_num), hc.2⟩

theorem cross_apply {m : ℕ} (x s : Vec m ℤ) (k : Fin 256) : cross x s k = ∑ l, mul (elt x l) (conj (elt s l)) k := by
  simp only [cross, Finset.sum_apply]
/-- `⟨x, c s⟩ = ⟨c, ∑ x_l s_l*⟩`. -/
theorem dot_cross {m : ℕ} (c : Chal) (x s : Vec m ℤ) : ∑ i, x i * scale c s i = ∑ k, c k * cross x s k := by
  simpa only [cross_apply, Int.cast_id] using dot_scale c x s
theorem square_cross {m : ℕ} (c : Chal) (s : Vec m ℤ) : ∑ i, scale c s i ^ 2 = ∑ k, mul c (conj c) k * cross s s k := by
  simpa only [cross_apply, Int.cast_id] using dot_scale_scale c s
theorem conj_cross {m : ℕ} (s : Vec m ℤ) : conj (cross s s) = cross s s := by
  rw [cross, conj_sum]; exact sum_congr rfl fun l _ => conj_mul_conj _
theorem conj_gram (s : Pair) : conj (gram s) = gram s := by
  funext k
  have a := congrFun (conj_cross s.1) k; have b := congrFun (conj_cross s.2) k
  by_cases h : k = 0 <;> simp only [conj, h, if_true, if_false, gram, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply] at a b ⊢
  linarith
/-- `‖ν₁‖² + 12 ‖ν₂‖² = ⟨c c*, Γ⟩`. -/
theorem square_gram (c : Chal) (s : Pair) :
    ∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 = ∑ k, mul c (conj c) k * gram s k := by
  simp only [shift, square_cross, gram, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, mul_add, sum_add_distrib, mul_sum]
  exact congrArg _ (sum_congr rfl fun k _ => by push_cast; ring)

theorem shifts : Shifts := by
  intro s c h₁ h₂ hk hc
  refine ⟨?_, hc.cores.size_scale_le h₁, hc.cores.size_scale_le h₂⟩
  rw [square_gram, dot_self_conj (conj_mul_conj c) (conj_gram s)]
  have h0 : mul c (conj c) 0 = ∑ i, c i * c i := (dot_eq c c).symm
  have h1 : 0 ≤ mul c (conj c) 0 := h0 ▸ sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : mul c (conj c) 0 ≤ 49 := h0 ▸ hc.cores.square_le
  have h3 : mul c (conj c) 0 * gram s 0 ≤ 49 * 138100 :=
    (mul_le_mul_of_nonneg_left hk.1 h1).trans (mul_le_mul_of_nonneg_right h2 (by norm_num))
  have h4 := sum_mul_sq_le_sq_mul_sq (univ.filter fun i : Fin 256 => 1 ≤ i.val ∧ i.val ≤ 127) (mul c (conj c)) (gram s)
  have h5 : sideSquares (mul c (conj c)) * sideSquares (gram s) ≤ 1250 * 1912958658 :=
    mul_le_mul hc.1 hk.2 (sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have h6 := h4.trans h5
  generalize ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, mul c (conj c) i * gram s i = y at h6 ⊢
  have h7 : y ≤ 1546350 := by nlinarith
  omega

end MoulinTables

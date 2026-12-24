import MoulinCores.Statement.Test
import Common.Tools.Challenge

/-! # Admitted challenges, short shifts and the arc -/
noncomputable section
namespace MoulinCores
open Common Common.Negacyclic Finset

/-- An admitted value of SampleInBall is fit. -/
theorem fit_sampleInBall (o : Out) (h : Admitted (sampleInBall o)) : Fit (sampleInBall o) :=
  ⟨h, sampleInBall_abs o, sampleInBall_sum o⟩

theorem Fit.abs_scale_le {c : Chal} (hc : Fit c) {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 4) (i) : |scale c s i| ≤ 196 := by
  have h4 (j) : |s j| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 hs j
  have := Common.abs_scale_le c s 4 h4 i
  have := hc.2.2
  omega

theorem Fit.size_scale_le {c : Chal} (hc : Fit c) {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 4) : size (scale c s) ≤ 196 :=
  size_le_iff_abs.2 fun i => by exact_mod_cast hc.abs_scale_le hs i

theorem Fit.square_le {c : Chal} (hc : Fit c) : ∑ i, c i * c i ≤ 49 := by
  refine le_trans (sum_le_sum fun i _ => ?_) hc.2.2
  have h := hc.2.1 i
  have : c i = -1 ∨ c i = 0 ∨ c i = 1 := by rw [abs_le] at h; omega
  rcases this with e | e | e <;> simp [e]

theorem cross_apply (x s : Vec 5 ℤ) (k : Fin 256) : cross x s k = ∑ l, mul (elt x l) (conj (elt s l)) k := by
  simp only [cross, Finset.sum_apply]

/-- `⟨x, c s⟩ = ⟨c, u⟩`. -/
theorem dot_cross (c : Chal) (x s : Vec 5 ℤ) : ∑ i, x i * scale c s i = ∑ k, c k * cross x s k := by
  simpa only [cross_apply, Int.cast_id] using dot_scale c x s

/-- `‖c s‖² = ⟨c c*, Γ⟩`. -/
theorem square_cross (c : Chal) (s : Vec 5 ℤ) : ∑ i, scale c s i ^ 2 = ∑ k, mul c (conj c) k * cross s s k := by
  simpa only [cross_apply, Int.cast_id] using dot_scale_scale c s

theorem conj_sum {ι : Type} (t : Finset ι) (a : ι → Fin 256 → ℤ) : conj (∑ l ∈ t, a l) = ∑ l ∈ t, conj (a l) := by
  funext m
  by_cases h : m = 0 <;> simp [conj, h, Finset.sum_apply]

theorem conj_cross (s : Vec 5 ℤ) : conj (cross s s) = cross s s := by
  rw [cross, conj_sum]; exact sum_congr rfl fun l _ => conj_mul_conj _

theorem shifts : Shifts := by
  intro s c hs hk hc
  refine ⟨?_, hc.size_scale_le hs⟩
  rw [square_cross, dot_self_conj (conj_mul_conj c) (conj_cross s)]
  have h0 : mul c (conj c) 0 = ∑ i, c i * c i := (dot_eq c c).symm
  have h1 : 0 ≤ mul c (conj c) 0 := h0 ▸ sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : mul c (conj c) 0 ≤ 49 := h0 ▸ hc.square_le
  have h3 : mul c (conj c) 0 * cross s s 0 ≤ 49 * 9125 :=
    (mul_le_mul_of_nonneg_left hk.1 h1).trans (mul_le_mul_of_nonneg_right h2 (by norm_num))
  have h4 := sum_mul_sq_le_sq_mul_sq (univ.filter fun i : Fin 256 => 1 ≤ i.val ∧ i.val ≤ 127) (mul c (conj c)) (cross s s)
  have h5 : sideSquares (mul c (conj c)) * sideSquares (cross s s) ≤ 1700 * 10212485 :=
    mul_le_mul hc.1 hk.2 (sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have h6 := h4.trans h5
  generalize ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, mul c (conj c) i * cross s s i = y at h6 ⊢
  have h7 : y ≤ 131762 := by nlinarith
  omega

theorem arc : Arc := by
  rintro X n ⟨m, hm⟩
  have hq : ((q : ℤ) : ZMod 16) = 1 := by decide
  have e : ((X - n : ℤ) : ZMod 16) = m := by rw [hm, Int.cast_mul, hq, one_mul]
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num), ← e]
  push_cast; rfl

end MoulinCores

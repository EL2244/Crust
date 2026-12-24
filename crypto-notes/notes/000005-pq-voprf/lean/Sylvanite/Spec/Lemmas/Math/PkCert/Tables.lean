import Sylvanite.Spec.Math.PkCert.Tables
/-!
For N dividing 512, `cosOk` implies `CosTable`; `ttOk` gives a table bounding 2^20 times squared embedding norms;
`dot_spec` bounds dot-product approximation error.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
open scoped Real

theorem cosTable_of_cosOk {N κ : ℕ} {T : ℕ → ℤ} (hN : N ∣ 512) (h : cosOk N κ T = true) :
    CosTable N κ T := by
  intro u hu
  have h1 := List.all_eq_true.1 h u (List.mem_range.2 hu)
  rw [decide_eq_true_eq] at h1
  have h2 : 2 * (|(sc : ℝ) * T u - 2 ^ κ * cosFix (512 / N * u)| + 2 ^ κ * 7 ^ 10) ≤ sc := by
    exact_mod_cast h1
  have h3 := cosFix_spec (512 / N * u)
  rw [c2_mul hN] at h3
  have hs : (0 : ℝ) < sc := by norm_num [sc]
  have hκ : (0 : ℝ) < 2 ^ κ := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
  rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ] at h4
  refine le_of_mul_le_mul_left ?_ hs
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
  have := abs_add_le ((sc : ℝ) * T u - 2 ^ κ * cosFix (512 / N * u))
    (2 ^ κ * (cosFix (512 / N * u) - sc * (2 * Real.cos (π * u / N))))
  rw [show (sc : ℝ) * (T u - 2 ^ (κ + 1) * Real.cos (π * u / N)) =
    (sc * T u - 2 ^ κ * cosFix (512 / N * u)) +
      2 ^ κ * (cosFix (512 / N * u) - sc * (2 * Real.cos (π * u / N))) by ring]
  linarith

theorem dot_spec {f : ℕ → ℤ} {F : ℕ → ℝ} {E : ℝ} (h : ∀ i, |f i - F i| ≤ E) (j : ℕ) (l : List ℤ) :
    |(dot f j l : ℝ) - ∑ i ∈ range l.length, l.getD i 0 * F (j + i)| ≤ l1 l * E := by
  induction l generalizing j with
  | nil => simp [dot, l1]
  | cons c l ih =>
    have h1 := ih (j + 1)
    have h2 : |(c : ℝ) * (f j - F j)| ≤ |(c : ℝ)| * E := by rw [abs_mul]; gcongr; exact h j
    have e : ((if c = 0 then 0 else c * f j : ℤ) : ℝ) = c * f j := by split_ifs with h <;> simp [*]
    rw [dot, l1, List.length_cons, sum_range_succ', Int.cast_add, e]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, Int.cast_add, Int.cast_abs]
    simp only [add_assoc, add_comm 1] at h1
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add h2 h1).trans_eq ?_))
    · congr 1; ring
    · ring

theorem norm_emb_le_of_ttOk {d : ℕ} [NeZero d] (hd : d ∣ 512) {tl : List ℤ} {tt : ℕ → ℤ}
    (hl : tl.length = d) (h : ttOk tl tt = true) (t : Neg ℤ d)
    (ht : ∀ i : Fin d, coeff t i = tl.getD i 0) {k : ℕ} (hk : k < d) :
    2 ^ 20 * ‖emb _ (root_pow k) t‖ ^ 2 ≤ tt k := by
  have h0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 := List.all_eq_true.1 h k (List.mem_range.2 (hl ▸ hk))
  rw [decide_eq_true_eq, hl] at h1
  have hs : (0 : ℝ) < sc := by norm_num [sc]
  have e : emb _ (root_pow k) t = ∑ i ∈ range d, ((tl.getD i 0 : ℝ) : ℂ) * root d k ^ i := by
    rw [evalAt_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => ((tl.getD i 0 : ℝ) : ℂ) * root d k ^ i)]
    exact sum_congr rfl fun i _ => by simp [ht]
  have hre := dot_spec (fun j => cosFix_spec (512 / d * (j * (2 * k + 1)))) 0 tl
  have him := dot_spec (fun j => cosFix_spec (512 / d * (j * (2 * k + 1)) + 768)) 0 tl
  have es : ∀ u : ℕ, π * ((512 / d * u : ℕ) : ℝ) / 512 = π * u / d := fun u => by
    rw [Nat.cast_mul, Nat.cast_div hd h0]; push_cast; field_simp
  simp only [c2_mul hd, c2_sin, es, zero_add, hl] at hre him
  have ere : ∑ i ∈ range d, (tl.getD i 0 : ℝ) * (sc * (2 * Real.cos (π * (i * (2 * k + 1) : ℕ) / d)))
      = 2 * sc * (emb _ (root_pow k) t).re := by
    rw [e, Complex.re_sum, mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [Complex.re_ofReal_mul, root_pow_eq, Complex.exp_ofReal_mul_I_re]; ring
  have eim : ∑ i ∈ range d, (tl.getD i 0 : ℝ) * (sc * (2 * Real.sin (π * (i * (2 * k + 1) : ℕ) / d)))
      = 2 * sc * (emb _ (root_pow k) t).im := by
    rw [e, Complex.im_sum, mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [Complex.im_ofReal_mul, root_pow_eq, Complex.exp_ofReal_mul_I_im]; ring
  rw [ere] at hre
  rw [eim] at him
  set a := dot (fun j => cosFix (512 / d * (j * (2 * k + 1)))) 0 tl
  set b := dot (fun j => cosFix (512 / d * (j * (2 * k + 1)) + 768)) 0 tl
  have h2 : (2 : ℝ) ^ 20 * ((|(a : ℝ)| + l1 tl * 7 ^ 10) ^ 2 + (|(b : ℝ)| + l1 tl * 7 ^ 10) ^ 2)
      ≤ 4 * sc ^ 2 * tt k := by exact_mod_cast h1
  have sq : ∀ {a x E : ℝ}, |a - x| ≤ E → x ^ 2 ≤ (|a| + E) ^ 2 := fun {a x E} h => by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub x a, abs_sub_comm x a]) 2
  have h3 := sq hre
  have h4 := sq him
  rw [Complex.sq_norm, Complex.normSq_apply]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * sc ^ 2)
  nlinarith

end Sylvanite.Math.PkCert

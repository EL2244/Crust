import Common.Regularity.Proof.WindowsRuns
/-! # Sums over an ideal with real exponents

The power sums of an envelope are taken at real exponents. Each of the 256 cyclic runs of |J| coefficients determines an
element of the ideal, so exponents on the places of a run that sum to 256 bound the sum over the ideal by a product of
power sums, as with whole exponents. Exponents on a grid of quarters fit the number of slots more closely than whole ones. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- The sum of the r-th powers of an envelope, for a real exponent r. -/
def powerR (psi : Fq → ℝ) (r : ℝ) : ℝ := ∑ x, psi x ^ r

theorem powerR_nonneg {psi : Fq → ℝ} (h : ∀ x, 0 ≤ psi x) (r : ℝ) : 0 ≤ powerR psi r :=
  sum_nonneg fun x _ => Real.rpow_nonneg (h x) r

/-- At a whole exponent the power sum is the usual one. -/
theorem powerR_natCast (psi : Fq → ℝ) (m : ℕ) : powerR psi m = power psi m := by
  simp only [powerR, power, Real.rpow_natCast]

theorem prod_runs_real {s : ℕ} (h : s ≤ 256) (f : Fin 256 → ℝ) (hf : ∀ n, 0 ≤ f n) (e : Fin s → ℝ)
    (e0 : ∀ p, 0 ≤ e p) (he : ∑ p, e p = 256) : (∏ n, f n) ^ 256 = ∏ r, ∏ p, f (along h r p) ^ e p := by
  rw [prod_comm]
  have each (p : Fin s) : ∏ r, f (along h r p) ^ e p = (∏ n, f n) ^ e p := by
    rw [Real.finsetProd_rpow univ (fun r => f (along h r p)) fun r _ => hf _]
    exact congrArg (· ^ e p) (Equiv.prod_comp (Equiv.addLeft (Fin.castLE h p)) f)
  rw [prod_congr rfl fun p _ => each p, ← Real.rpow_sum_of_nonneg (prod_nonneg fun n _ => hf n) fun p _ => e0 p, he]
  exact (Real.rpow_natCast _ 256).symm

/-- Exponents that are at least 0 and sum to 256, one for each place of a run of |J| coefficients. -/
theorem runsReal_of_nonneg {psi : Fq → ℝ} (hs : ∀ x, 0 ≤ psi x) (J : Finset (Fin 256)) (e : Fin #J → ℝ)
    (e0 : ∀ p, 0 ≤ e p) (he : ∑ p, e p = 256) : total psi J ≤ ∏ p, powerR psi (e p) := by
  have h : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
  calc total psi J ≤ ∑ x ∈ ideal J, (256 : ℝ)⁻¹ * ∑ r, ∏ p, psi (x (along h r p)) ^ e p :=
        sum_le_sum fun x _ => le_mean (prod_nonneg fun _ _ => hs _) _
          (fun _ => prod_nonneg fun _ _ => Real.rpow_nonneg (hs _) _)
          (prod_runs_real h (fun n => psi (x n)) (fun _ => hs _) e e0 he)
    _ = (256 : ℝ)⁻¹ * ∑ r, ∑ x ∈ ideal J, ∏ p, psi (x (along h r p)) ^ e p := by rw [← mul_sum, sum_comm]
    _ ≤ (256 : ℝ)⁻¹ * ∑ _r : Fin 256, ∏ p, powerR psi (e p) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by positivity)
        exact sum_le_prod _ (run_injOn h r) (φ := fun p z => psi z ^ e p) fun p z => Real.rpow_nonneg (hs z) _
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by norm_num)]

theorem runsReal {psi : Fq → ℝ} (hs : Shape psi) (J : Finset (Fin 256)) (e : Fin #J → ℝ) (e0 : ∀ p, 0 ≤ e p)
    (he : ∑ p, e p = 256) : total psi J ≤ ∏ p, powerR psi (e p) :=
  runsReal_of_nonneg (fun x => (hs.2 x).1) J e e0 he

/-- Two exponents r and r', on a and b places of the run. -/
theorem total_le_two_real {psi : Fq → ℝ} (hs : ∀ x, 0 ≤ psi x) (J : Finset (Fin 256)) {r r' : ℝ} (r0 : 0 ≤ r)
    (r0' : 0 ≤ r') {a b : ℕ} (hab : a + b = #J) (h : a * r + b * r' = 256) :
    total psi J ≤ powerR psi r ^ a * powerR psi r' ^ b := by
  have c : #{p : Fin #J | p.val < a} = a := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have c' : #{p : Fin #J | ¬ p.val < a} = b := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin #J))) fun p => p.val < a
    rw [c, card_univ, Fintype.card_fin] at this
    omega
  refine (runsReal_of_nonneg hs J (fun p => if p.val < a then r else r') (fun p => by split_ifs <;> assumption)
    ?_).trans_eq ?_
  · rw [sum_ite, sum_const, sum_const, c, c', nsmul_eq_mul, nsmul_eq_mul, h]
  · simp only [apply_ite (powerR psi)]
    rw [prod_ite, prod_const, prod_const, c, c']

/-- The grid of exponents j/d and (j+1)/d, for s = |J| with j s ≤ 256 d ≤ (j+1) s. -/
theorem total_le_grid {psi : Fq → ℝ} (hs : ∀ x, 0 ≤ psi x) (J : Finset (Fin 256)) {d j : ℕ} (d0 : 0 < d)
    (h1 : j * #J ≤ 256 * d) (h2 : 256 * d ≤ (j + 1) * #J) :
    total psi J ≤ powerR psi (j / d) ^ ((j + 1) * #J - 256 * d) * powerR psi ((j + 1 : ℕ) / d) ^ (256 * d - j * #J) := by
  have dd : (0 : ℝ) < d := by exact_mod_cast d0
  refine total_le_two_real hs J (by positivity) (by positivity) (by rw [add_mul] at h2 ⊢; omega) ?_
  have e1 : (((j + 1) * #J - 256 * d : ℕ) : ℝ) = (j + 1) * #J - 256 * d := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have e2 : ((256 * d - j * #J : ℕ) : ℝ) = 256 * d - j * #J := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, e2]
  push_cast
  field_simp
  ring

end Nunatak.Band.Mean

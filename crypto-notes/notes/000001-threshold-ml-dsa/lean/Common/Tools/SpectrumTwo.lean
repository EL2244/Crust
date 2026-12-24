import Common.Tools.SpectrumTail

/-! # The tail from two bounds on the generating function

A sharp bound holds where the exponents have a nonnegative sum, and a weaker one holds for all exponents. In the product of a
mixture the terms with a negative sum carry little weight, which the factor `e^(-θ l)` for each exponent `l` shows. -/
namespace Common.Spectrum
open Finset Real Function
open scoped ENNReal
variable {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C C' : ℝ≥0∞}

/-- `Mgf`, for exponents with a nonnegative sum. -/
def MgfUp (P : PMF X) (s : X → Fin 128 → ℝ) (a b μ : ℝ) (C : ℝ≥0∞) : Prop := ∀ l : Fin 128 → ℝ,
  (∀ j, -μ ≤ l j ∧ l j * a < 1 ∧ l j * b < 1) → 0 ≤ ∑ j, l j →
  mean P (fun x => .ofReal (exp (∑ j, l j * s x j))) ≤ C * .ofReal (∏ j, gen a b (l j))

/-- The mixture with each weight times an upper bound on `e^(-θ l)`. -/
def Mix.damp (h : Mix) (θ : ℚ) : Mix := h.map fun p => (p.1 * (unit / expLo (θ * p.2)), p.2)

theorem MgfUp.mixes {a b a' b' μ θ : ℚ} (h1 : MgfUp P s a b μ C) (h2 : Mgf P s a' b' μ C') {m : Mix} (fit : m.fits a b μ = true)
    (fit' : m.fits a' b' μ = true) (θ0 : 0 ≤ θ) (pos : ∀ p ∈ m, 0 < expLo (θ * p.2)) :
    mean P (fun x => .ofReal (∏ j, m.at (s x j))) ≤
      C * .ofReal ((m.mass a b : ℝ) ^ 128) + C' * .ofReal (((m.damp θ).mass a' b' : ℝ) ^ 128) := by
  classical
  have f := Mix.fits_at fit
  have f' := Mix.fits_at fit'
  set d : Fin m.length → ℝ := fun k => unit / expLo (θ * m[k.1].2)
  have e2 : ((m.damp θ).mass a' b' : ℝ) = ∑ k : Fin m.length, m[k.1].1 * (d k * gen a' b' m[k.1].2) := by
    rw [Fin.sum_univ_fun_getElem m fun p => (p.1 : ℝ) * (unit / expLo (θ * p.2) * gen a' b' p.2), Mix.mass, Mix.damp,
      Rat.cast_list_sum, List.map_map, List.map_map]
    congr 2; funext p; simp [gen, mul_assoc]
  have d0 : ∀ k, 0 ≤ d k := fun k => by positivity
  have d1 : ∀ k, exp (-(θ * m[k.1].2)) ≤ d k := fun k => by
    have := expLo_le (θ * m[k.1].2)
    rw [le_div_iff₀ (by exact_mod_cast pos _ (List.getElem_mem k.2)), exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact_mod_cast this
  have p0 : ∀ κ : Fin 128 → Fin m.length, 0 ≤ ∏ j, (m[(κ j).1].1 : ℝ) := fun κ => prod_nonneg fun j _ => (f _).1
  have pw (x : ℝ) : x ^ 128 = ∏ _j : Fin 128, x := by simp
  simp only [Mix.mass_eq m, e2, pw, Mix.at, ← Fin.sum_univ_fun_getElem, Fintype.prod_sum, prod_mul_distrib, ← exp_sum]
  have g0 : ∀ κ : Fin 128 → Fin m.length, 0 ≤ ∏ j, gen a' b' m[(κ j).1].2 := fun κ => prod_nonneg fun j _ => gen_nonneg (f' _).2.2.1
  rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => mul_nonneg (p0 κ) (prod_nonneg fun j _ => gen_nonneg (f _).2.2.1),
    ENNReal.ofReal_sum_of_nonneg fun κ _ => mul_nonneg (p0 κ) (mul_nonneg (prod_nonneg fun j _ => d0 _) (g0 κ)), mul_sum, mul_sum,
    ← sum_add_distrib]
  simp only [fun x => ENNReal.ofReal_sum_of_nonneg (s := univ) fun (κ : Fin 128 → Fin m.length) _ =>
    mul_nonneg (p0 κ) (exp_pos (∑ j, (m[(κ j).1].2 : ℝ) * s x j)).le]
  rw [mean_sum]
  refine sum_le_sum fun κ _ => ?_
  simp only [ENNReal.ofReal_mul (p0 κ)]
  rw [mean_mul, mul_left_comm C, mul_left_comm C', ← mul_add]
  refine mul_le_mul_right ?_ _
  rcases le_total 0 (∑ j, (m[(κ j).1].2 : ℝ)) with up | down
  · exact le_add_right (h1 _ (fun j => (f _).2) up)
  · refine le_add_left ((h2 _ fun j => (f' _).2).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (g0 κ) ?_)) _))
    refine le_trans ?_ (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => d1 (κ j))
    rw [← exp_sum, one_le_exp_iff, sum_neg_distrib, ← mul_sum, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast θ0) down

/-- The check for one shell and one exponential past it, with the second terms `a'` and `b'`. -/
def Plan.checkTwo (p : Plan) (S : Shell) (last : ℚ × ℚ) (a' b' θ M' ε ε' : ℚ) : Bool :=
  p.inner S && Plan.later { p with μ := 0 } last S.hi [] && S.all.fits a' b' p.μ &&
    decide (0 ≤ p.μ ∧ 0 ≤ θ ∧ (∀ x ∈ S.all, 0 < expLo (θ * x.2)) ∧ (S.all.damp θ).mass a' b' ≤ M' ∧ 0 ≤ (S.all.damp θ).mass a' b' ∧
      S.M ^ 128 + p.beyond last [] ≤ ε ∧ M' ^ 128 ≤ ε')

theorem Plan.tail_two {p : Plan} {S : Shell} {last : ℚ × ℚ} {a' b' θ M' ε ε' : ℚ} (h1 : MgfUp P s p.a p.b p.μ C)
    (h2 : Mgf P s a' b' p.μ C') (s0 : ∀ x ∈ P.support, ∀ j, 0 ≤ s x j) (hc : p.checkTwo S last a' b' θ M' ε ε' = true) :
    mean P (fun x => ind (p.q < stat p.τ p.A fun j => max (s x j) p.f)) ≤ C * .ofReal ε + C' * .ofReal ε' := by
  simp only [Plan.checkTwo, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hi, hl⟩, fit'⟩, μ0, θ0, pos, hM', m0', hε, hε'⟩ := hc
  obtain ⟨-, fit, hM, under, one⟩ := Plan.inner_sound hi
  have μ0 : (0 : ℝ) ≤ p.μ := by exact_mod_cast μ0
  obtain ⟨ih, b0⟩ := Plan.later_sound (p := { p with μ := 0 }) (C := C) (fun l hl => h1 l
    (fun j => ⟨by have := (hl j).1; simp at this; linarith, (hl j).2⟩) (sum_nonneg fun j _ => by simpa using (hl j).1)) s0 last [] S.hi hl
  have m0 := Mix.mass_nonneg fit
  have hM : (S.all.mass p.a p.b : ℝ) ≤ S.M := by exact_mod_cast hM
  have k := (h1.mixes h2 fit fit' θ0 pos).trans (add_le_add
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ m0 hM 128)) C) (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (show _ ≤ (ε' : ℝ) by exact_mod_cast (pow_le_pow_left₀ m0' hM' 128).trans hε')) C'))
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hε)) C) _)
  rw [Rat.cast_add, Rat.cast_pow, ENNReal.ofReal_add (by have := m0.trans hM; positivity) (by exact_mod_cast b0), mul_add, add_right_comm]
  refine le_trans ?_ (add_le_add k ih)
  rw [← mean_add]
  refine mean_mono _ fun x hx => ?_
  by_cases below : ∀ j, s x j ≤ S.hi
  · refine le_add_right ?_
    unfold ind; split_ifs with e
    · exact ENNReal.one_le_ofReal.2 ((one _ e).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => under _ (s0 x hx j) (below j)))
    · exact zero_le
  · obtain ⟨j, hj⟩ := not_forall.1 below
    exact le_add_left (ind_mono fun e => ⟨e, j, (not_le.1 hj).le⟩)
end Common.Spectrum

import MomentMatching.Proof.Theta
/-! # Smoothing by Poisson summation -/

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)
lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
@[simp] lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_sum (x : ι → ℝ) : ee (∑ i, x i) = ∏ i, ee (x i) := by
  unfold ee; rw [← Complex.exp_sum]; congr 1; push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma ee_int_mul (n : ℤ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  unfold ee; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma ee_eq_one_iff (x : ℝ) : ee x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h2 : (((2 * π * x : ℝ) : ℂ)) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [h]; push_cast; ring
    exact mul_left_cancel₀ hp (Complex.ofReal_injective h2)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩
lemma ee_int (n : ℤ) : ee n = 1 := (ee_eq_one_iff _).2 ⟨n, rfl⟩
noncomputable def gh (s y : ℝ) : ℝ := rexp (-2 * π ^ 2 * s ^ 2 * y ^ 2)
lemma gh_pos (s y : ℝ) : 0 < gh s y := Real.exp_pos _

lemma summable_rho' {s : ℝ} (hs : 0 < s) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  by_contra h
  have := theta_pos hs u
  unfold theta at this
  rw [tsum_eq_zero_of_not_summable h] at this
  exact lt_irrefl _ this

lemma summable_gh {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Summable fun n : ℤ => gh s ((n : ℝ) + ξ) := by
  have ht : 0 < 1 / (2 * π * s) := by positivity
  refine (summable_rho' ht (-ξ)).congr fun n => ?_
  unfold rho gh
  congr 1
  have := Real.pi_pos
  field_simp
  ring

lemma poisson1 {s : ℝ} (hs : 0 < s) (u ξ : ℝ) :
    ∑' j : ℤ, (phi1 s ((j : ℝ) - u) : ℂ) * ee (j * ξ) =
      ∑' n : ℤ, (gh s ((n : ℝ) + ξ) : ℂ) * ee (u * ((n : ℝ) + ξ)) := by
  have ha : 0 < 2 * π * s ^ 2 := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((2 * π * s ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact ha) (Complex.I * u - ((2 * π * s ^ 2 * ξ : ℝ) : ℂ))
  have hsq : ((2 * π * s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) := by
    have : (2 * π * s ^ 2) ^ (1 / 2 : ℝ) = s * √(2 * π) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]; ring
    rw [← this, Complex.ofReal_cpow ha.le]; norm_num
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set c : ℂ := Complex.exp (-(2 * π ^ 2 * s ^ 2 * ξ ^ 2) + 2 * π * u * ξ * Complex.I) with hc
  rw [hsq] at h
  have h' := congrArg (fun t => c * t) h
  rw [← tsum_mul_left, ← mul_assoc, ← tsum_mul_left] at h'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc _ = _ := tsum_congr fun j => ?_
    _ = _ := h'.symm
    _ = _ := tsum_congr fun n => ?_
  · unfold phi1 rho ee
    rw [Complex.ofReal_div, Complex.ofReal_exp, hc, mul_right_comm (Complex.exp _),
      ← Complex.exp_add, div_mul_eq_mul_div, ← Complex.exp_add, mul_one_div]
    congr 2
    push_cast
    field_simp
    ring_nf
    rw [hI]
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    simp only [h4, h3]
    ring
  · unfold gh ee
    rw [Complex.ofReal_exp, hc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma pi_count : (Measure.pi fun _ : ι => (Measure.count : Measure ℤ)) = Measure.count := by
  refine Measure.ext_of_singleton fun z => ?_
  simp [Measure.pi_singleton]

lemma tsum_pi_prod (f : ι → ℤ → ℂ) (hf : ∀ i, Summable fun j => ‖f i j‖) :
    (Summable fun z : ι → ℤ => ‖∏ i, f i (z i)‖) ∧
      ∑' z : ι → ℤ, ∏ i, f i (z i) = ∏ i, ∑' j, f i j := by
  have hi : ∀ i, Integrable (f i) Measure.count := fun i => integrable_count_iff.2 (hf i)
  have hp : Integrable (fun z : ι → ℤ => ∏ i, f i (z i)) Measure.count := by
    rw [← pi_count]; exact Integrable.fintype_prod hi
  refine ⟨integrable_count_iff.1 hp, ?_⟩
  have h := integral_fintype_prod_eq_prod (μ := fun _ : ι => (Measure.count : Measure ℤ)) f
  rw [pi_count, integral_countable hp] at h
  simp only [integral_countable (hi _)] at h
  simpa [measureReal_def] using h
noncomputable def ghat (s ξ : ι → ℝ) : ℝ := rexp (-2 * π ^ 2 * ∑ i, s i ^ 2 * ξ i ^ 2)

lemma ghat_eq (s ξ : ι → ℝ) : ghat s ξ = ∏ i, gh (s i) (ξ i) := by
  unfold ghat gh
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring
lemma ghat_pos (s ξ : ι → ℝ) : 0 < ghat s ξ := Real.exp_pos _
@[simp] lemma ghat_zero (s : ι → ℝ) : ghat s 0 = 1 := by simp [ghat]

lemma summable_phi {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) :
    Summable fun z : ι → ℤ => phi s (fun i => z i - u i) := by
  have h := (tsum_pi_prod (fun i j => (phi1 (s i) ((j : ℝ) - u i) : ℂ)) fun i => by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (phi1_pos (hs i) _)]
    exact (summable_rho' (hs i) (u i)).div_const _).1
  refine h.congr fun z => ?_
  rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (phi_pos hs _)

lemma summable_ghat {s : ι → ℝ} (hs : ∀ i, 0 < s i) (ξ : ι → ℝ) :
    Summable fun k : ι → ℤ => ghat s (fun i => k i + ξ i) := by
  have h := (tsum_pi_prod (fun i n => (gh (s i) ((n : ℝ) + ξ i) : ℂ)) fun i => by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gh_pos _ _)]
    exact summable_gh (hs i) (ξ i)).1
  refine h.congr fun k => ?_
  rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, ← ghat_eq s fun i => k i + ξ i]
  exact abs_of_pos (ghat_pos _ _)

theorem poisson_pi {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u ξ : ι → ℝ) :
    ∑' z : ι → ℤ, (phi s (fun i => z i - u i) : ℂ) * ee (∑ i, z i * ξ i) =
      ∑' k : ι → ℤ, (ghat s (fun i => k i + ξ i) : ℂ) * ee (∑ i, u i * (k i + ξ i)) := by
  have h1 := (tsum_pi_prod (fun i j => (phi1 (s i) ((j : ℝ) - u i) : ℂ) * ee (j * ξ i)) fun i => by
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (phi1_pos (hs i) _)]
    exact (summable_rho' (hs i) (u i)).div_const _).2
  have h2 := (tsum_pi_prod
    (fun i n => (gh (s i) ((n : ℝ) + ξ i) : ℂ) * ee (u i * ((n : ℝ) + ξ i))) fun i => by
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (gh_pos _ _)]
    exact summable_gh (hs i) (ξ i)).2
  simp only [poisson1 (hs _)] at h1
  rw [← h2] at h1
  simp only [Finset.prod_mul_distrib] at h1
  simp only [ee_sum, ghat_eq, phi, Complex.ofReal_prod]
  exact h1

end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [Fintype G]

def dualLat (Abar : (ι → ℤ) →+ G) : Set (ι → ℝ) :=
  {ξ | ∀ x, Abar x = 0 → ∃ n : ℤ, ∑ i, (x i : ℝ) * ξ i = n}

noncomputable def eps (Abar : (ι → ℤ) →+ G) (s : ι → ℝ) : ℝ≥0∞ :=
  ∑' ξ : {ξ : ι → ℝ // ξ ∈ dualLat Abar ∧ ξ ≠ 0}, ENNReal.ofReal (ghat s ξ)

noncomputable def xi (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (i : ι) : ℝ :=
  Complex.arg (χ (Abar (Pi.single i 1))) / (2 * π)

lemma ee_xi (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (i : ι) :
    ee (xi Abar χ i) = χ (Abar (Pi.single i 1)) := by
  have h := Complex.norm_mul_exp_arg_mul_I (χ (Abar (Pi.single i 1)))
  rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h
  rw [← h]; unfold ee xi
  congr 3
  have := Real.pi_pos
  field_simp

lemma addChar_sum (χ : AddChar G ℂ) (t : Finset ι) (g : ι → G) :
    χ (∑ i ∈ t, g i) = ∏ i ∈ t, χ (g i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma chi_eq (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (z : ι → ℤ) :
    χ (Abar z) = ee (∑ i, z i * xi Abar χ i) := by
  have hz : z = ∑ i, z i • (Pi.single i 1 : ι → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum, addChar_sum]
  rw [ee_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, AddChar.map_zsmul_eq_zpow, ee_int_mul, ee_xi]
lemma xi_zero (Abar : (ι → ℤ) →+ G) (i : ι) : xi Abar 0 i = 0 := by simp [xi]

noncomputable def toDual (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) : ι → ℝ :=
  fun i => t.2 i + xi Abar t.1 i

lemma ee_toDual (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) (z : ι → ℤ) :
    ee (∑ i, z i * toDual Abar t i) = t.1 (Abar z) := by
  have : ∑ i, (z i : ℝ) * toDual Abar t i =
      ((∑ i, z i * t.2 i : ℤ) : ℝ) + ∑ i, z i * xi Abar t.1 i := by
    unfold toDual; push_cast
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ee_add, ee_int, one_mul, chi_eq]

lemma toDual_mem (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) :
    toDual Abar t ∈ dualLat Abar := fun x hx => by
  rw [← ee_eq_one_iff, ee_toDual, hx, AddChar.map_zero_eq_one]

lemma toDual_zero (Abar : (ι → ℤ) →+ G) : toDual Abar (0, 0) = 0 := by
  ext i; simp [toDual, xi_zero]

lemma toDual_injective {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) :
    Function.Injective (toDual Abar) := by
  rintro ⟨χ, k⟩ ⟨χ', k'⟩ h
  have hχ : χ = χ' := by
    ext g
    obtain ⟨z, rfl⟩ := hA g
    have h1 := ee_toDual Abar (χ, k) z
    rw [h, ee_toDual] at h1
    exact h1.symm
  subst hχ
  congr 1
  ext i
  have := congrFun h i
  simp only [toDual, add_left_inj] at this
  exact_mod_cast this

lemma toDual_surj {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {ξ : ι → ℝ}
    (hξ : ξ ∈ dualLat Abar) : ∃ t, toDual Abar t = ξ := by
  have key : ∀ x y : ι → ℤ, Abar x = Abar y → ee (∑ i, x i * ξ i) = ee (∑ i, y i * ξ i) := by
    intro x y h
    obtain ⟨n, hn⟩ := hξ (x - y) (by rw [map_sub, h, sub_self])
    have : ∑ i, (x i : ℝ) * ξ i = n + ∑ i, (y i : ℝ) * ξ i := by
      rw [← hn, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; push_cast; ring
    rw [this, ee_add, ee_int, one_mul]
  let σ := Function.surjInv hA
  have hσ : ∀ g, Abar (σ g) = g := Function.surjInv_eq hA
  let χ : AddChar G ℂ :=
    { toFun := fun g => ee (∑ i, σ g i * ξ i)
      map_zero_eq_one' := by
        rw [key (σ 0) 0 (by rw [hσ, map_zero])]; simp
      map_add_eq_mul' := fun g g' => by
        rw [key (σ (g + g')) (σ g + σ g') (by rw [map_add, hσ, hσ, hσ]), ← ee_add,
          ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; push_cast; ring }
  have hi : ∀ i, ∃ n : ℤ, ξ i - xi Abar χ i = n := by
    intro i
    rw [← ee_eq_one_iff]
    have h1 : ee (xi Abar χ i) = ee (ξ i) := by
      rw [ee_xi]
      change ee (∑ j, σ (Abar (Pi.single i 1)) j * ξ j) = _
      rw [key _ (Pi.single i 1) (hσ _)]
      congr 1
      simp [Pi.single_apply]
    have h2 := ee_add (ξ i - xi Abar χ i) (xi Abar χ i)
    rw [sub_add_cancel, h1] at h2
    have h3 : ee (ξ i) ≠ 0 := by rw [← norm_ne_zero_iff, norm_ee]; exact one_ne_zero
    exact (mul_right_cancel₀ h3 (by rw [← h2, one_mul])).symm
  choose k hk using hi
  exact ⟨(χ, k), by ext i; simp only [toDual]; rw [← hk]; ring⟩

lemma eps_eq_indicator (Abar : (ι → ℤ) →+ G) (s : ι → ℝ) :
    eps Abar s = ∑' ξ : ι → ℝ, Set.indicator {ξ | ξ ∈ dualLat Abar ∧ ξ ≠ 0}
      (fun ξ => ENNReal.ofReal (ghat s ξ)) ξ :=
  tsum_subtype {ξ | ξ ∈ dualLat Abar ∧ ξ ≠ 0} (fun ξ => ENNReal.ofReal (ghat s ξ))

theorem eps_eq_chars {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) (s : ι → ℝ) :
    eps Abar s = ∑' t : AddChar G ℂ × (ι → ℤ),
      if t = (0, 0) then 0 else ENNReal.ofReal (ghat s (toDual Abar t)) := by
  rw [eps_eq_indicator, ← (toDual_injective hA).tsum_eq]
  · refine tsum_congr fun t => ?_
    by_cases ht : t = (0, 0)
    · rw [if_pos ht, ht, toDual_zero, Set.indicator_of_notMem (by simp)]
    · rw [if_neg ht, Set.indicator_of_mem]
      exact ⟨toDual_mem Abar t, fun h => ht (toDual_injective hA (h.trans (toDual_zero Abar).symm))⟩
  · intro ξ hξ
    exact toDual_surj hA (Set.mem_of_indicator_ne_zero hξ).1

noncomputable def cosetSum (Abar : (ι → ℤ) →+ G) (s u : ι → ℝ) (om : G) : ℝ :=
  ∑' z : ι → ℤ, if Abar z = om then phi s (fun i => z i - u i) else 0

lemma summable_coset (Abar : (ι → ℤ) →+ G) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (om : G) :
    Summable fun z : ι → ℤ => if Abar z = om then phi s (fun i => z i - u i) else 0 :=
  Summable.of_nonneg_of_le (fun z => by split_ifs; exacts [(phi_pos hs _).le, le_rfl])
    (fun z => by split_ifs; exacts [le_rfl, (phi_pos hs _).le]) (summable_phi hs u)

theorem cosetSum_diag {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (u : ι → ℝ)
    (om : G) : |Fintype.card G * cosetSum Abar s u om - 1| ≤ ε := by
  let a : AddChar G ℂ → (ι → ℤ) → ℂ := fun χ k =>
    χ (-om) * ((ghat s (toDual Abar (χ, k)) : ℂ) * ee (∑ i, u i * toDual Abar (χ, k) i))
  have hna : ∀ χ k, ‖a χ k‖ = ghat s (toDual Abar (χ, k)) := fun χ k => by
    simp only [a, norm_mul, AddChar.norm_apply, norm_ee, one_mul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ghat_pos _ _)]
  have hsa : ∀ χ, Summable (a χ) := fun χ => by
    refine Summable.of_norm ?_
    simp only [hna]; exact summable_ghat hs (xi Abar χ)
  have hsφ : ∀ χ : AddChar G ℂ, Summable fun z : ι → ℤ =>
      (phi s (fun i => z i - u i) : ℂ) * χ (Abar z - om) := fun χ => by
    refine Summable.of_norm ?_
    simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (phi_pos hs _)]
    exact summable_phi hs u
  have h1 : ((Fintype.card G * cosetSum Abar s u om : ℝ) : ℂ) = ∑ χ, ∑' k, a χ k := by
    have e1 : ∀ χ : AddChar G ℂ, ∑' k, a χ k =
        ∑' z : ι → ℤ, (phi s (fun i => z i - u i) : ℂ) * χ (Abar z - om) := fun χ => by
      have := poisson_pi hs u (xi Abar χ)
      simp only [a, toDual]
      rw [tsum_mul_left]
      erw [← this]
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [← chi_eq, sub_eq_add_neg (Abar z), AddChar.map_add_eq_mul]; ring
    simp only [e1]
    rw [← Summable.tsum_finsetSum fun χ _ => hsφ χ, cosetSum, Complex.ofReal_mul,
      Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    by_cases hz : Abar z = om
    · simp [hz, mul_comm]
    · simp [hz, sub_eq_zero]
  let b : AddChar G ℂ → (ι → ℤ) → ℂ := fun χ k => if (χ, k) = (0, 0) then 0 else a χ k
  have h2 : ∀ χ, ∑' k, a χ k = (if χ = 0 then 1 else 0) + ∑' k, b χ k := fun χ => by
    by_cases hχ : χ = 0
    · subst hχ
      rw [if_pos rfl, (hsa 0).tsum_eq_add_tsum_ite 0]
      congr 1
      · simp [a, toDual_zero]
      · exact tsum_congr fun k => by simp [b]
    · simp [b, hχ]
  have h3 : ((Fintype.card G * cosetSum Abar s u om - 1 : ℝ) : ℂ) = ∑ χ, ∑' k, b χ k := by
    rw [Complex.ofReal_sub, h1]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp
  have h4 : ‖∑ χ, ∑' k, b χ k‖ₑ ≤ eps Abar s := by
    rw [eps_eq_chars hA, ENNReal.tsum_prod', tsum_fintype]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => ?_)
    simp only [b]
    split_ifs
    · simp
    · rw [← ofReal_norm, hna]
  rw [← h3, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at h4
  exact (ENNReal.ofReal_le_ofReal_iff hε0).1 (h4.trans hε)

lemma cosetSum_mem {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (u : ι → ℝ)
    (om : G) : (1 - ε) / Fintype.card G ≤ cosetSum Abar s u om ∧
      cosetSum Abar s u om ≤ (1 + ε) / Fintype.card G := by
  have h := abs_le.1 (cosetSum_diag hA hs hε0 hε u om)
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact ⟨by rw [div_le_iff₀ hc]; linarith [h.1], by rw [le_div_iff₀ hc]; linarith [h.2]⟩

noncomputable def convs (μ : E ι) (S₀ : Matrix ι ι ℝ) (s : ι → ℝ) (x : E ι) : ℝ :=
  ∫ u, phi s (x - u).ofLp ∂N μ S₀

lemma integrable_phi_sub' {s : ι → ℝ} (hs : ∀ i, 0 < s i) (ν : Measure (E ι)) [IsFiniteMeasure ν]
    (x : E ι) : Integrable (fun u : E ι => phi s (x - u).ofLp) ν := by
  refine Integrable.of_bound (C := ∏ i : ι, 1 / (s i * √(2 * π)))
    ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos hs _)]
  exact phi_le hs _

lemma continuous_convs (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Continuous (convs μ S₀ s) := by
  unfold convs
  refine continuous_of_dominated (bound := fun _ => ∏ i : ι, 1 / (s i * √(2 * π)))
    (fun x => ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun u => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun u => (continuous_phi _).comp (by fun_prop))
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos hs _)]
  exact phi_le hs _

lemma convs_nonneg (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : E ι) :
    0 ≤ convs μ S₀ s x := integral_nonneg fun _ => (phi_pos hs _).le

lemma ofReal_convs (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : E ι) :
    ENNReal.ofReal (convs μ S₀ s x) = ∫⁻ u, ENNReal.ofReal (phi s (x - u).ofLp) ∂N μ S₀ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_phi_sub' hs _ x)
    (Filter.Eventually.of_forall fun _ => (phi_pos hs _).le)

lemma N_eq_withDensity_convs (μ : E ι) {S : Matrix ι ι ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) :
    N μ S = volume.withDensity fun x =>
      ENNReal.ofReal (convs μ (S - diagonal fun i => s i ^ 2) s x) := by
  have h := N_conv μ hS (posSemidef_diag_sq s)
  rw [sub_add_cancel] at h
  rw [← h, N_diag_eq_withDensity 0 hs]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi s (x - 0).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [conv_withDensity_volume _ hm]
  congr 1
  funext x
  rw [ofReal_convs μ _ hs]
  simp only [sub_zero]

lemma convs_unique (μ : E ι) {S : Matrix ι ι ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) {f : E ι → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hd : N μ S = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    f = convs μ (S - diagonal fun i => s i ^ 2) s := by
  have hc := continuous_convs μ (S - diagonal fun i => s i ^ 2) hs
  rw [N_eq_withDensity_convs μ hs hS] at hd
  have hd := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable).mp hd
  refine (Continuous.ae_eq_iff_eq volume hf hc).mp ?_
  filter_upwards [hd] with x hx
  exact ((ENNReal.ofReal_eq_ofReal_iff (convs_nonneg μ _ hs x) (hf0 x)).mp hx).symm

theorem S1 {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (μ : E ι) {S : Matrix ι ι ℝ}
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) {f : E ι → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hd : N μ S = volume.withDensity fun x => ENNReal.ofReal (f x)) (om : G) :
    ∑' z : {z : ι → ℤ // Abar z = om}, ENNReal.ofReal (f (intE z)) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G))
        (ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  set S₀ := S - diagonal fun i => s i ^ 2
  have e : ∑' z : {z : ι → ℤ // Abar z = om}, ENNReal.ofReal (f (intE z)) =
      ∫⁻ u, ENNReal.ofReal (cosetSum Abar s u.ofLp om) ∂N μ S₀ := by
    rw [convs_unique μ hs hS hf hf0 hd]
    simp only [ofReal_convs μ _ hs]
    have hm : ∀ z : {z : ι → ℤ // Abar z = om},
        Measurable fun u : E ι => ENNReal.ofReal (phi s (intE z.1 - u).ofLp) := fun z =>
      ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
    rw [← lintegral_tsum fun z => (hm z).aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [cosetSum, ENNReal.ofReal_tsum_of_nonneg
      (fun z => by split_ifs; exacts [(phi_pos hs _).le, le_rfl]) (summable_coset Abar hs _ om)]
    refine (tsum_subtype {z : ι → ℤ | Abar z = om}
      (fun z => ENNReal.ofReal (phi s (intE z - u).ofLp))).trans (tsum_congr fun z => ?_)
    by_cases hz : Abar z = om
    · rw [Set.indicator_of_mem (by exact hz), if_pos hz]; rfl
    · rw [Set.indicator_of_notMem (by exact hz), if_neg hz, ENNReal.ofReal_zero]
  rw [e]
  have h := fun u : E ι => cosetSum_mem hA hs hε0 hε u.ofLp om
  constructor
  · calc _ = ∫⁻ _, ENNReal.ofReal ((1 - ε) / Fintype.card G) ∂N μ S₀ := by simp
      _ ≤ _ := lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h u).1
  · calc _ ≤ ∫⁻ _, ENNReal.ofReal ((1 + ε) / Fintype.card G) ∂N μ S₀ :=
          lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h u).2
      _ = _ := by simp

lemma eps_le_delta (Abar : (Unit → ℤ) →+ G) {n : ℕ} (hn : 0 < n) (h0 : Abar (fun _ => n) = 0)
    {s : ℝ} (hs : 0 < s) : eps Abar (fun _ => s) ≤ ENNReal.ofReal (delta (s / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ∀ ξ : {ξ : Unit → ℝ // ξ ∈ dualLat Abar ∧ ξ ≠ 0}, ∃ k : ℤ, (n : ℝ) * ξ.1 () = k :=
    fun ξ => by simpa using ξ.2.1 _ h0
  choose k hk using hx
  have hinj : Function.Injective k := fun ξ ξ' h => by
    ext i
    have := hk ξ
    rw [h, ← hk ξ'] at this
    exact mul_left_cancel₀ hn'.ne' this
  let g : ℤ → ℝ≥0∞ := fun j => if j = 0 then 0 else ENNReal.ofReal (gh (s / n) j)
  have h1 : eps Abar (fun _ => s) = ∑' ξ, g (k ξ) := by
    refine tsum_congr fun ξ => ?_
    have hk0 : k ξ ≠ 0 := fun h => ξ.2.2 (by
      ext i
      have := hk ξ
      rw [h] at this
      simpa [hn.ne'] using this)
    simp only [g, if_neg hk0, ghat, gh, ← hk ξ]
    congr 2
    simp only [Finset.univ_unique, Finset.sum_singleton]
    field_simp
  have hd := summable_delta (div_pos hs hn')
  have h2 : ∑' j, g j = ENNReal.ofReal (delta (s / n)) := by
    rw [tsum_of_nat_of_neg_add_one (f := g) ENNReal.summable ENNReal.summable,
      tsum_eq_zero_add' ENNReal.summable, delta, two_mul,
      ENNReal.ofReal_add (tsum_nonneg fun _ => (Real.exp_pos _).le)
        (tsum_nonneg fun _ => (Real.exp_pos _).le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hd]
    simp only [g, Nat.cast_zero, if_true, zero_add]
    congr 1
    · refine tsum_congr fun j => ?_
      rw [if_neg (by omega), gh]; push_cast; rfl
    · refine tsum_congr fun j => ?_
      rw [if_neg (by omega), gh]; push_cast
      congr 2; ring
  rw [h1, ← h2]
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj g

end MomentMatching.Proof.Gauss
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory
namespace MomentMatching.Proof.Theta
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def rhoM (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x)) / 2)

noncomputable def pdfM (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  rhoM S x / (√(2 * Real.pi) ^ Fintype.card ι * √S.det)

end
end MomentMatching.Proof.Theta
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof.Theta

def Good {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (ε : ℝ) : Prop :=
  Gauss.eps Ab s ≤ ENNReal.ofReal ε

end MomentMatching.Proof.Theta
end

section
open scoped ENNReal BigOperators Classical Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof.Theta
open Proof.Gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem rhoM_pos (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 < rhoM S x := Real.exp_pos _

theorem pdfM_nonneg (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ pdfM S x :=
  div_nonneg (rhoM_pos S x).le (by positivity)

theorem continuous_rhoM (S : Matrix ι ι ℝ) : Continuous (rhoM S) := by
  unfold rhoM dotProduct mulVec dotProduct
  fun_prop

theorem continuous_pdfM (S : Matrix ι ι ℝ) : Continuous (pdfM S) :=
  (continuous_rhoM S).div_const _

theorem continuous_pdfM_sub (S : Matrix ι ι ℝ) (m : E ι) : Continuous fun x : E ι => pdfM S (x - m).ofLp :=
  (continuous_pdfM S).comp (by fun_prop)

theorem pdfM_sq {R : Matrix ι ι ℝ} (hR : 0 < R.det) (hs : Rᵀ = R) (x : ι → ℝ) :
    pdfM (R * R) (R *ᵥ x) = (R.det)⁻¹ * phi (fun _ => 1) x := by
  have hu : IsUnit R.det := hR.ne'.isUnit
  have h1 : R *ᵥ x ⬝ᵥ ((R * R)⁻¹ *ᵥ (R *ᵥ x)) = x ⬝ᵥ x := by
    rw [Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_nonsing_inv, hs, nonsing_inv_mul _ hu,
      one_mulVec]
  unfold pdfM rhoM phi phi1 Gauss.rho
  rw [h1, det_mul, Real.sqrt_mul_self hR.le, Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const,
    Finset.card_univ, one_mul]
  have : ∑ i, -x i ^ 2 / (2 * (1 : ℝ) ^ 2) = -(x ⬝ᵥ x) / 2 := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have := Real.pi_pos
  field_simp

theorem lintegral_mv {R : Matrix ι ι ℝ} (hR : 0 < R.det) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (mv R x) = ENNReal.ofReal (R.det)⁻¹ * ∫⁻ y, F y := by
  have hd : LinearMap.det (Matrix.toEuclideanLin R) = R.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E ι))
    (f := Matrix.toEuclideanLin R) (by rw [hd]; exact hR.ne')
  rw [hd, abs_of_pos (inv_pos.mpr hR)] at h
  have h2 := lintegral_map (μ := (volume : Measure (E ι))) hF (mv R).continuous.measurable
  rw [← h2]
  change ∫⁻ y, F y ∂(Measure.map (Matrix.toEuclideanLin R) volume) = _
  rw [h, lintegral_smul_measure, smul_eq_mul]

theorem N_eq_pdf (m : E ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    N m S = volume.withDensity fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp) := by
  set R := CFC.sqrt S with hRd
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hP : R.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hs : Rᵀ = R := by simpa using hP.isHermitian.eq
  have hR : 0 < R.det := by
    refine lt_of_le_of_ne hP.det_nonneg fun h => ?_
    have := hS.det_pos
    rw [← hRR, det_mul, ← h, mul_zero] at this
    exact lt_irrefl _ this
  have h0 : stdGaussian (E ι) = volume.withDensity fun x : E ι => ENNReal.ofReal (phi (fun _ => 1) x.ofLp) := by
    have h := N_diag_eq_withDensity (0 : E ι) (s := fun _ => 1) fun _ => one_pos
    simp only [one_pow, diagonal_one, sub_zero] at h
    rw [← h]; exact multivariateGaussian_zero_one.symm
  have hm : Measurable fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp) :=
    ENNReal.measurable_ofReal.comp (continuous_pdfM_sub S m).measurable
  have hm' : Measurable fun x : E ι => ENNReal.ofReal (phi (fun _ => 1) x.ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [N_eq_map, lintegral_map hg (by fun_prop), h0, lintegral_withDensity_eq_lintegral_mul _ hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hm' (by fun_prop),
    ← lintegral_add_left_eq_self (fun x => ((fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp)) * g) x) m]
  have hF : Measurable fun y : E ι => ENNReal.ofReal (pdfM S y.ofLp) * g (m + y) :=
    (ENNReal.measurable_ofReal.comp ((continuous_pdfM S).measurable.comp (by fun_prop))).mul (by fun_prop)
  have h1 := lintegral_mv hR hF
  have hc : ENNReal.ofReal (R.det)⁻¹ ≠ 0 := by simpa using hR
  simp only [mv_ofLp, ← hRR, pdfM_sq hR hs, ENNReal.ofReal_mul (inv_pos.mpr hR).le, mul_assoc] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top] at h1
  simp only [Pi.mul_apply, add_sub_cancel_left]
  rw [hRR] at h1
  exact h1

end MomentMatching.Proof.Theta
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof.Theta
open Proof.Gauss
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posDef_of_ge {s : ι → ℝ} (hs : ∀ i, 0 < s i) {S : Matrix ι ι ℝ}
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) : S.PosDef := by
  have h := (PosDef.diagonal (d := fun i => s i ^ 2) fun i => pow_pos (hs i) 2).add_posSemidef hS
  rwa [add_sub_cancel] at h

end

theorem smooth_coset {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G}
    {s : ι → ℝ} {ε : ℝ} {S : Matrix ι ι ℝ} (m : ι → ℝ) (hA : Function.Surjective Ab) (hs : ∀ i, 0 < s i)
    (h0 : 0 ≤ ε) (hg : Good Ab s ε) (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) (w : G) :
    ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (pdfM S fun i => z i - m i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G)) (ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  set μ : E ι := WithLp.toLp 2 m
  have h := S1 hA hs h0 hg μ hS (continuous_pdfM_sub S μ) (fun _ => pdfM_nonneg _ _)
    (N_eq_pdf μ (posDef_of_ge hs hS)) w
  convert h using 1
  refine ((tsum_subtype {z : ι → ℤ | Ab z = w}
    (fun z => ENNReal.ofReal (pdfM S (intE z - μ).ofLp))).trans (tsum_congr fun z => ?_)).symm
  by_cases hz : Ab z = w
  · rw [Set.indicator_of_mem (by exact hz), if_pos hz]; rfl
  · rw [Set.indicator_of_notMem (by exact hz), if_neg hz]

end MomentMatching.Proof.Theta
end

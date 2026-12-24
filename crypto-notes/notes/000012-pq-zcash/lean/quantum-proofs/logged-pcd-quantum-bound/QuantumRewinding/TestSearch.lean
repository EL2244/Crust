import QuantumRewinding.OperatorTools
import QuantumRewinding.ScalarEstimates
/-! Two projectors, Test and Search. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- ι is an isometry on the image of the projector ι†ι. -/
def PIso (ι : E →ₗ[ℂ] F) : Prop := ι ∘ₗ ι† ∘ₗ ι = ι

theorem pos_gram' (J : E →ₗ[ℂ] F) : Pos (J† ∘ₗ J) := by
  have := Pos.gram J†
  rwa [adjoint_adjoint] at this
theorem PIso.ap {ι : E →ₗ[ℂ] F} (h : PIso ι) (x : E) : ι (ι† (ι x)) = ι x := LinearMap.congr_fun h x
theorem PIso.tgt {ι : E →ₗ[ℂ] F} (h : PIso ι) : Proj (ι ∘ₗ ι†) :=
  ⟨(Pos.gram ι).sym, by ext x; exact h.ap _⟩
theorem PIso.src {ι : E →ₗ[ℂ] F} (h : PIso ι) : Proj (ι† ∘ₗ ι) :=
  ⟨(pos_gram' ι).sym, by ext x; simp only [Module.End.mul_apply, comp_apply, h.ap]⟩
theorem PIso.norm {ι : E →ₗ[ℂ] F} (h : PIso ι) (x : E) : ‖ι x‖ ^ 2 = ‖(ι† ∘ₗ ι) x‖ ^ 2 := by
  rw [← ev_gram', h.src.ev_eq]
theorem PIso.le {ι : E →ₗ[ℂ] F} (h : PIso ι) (x : E) : ‖ι x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [h.norm]; exact h.src.le x
theorem PIso.adj_ap {ι : E →ₗ[ℂ] F} (h : PIso ι) (y : F) : ι† (ι (ι† y)) = ι† y := by
  have := congrArg LinearMap.adjoint h
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint] at this
  exact LinearMap.congr_fun this y
theorem piso_of {ι : E →ₗ[ℂ] F} {Θ : E →ₗ[ℂ] E} (h : ι† ∘ₗ ι = Θ) (k : ι ∘ₗ Θ = ι) : PIso ι := by
  rw [PIso, h, k]
theorem eq_of_ev {X Y : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric) (h : ∀ x, ev X x = ev Y x) :
    X = Y := le_antisymm ((le_iff_loewner hX hY).1 fun x => (h x).le) ((le_iff_loewner hY hX).1 fun x => (h x).ge)
theorem gram_eq {ι : E →ₗ[ℂ] F} {Θ : E →ₗ[ℂ] E} (hΘ : Proj Θ) (h : ∀ x, ‖ι x‖ ^ 2 = ‖Θ x‖ ^ 2) :
    ι† ∘ₗ ι = Θ := eq_of_ev (pos_gram' ι).sym hΘ.sym fun x => by rw [ev_gram', h, hΘ.ev_eq]
/-- Intertwining passes to adjoints. -/
theorem adj_inter {ι : E →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (h : D' ∘ₗ ι = ι ∘ₗ D) (y : F) : ι† (D' y) = D (ι† y) := by
  have := congrArg LinearMap.adjoint h
  rw [adjoint_comp, adjoint_comp, sym_adj hD, sym_adj hD'] at this
  exact LinearMap.congr_fun this y
theorem hat_comm {ι : E →ₗ[ℂ] F} {D X : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (h : D' ∘ₗ ι = ι ∘ₗ D) (c : D * X = X * D) :
    D' * (ι ∘ₗ X ∘ₗ ι†) = (ι ∘ₗ X ∘ₗ ι†) * D' := by
  ext y
  have h1 := LinearMap.congr_fun h (X (ι† y))
  have h2 := LinearMap.congr_fun c (ι† y)
  simp only [Module.End.mul_apply, comp_apply] at h1 h2 ⊢
  rw [h1, h2, adj_inter hD hD' h]
theorem pull_comm {ι : E →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} {D' Y : F →ₗ[ℂ] F} (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (h : D' ∘ₗ ι = ι ∘ₗ D) (c : D' * Y = Y * D') :
    D * (ι† ∘ₗ Y ∘ₗ ι) = (ι† ∘ₗ Y ∘ₗ ι) * D := by
  ext x
  have h1 := LinearMap.congr_fun h x
  have h2 := LinearMap.congr_fun c (ι x)
  simp only [Module.End.mul_apply, comp_apply] at h1 h2 ⊢
  rw [← adj_inter hD hD' h, h2, h1]

/-- Rot = (2ιι† − 1)(1 − 2Y). -/
def Rot (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) : F →ₗ[ℂ] F := (2 * (ι ∘ₗ ι†) - 1) * (1 - 2 * Y)

section two
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F}
theorem rot_uni (hι : PIso ι) (hY : Proj Y) : Uni (Rot ι Y) := by
  have := (Uni.refl hι.tgt).neg.mul (Uni.refl hY)
  rwa [neg_sub] at this
theorem rot_comm {D : F →ₗ[ℂ] F} (c1 : D * (ι ∘ₗ ι†) = (ι ∘ₗ ι†) * D) (c2 : D * Y = Y * D) :
    D * Rot ι Y = Rot ι Y * D := by
  unfold Rot
  rw [two_mul, two_mul]
  exact Commute.mul_right (Commute.sub_right (Commute.add_right c1 c1) (Commute.one_right D))
    (Commute.sub_right (Commute.one_right D) (Commute.add_right c2 c2))
theorem X_pos (hY : Proj Y) : Pos (ι† ∘ₗ Y ∘ₗ ι) := hY.pos.conj ι
theorem el_mem (hι : PIso ι) (hY : Proj Y) (i : Ix E) :
    0 ≤ el (X_pos (ι := ι) hY).sym i ∧ el (X_pos (ι := ι) hY).sym i ≤ 1 := by
  rw [el_eq]
  refine ⟨(X_pos hY).nonneg _, ?_⟩
  rw [ev_conj, hY.ev_eq, ← eb_norm (X_pos (ι := ι) hY).sym i]
  exact (hY.le _).trans (hι.le _)

/-- Jordan's lemma in coordinates: Rot^j on the span of (1−Y)ιv and Yιv. -/
theorem rot_pow (hι : PIso ι) (hY : Proj Y) {σ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v)
    (x : ℝ × ℝ) (j : ℕ) :
    (Rot ι Y ^ j) ((x.1 : ℂ) • (1 - Y) (ι v) + (x.2 : ℂ) • Y (ι v))
      = ((rotc σ x j).1 : ℂ) • (1 - Y) (ι v) + ((rotc σ x j).2 : ℂ) • Y (ι v) := by
  have h1 : ι (ι† (Y (ι v))) = (σ : ℂ) • ι v := by rw [← map_smul, ← hv]; rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [Rot, rotc, two_mul, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.one_apply, comp_apply, map_add, map_sub, map_smul, hY.ap, h1, hι.ap]
    push_cast
    module

theorem ext_eig {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric) {K L : E →ₗ[ℂ] F}
    (h : ∀ (σ : ℝ) v, X v = (σ : ℂ) • v → K v = L v) : K = L :=
  (eb hX).toBasis.ext fun i => h _ _ (eb_eig hX i)
end two

/-- Search: C times, measure Y and, on outcome 0, apply R^j for a uniform j in 1..n; then measure Y.
The output is the last outcome.  Ancillas are measured, so a history lists the j's. -/
def search (R Y : F →ₗ[ℂ] F) (n : ℕ) : ℕ → Prog F F Bool
  | 0 => (Prog.one true Y).add (Prog.one false (1 - Y))
  | C + 1 => (Prog.one true Y).add
      ((Prog.meas (fun _ : Fin n => ())
        fun j => (((√n)⁻¹ : ℝ) : ℂ) • (R ^ ((j : ℕ) + 1) * (1 - Y))).bind fun _ => search R Y n C)

section search
variable {ι : E →ₗ[ℂ] F} {R Y : F →ₗ[ℂ] F} {n : ℕ}
/-- Weight outside Y at the end of Search. -/
def fail (R Y : F →ₗ[ℂ] F) (n C : ℕ) (ψ : F) : ℝ := (search R Y n C).ex (fun _ x => ‖(1 - Y) x‖ ^ 2) ψ
theorem fail_zero (hY : Proj Y) (ψ : F) : fail R Y n 0 ψ = ‖(1 - Y) ψ‖ ^ 2 := by
  simp only [fail, search, Prog.ex_add, Prog.ex_one, hY.compl.ap]
  simp [hY.ap]
theorem fail_succ (hY : Proj Y) (C : ℕ) (ψ : F) : fail R Y n (C + 1) ψ =
    ∑ j : Fin n, fail R Y n C ((((√n)⁻¹ : ℝ) : ℂ) • (R ^ ((j : ℕ) + 1)) ((1 - Y) ψ)) := by
  simp only [fail, search, Prog.ex_add, Prog.ex_one, Prog.ex_bind, Prog.ex_meas]
  have : ‖(1 - Y) (Y ψ)‖ ^ 2 = 0 := by simp [hY.ap]
  rw [this, zero_add]; rfl
theorem fail_congr (hY : Proj Y) (C : ℕ) {ψ ψ' : F} (h : (1 - Y) ψ = (1 - Y) ψ') :
    fail R Y n C ψ = fail R Y n C ψ' := by
  cases C with
  | zero => rw [fail_zero hY, fail_zero hY, h]
  | succ C => rw [fail_succ hY, fail_succ hY, h]
/-- The weight outside Y is the probability of the output 0. -/
theorem fail_eq_pr (hY : Proj Y) (C : ℕ) : ∀ ψ : F,
    fail R Y n C ψ = (search R Y n C).pr (fun b => b = false) ψ := by
  induction C with
  | zero => intro ψ; rw [fail_zero hY]; simp [Prog.pr, search]
  | succ C ih =>
    intro ψ; rw [fail_succ hY]
    simp only [ih, Prog.pr, search, Prog.ex_add, Prog.ex_one, Prog.ex_bind, Prog.ex_meas]
    simp
theorem inv_sqrt_sq (n : ℕ) : ((√n)⁻¹ : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
theorem search_wt (hR : Uni R) (hY : Proj Y) (hn : 0 < n) (C : ℕ) :
    ∀ ψ : F, (search R Y n C).wt ψ = ‖ψ‖ ^ 2 := by
  induction C with
  | zero => intro ψ; simp only [Prog.wt, search, Prog.ex_add, Prog.ex_one]; exact hY.pyth ψ
  | succ C ih =>
    intro ψ
    simp only [Prog.wt] at ih
    simp only [Prog.wt, search, Prog.ex_add, Prog.ex_one, Prog.ex_bind, Prog.ex_meas, ih,
      LinearMap.smul_apply, nsmul, Module.End.mul_apply, (hR.pow _).norm, inv_sqrt_sq]
    have n0 : (n : ℝ) ≠ 0 := by positivity
    rw [← hY.pyth ψ]; simp; field_simp
theorem search_comm {D : F →ₗ[ℂ] F} (c1 : D * R = R * D) (c2 : D * Y = Y * D) (C : ℕ) :
    ∀ h, D * (search R Y n C).K h = (search R Y n C).K h * D := by
  have c3 : Commute D (1 - Y) := Commute.sub_right (Commute.one_right D) c2
  induction C with
  | zero => rintro (h | h); exacts [c2, c3]
  | succ C ih =>
    rintro (h | ⟨j, h⟩)
    · exact c2
    · exact Commute.mul_right (ih h)
        (Commute.smul_right (Commute.mul_right (Commute.pow_right c1 _) c3) _)

theorem fail_spec (hι : PIso ι) (hY : Proj Y) (C : ℕ) : ∀ χ : E, fail (Rot ι Y) Y n C (ι χ) ≤
    ∑ i, (1 - el (X_pos (ι := ι) hY).sym i) * miss n (el (X_pos (ι := ι) hY).sym i) ^ C
      * co (X_pos (ι := ι) hY).sym χ i := by
  set hX := (X_pos (ι := ι) hY).sym
  induction C with
  | zero =>
    intro χ
    have h1 := hY.pyth (ι χ)
    have h2 := hι.le χ
    have h3 := IsFn.ev hX (g := fun σ => σ) isFn_self χ
    rw [ev_conj, hY.ev_eq] at h3
    simp only [fail_zero hY, pow_zero, mul_one, sub_mul, one_mul, Finset.sum_sub_distrib, sum_co]
    linarith
  | succ C ih =>
    intro χ
    rw [fail_succ hY]
    have step : ∀ j : ℕ, fail (Rot ι Y) Y n C ((((√n)⁻¹ : ℝ) : ℂ) • (Rot ι Y ^ (j + 1)) ((1 - Y) (ι χ))) ≤
        ∑ i, (1 - el hX i) * miss n (el hX i) ^ C
          * ((rotc (el hX i) (1, 0) (j + 1)).1 ^ 2 / n * co hX χ i) := fun j => by
      obtain ⟨Gj, hG⟩ := exists_fn hX fun σ => (((√n)⁻¹ * (rotc σ (1, 0) (j + 1)).1 : ℝ) : ℂ)
      have e : (1 - Y) ∘ₗ ((((√n)⁻¹ : ℝ) : ℂ) • (Rot ι Y ^ (j + 1))) ∘ₗ (1 - Y) ∘ₗ ι
          = (1 - Y) ∘ₗ ι ∘ₗ Gj := ext_eig hX fun σ v hv => by
        have r := rot_pow hι hY hv (1, 0) (j + 1)
        simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero] at r
        have z : (1 - Y) (Y (ι v)) = 0 := by simp [hY.ap]
        simp only [comp_apply, LinearMap.smul_apply, r, hG σ v hv, map_smul, map_add, hY.compl.ap, z,
          smul_zero, add_zero, smul_smul, Complex.ofReal_mul]
      have e' : (1 - Y) ((((√n)⁻¹ : ℝ) : ℂ) • (Rot ι Y ^ (j + 1)) ((1 - Y) (ι χ))) = (1 - Y) (ι (Gj χ)) :=
        LinearMap.congr_fun e χ
      rw [fail_congr hY C e']
      refine (ih _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [hG.co hX, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_sqrt_sq]; ring
    refine (Finset.sum_le_sum fun (j : Fin n) _ => step j).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun j => (rotc (el hX i) (1, 0) (j + 1)).1 ^ 2) n, ← miss]
    ring

/-- Bound on the weight outside Y at the end of Search. -/
theorem search_fail (hι : PIso ι) (hY : Proj Y) {C : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ) (χ : E) :
    fail (Rot ι Y) Y n C (ι χ) ≤ ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ + (3 / 4) ^ C * ‖χ‖ ^ 2 := by
  set hX := (X_pos (ι := ι) hY).sym
  rw [(ridge_fn (X_pos hY) hτ).ev hX, ← sum_co hX, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (fail_spec hι hY C χ).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (search_scalar hτ hn (el_mem hι hY i).1 (el_mem hι hY i).2)
    (co_nonneg _ _ _)
end search

/-- Accepting Kraus operator of Test: Σ_{j<n} μ^j R^j / Σ_{j<n} μ^j. -/
def testK (R : F →ₗ[ℂ] F) (μ : ℝ) (n : ℕ) : F →ₗ[ℂ] F :=
  (((∑ j ∈ range n, μ ^ j)⁻¹ : ℝ) : ℂ) • ∑ j ∈ range n, ((μ ^ j : ℝ) : ℂ) • R ^ j
/-- The effect F̃ with which Test accepts. -/
def test (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (μ : ℝ) (n : ℕ) : E →ₗ[ℂ] E :=
  ι† ∘ₗ ((testK (Rot ι Y) μ n)† * testK (Rot ι Y) μ n) ∘ₗ ι
/-- Parameters of Test for τ. -/
structure TestPar (τ μ : ℝ) (n : ℕ) : Prop where
  pos : 0 < μ
  lt : μ < 1
  eq : (1 - μ) ^ 2 = 4 * μ * τ
  small : μ ^ n ≤ Real.exp (-5)

section test
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {μ τ : ℝ} {n : ℕ}
theorem ev_test (χ : E) : ev (test ι Y μ n) χ = ‖testK (Rot ι Y) μ n (ι χ)‖ ^ 2 := by
  rw [test, ev_conj]; exact ev_gram' _ _
theorem test_pos : Pos (test ι Y μ n) :=
  Pos.conj ι (pos_gram' (testK (Rot ι Y) μ n))
theorem test_comm {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (h : D' ∘ₗ ι = ι ∘ₗ D) (c : D' * Y = Y * D') : D * test ι Y μ n = test ι Y μ n * D := by
  have c1 : Commute D' (Rot ι Y) := rot_comm (hat_comm (X := 1) hD hD' h (Commute.one_right D)) c
  have c2 : Commute D' (testK (Rot ι Y) μ n) :=
    Commute.smul_right (Commute.sum_right _ _ _ fun j _ => Commute.smul_right (c1.pow_right j) _) _
  exact pull_comm hD hD' h (Commute.mul_right (comm_adj hD' c2) c2)
theorem test_spec (hι : PIso ι) (hY : Proj Y) (χ : E) (hχ : ι† (ι χ) = χ) :
    ev (test ι Y μ n) χ = ∑ i, testp μ n (el (X_pos (ι := ι) hY).sym i) * co (X_pos (ι := ι) hY).sym χ i := by
  set hX := (X_pos (ι := ι) hY).sym
  set N := ∑ j ∈ range n, μ ^ j with hN
  obtain ⟨Ga, ha⟩ := exists_fn hX fun σ => ((N⁻¹ * ∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).1 : ℝ) : ℂ)
  obtain ⟨Gb, hb⟩ := exists_fn hX fun σ => ((N⁻¹ * ∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).2 : ℝ) : ℂ)
  have e : testK (Rot ι Y) μ n ∘ₗ ι = Y ∘ₗ ι ∘ₗ Gb + (1 - Y) ∘ₗ ι ∘ₗ Ga := ext_eig hX fun σ v hv => by
    have r : ∀ j, (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v)
        + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := fun j => by
      rw [← rot_pow hι hY hv (1, 1) j]; simp
    simp only [testK, comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, r,
      ha σ v hv, hb σ v hv, map_smul, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ← hN]
    push_cast
    rw [add_comm]
  have inv : ι† (ι (Ga χ)) = Ga χ :=
    ha.inv hX (LinearMap.eqLocus (ι† ∘ₗ ι) 1) (fun v _ => hι.adj_ap _) χ hχ
  have n1 : ‖ι (Ga χ)‖ ^ 2 = ‖Ga χ‖ ^ 2 := by rw [hι.norm, comp_apply, inv]
  have h1 := hY.pyth (ι (Ga χ))
  have h3 := IsFn.ev hX (g := fun σ => σ) isFn_self (Ga χ)
  have h4 := IsFn.ev hX (g := fun σ => σ) isFn_self (Gb χ)
  rw [ev_conj, hY.ev_eq] at h3 h4
  have e' : testK (Rot ι Y) μ n (ι χ) = Y (ι (Gb χ)) + (1 - Y) (ι (Ga χ)) := LinearMap.congr_fun e χ
  rw [ev_test, e', hY.split, h4, eq_sub_of_add_eq' h1, n1, h3, ← sum_co hX,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha.co hX, hb.co hX, testp, ← hN]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring
/-- Bounds on the effect F̃ with which Test accepts. -/
theorem test_bounds (hι : PIso ι) (hY : Proj Y) (hτ : 0 < τ) (p : TestPar τ μ n) (χ : E)
    (hχ : ι† (ι χ) = χ) :
    ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ ≤ ev (test ι Y μ n) χ ∧
      ev (test ι Y μ n) χ ≤ 1.03 * ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ := by
  set hX := (X_pos (ι := ι) hY).sym
  rw [(ridge_fn (X_pos hY) hτ).ev hX, test_spec hι hY χ hχ, Finset.mul_sum]
  have s := fun i => test_scalar hτ p.pos p.lt p.eq p.small (el_mem hι hY i).1 (el_mem hι hY i).2
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (s i).1 (co_nonneg _ _ _)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (s i).2 (co_nonneg _ _ _)
end test

end QuantumRewinding

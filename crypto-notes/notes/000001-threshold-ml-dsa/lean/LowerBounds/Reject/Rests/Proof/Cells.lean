import LowerBounds.Reject.Rests.Proof.Early
import LowerBounds.Reject.Rests.Proof.Span
import LowerBounds.Reject.Rests.Proof.Angle
import LowerBounds.Reject.Rests.Proof.Turn
/-! # The directions that the test reads turn with what a coalition lacks -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset Submodule
open LowerBounds.Reject.Masked
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M m k : ℕ} {D ι κ : Type} [MeasurableSpace D] [Fintype ι] [Fintype κ]

/-- The test reads each piece along the images of the scaled rest under the matrices `dir d i`. Their span splits over
cells, and cell `j` sees `k` directions through the matrix `C d j`. -/
structure Cells (S : Model T R n M D) (v : Fin T → Fin M → ℝ) (dir : D → ι → Matrix (Fin n) (Fin n) ℝ)
    (C : D → κ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (f t : ℝ) : Prop where
  meas : ∀ j a b, Measurable fun d => C d j a b
  size : ∀ d j, ∑ a, ∑ b, C d j a b ^ 2 = f
  stretch : ∀ d j (x : Fin n → ℝ), ∑ a, (∑ b, C d j a b * x b) ^ 2 ≤ t * ∑ b, x b ^ 2
  split : ∀ d (x : Euc (Fin R × Fin n)), ∃ (e : κ → Fin k → Euc (Fin R × Fin m)) (μ : κ → ℝ),
    (∀ j, (Pairwise fun i i' => ⟪e j i, e j i'⟫_ℝ = 0) ∧ (∀ i, ‖e j i‖ ^ 2 = μ j) ∧ 0 ≤ μ j) ∧ ∑ j, μ j ≤ ‖x‖ ^ 2 ∧
    ∀ (u : Euc (Fin R × Fin n)) (c : ι → ℝ), ⟪x, ∑ i, c i • app (dir d i) u⟫_ℝ ^ 2 ≤
      (∑ j, ∑ i, ⟪e j i, app (C d j) u⟫_ℝ ^ 2 / ‖app (C d j) u‖ ^ 2) * ‖∑ i, c i • app (dir d i) u‖ ^ 2
  reads : ∀ d (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) y y',
    (∀ h i, ⟪row h y, lin (scale S) (dir d i) (lift T (v h)) g⟫_ℝ = ⟪row h y', lin (scale S) (dir d i) (lift T (v h)) g⟫_ℝ) →
    S.acc d (S.hiddenOf g) (S.piecesOf y) = S.acc d (S.hiddenOf g) (S.piecesOf y')
  holds : ∀ d, ∃ c : ι → ℝ, ∀ u : Euc (Fin R × Fin n), app (S.chal d) u = ∑ i, c i • app (dir d i) u

/-- A vector placed in row `h`. -/
def emb {σ : Type} (h : Fin T) : Euc σ →ₗ[ℝ] Euc (Fin T × σ) where
  toFun y := WithLp.toLp 2 fun q => if q.1 = h then y q.2 else 0
  map_add' a b := by ext q; by_cases hq : q.1 = h <;> simp [hq]
  map_smul' a b := by ext q; by_cases hq : q.1 = h <;> simp [hq]

section
variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
theorem row_emb (h h' : Fin T) (y : Euc σ) : row h' (emb h y) = if h' = h then y else 0 := by
  ext c; by_cases hq : h' = h <;> simp [row, emb, hq]

theorem inner_emb (h : Fin T) (x : Euc (Fin T × σ)) (y : Euc σ) : ⟪x, emb h y⟫_ℝ = ⟪row h x, y⟫_ℝ := by
  rw [inner_rows, sum_eq_single h (fun i _ hi => by rw [row_emb, if_neg hi, inner_zero_right]) (by simp), row_emb, if_pos rfl]

theorem norm_emb (h : Fin T) (y : Euc σ) : ‖emb h y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb, row_emb, if_pos rfl, real_inner_self_eq_norm_sq]

theorem norm_proj_row (h : Fin T) (x : Euc (Fin T × σ)) : ‖(rows σ {h}).starProjection x‖ ^ 2 = ‖row h x‖ ^ 2 := by
  suffices (rows σ {h}).starProjection x = emb h (row h x) by rw [this, norm_emb]
  ext q
  by_cases hq : q.1 = h
  · simp [proj_rows, emb, row, ← hq]
  · simp [proj_rows, emb, hq]

end

variable {S : Model T R n M D} {ψ v : Fin T → Fin M → ℝ} {dir : D → ι → Matrix (Fin n) (Fin n) ℝ}
  {C : D → κ → Matrix (Fin m) (Fin n) ℝ} {f t τ : ℝ}

/-- The span of the directions that the test reads in row `h`. -/
def read (S : Model T R n M D) (v : Fin T → Fin M → ℝ) (dir : D → ι → Matrix (Fin n) (Fin n) ℝ) (h : Fin T) (d : D)
    (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) : Submodule ℝ (Euc (Fin T × (Fin R × Fin n))) :=
  span ℝ ((fun i => emb h (lin (scale S) (dir d i) (lift T (v h)) g)) '' (univ : Finset ι))

theorem mem_read {h : Fin T} {d : D} {g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))} {y : Euc (Fin T × (Fin R × Fin n))} :
    y ∈ read S v dir h d g ↔ ∃ c : ι → ℝ, emb h (∑ i, c i • app (dir d i) (lin (scale S) 1 (lift T (v h)) g)) = y := by
  simp only [read, coe_univ, Set.image_univ, mem_span_range_iff_exists_fun, map_sum, map_smul, app_lin]

theorem read_le (h : Fin T) (d : D) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) : read S v dir h d g ≤ rows _ {h} := by
  intro y hy
  obtain ⟨c, rfl⟩ := mem_read.1 hy
  exact fun q hq => if_neg (by simpa using hq)

/-- The density does not move along the directions that the test ignores. -/
theorem dens_still (hc : Cells S v dir C k f t) {h : Fin T} {d : D} {g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))}
    {δ : Euc (Fin T × (Fin R × Fin n))} (hδ : δ ∈ rows _ {h} ⊓ (read S v dir h d g)ᗮ) (z : Euc (Fin T × (Fin R × Fin n))) :
    (fr S ψ v).dens d (z + δ) g = (fr S ψ v).dens d z g := by
  have r0 : ∀ h', h' ≠ h → row h' δ = 0 := fun h' hh => by ext c; exact hδ.1 (h', c) (by simpa using hh)
  have o : ∀ c : ι → ℝ, ⟪row h δ, ∑ i, c i • app (dir d i) (lin (scale S) 1 (lift T (v h)) g)⟫_ℝ = 0 := fun c => by
    rw [← inner_emb, real_inner_comm]; exact hδ.2 _ (mem_read.2 ⟨c, rfl⟩)
  have e1 : ⟪((fr S ψ v).B d).adjoint g, δ⟫_ℝ = 0 := by
    obtain ⟨c, hc⟩ := hc.holds d
    rw [real_inner_comm, inner_rows, sum_eq_single h (fun h' _ hh => by rw [r0 h' hh, inner_zero_left]) (by simp), row_shift,
      ← app_lin, hc, o]
  have e2 := hc.reads d g (z + δ - ((fr S ψ v).B d).adjoint g) (z - ((fr S ψ v).B d).adjoint g) fun h' i => by
    classical
    rw [← sub_eq_zero, ← inner_sub_left, show row h' (z + δ - ((fr S ψ v).B d).adjoint g) - row h' (z - ((fr S ψ v).B d).adjoint g) =
      row h' δ by ext c; simp [row]]
    rcases eq_or_ne h' h with rfl | hh
    · simpa [Pi.single_apply, ite_smul, app_lin] using o (Pi.single i 1)
    · rw [r0 h' hh, inner_zero_left]
  simp only [Frame.dens, ErrorEarly.ratio_eq, inner_add_right, e1, add_zero]
  exact congrArg (fun a : ℝ≥0 => (a : ℝ) * _) e2

/-- The mean share of a vector that the test ignores, when the fixed part of the rest is short in each cell. -/
theorem gap_at (hc : Cells S v dir C k f t) {w r : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (hf : 0 < f) (hs : 0 < ∑ r, scale S r ^ 2)
    (hl : ∀ r, scale S r ^ 2 ≤ w * ∑ r, scale S r ^ 2) (hk : k * (w * t / f) < 1) (h : Fin T) (d : D)
    {L : Submodule ℝ (Euc (Fin M ⊕ Fin T))} (hp : 0 < ‖L.starProjection (lift T (v h))‖ ^ 2)
    {g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))}
    (hg : ∀ j, ‖lin (scale S) (C d j) (lift T (v h) - L.starProjection (lift T (v h))) g‖ ^ 2 ≤
      r * frob (lin (scale S) (C d j) (L.starProjection (lift T (v h)))))
    {lam : ℝ} (hlam : lam = (1 - k * (w * t / f)) ^ 2 / ((1 - k * (w * t / f) + 2 * (w * t / f)) * (1 + r))) (h1 : lam ≤ 1)
    (x : Euc (Fin T × (Fin R × Fin n))) : lam * ‖(rows _ {h}).starProjection x‖ ^ 2 ≤
      ∫ ω, ‖(rows _ {h} ⊓ (read S v dir h d (mix (tens _ L) g ω))ᗮ).starProjection x‖ ^ 2 ∂normal _ := by
  obtain ⟨e, μ, he, hμ, hx⟩ := hc.split d (row h x)
  set p := L.starProjection (lift T (v h))
  have an := fun j => angle_holds _ _ (lin (scale S) (C d j) p) (lin (scale S) (C d j) (lift T (v h) - p) g) k (e j) (μ j)
    (w * t / f * frob (lin (scale S) (C d j) p)) r (he j).1 (he j).2.1 (he j).2.2 (fun y => by
      refine (lin_le ht (hc.stretch d j) hl (by positivity) p y).trans_eq ?_
      rw [frob_lin, hc.size]; field_simp) (mul_nonneg (by positivity) (Laplace.frob_nonneg _)) (by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (by rw [frob_lin, hc.size]; positivity) hk) (hg j)
  have i1 := integrable_finsetSum univ fun j _ => (an j).1
  have mix1 : Measurable (mix (tens (Fin R × Fin n) L) g) := (measurable_mix _).comp measurable_prodMk_left
  have me : ∀ i, Measurable fun ω => emb h (lin (scale S) (dir d i) (lift T (v h)) (mix (tens _ L) g ω)) := fun i => by
    have := (LinearMap.continuous_of_finiteDimensional (emb h)).measurable.comp
      ((lin (scale S) (dir d i) (lift T (v h))).measurable.comp mix1)
    exact this
  have m2 : Measurable fun ω => ‖(read S v dir h d (mix (tens _ L) g ω)).starProjection x‖ ^ 2 := by
    have := (measurable_span me univ).comp (measurable_prodMk_right (y := x))
    exact this.norm.pow_const 2
  have pt : ∀ ω, ‖(read S v dir h d (mix (tens _ L) g ω)).starProjection x‖ ^ 2 ≤ ∑ j, ∑ i,
      ⟪e j i, lin (scale S) (C d j) (lift T (v h) - p) g + lin (scale S) (C d j) p ω⟫_ℝ ^ 2 /
        ‖lin (scale S) (C d j) (lift T (v h) - p) g + lin (scale S) (C d j) p ω‖ ^ 2 := fun ω => by
    refine proj_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) fun y hy => ?_
    obtain ⟨c, rfl⟩ := mem_read.1 hy
    rw [inner_emb, norm_emb]
    have := hx (lin (scale S) 1 (lift T (v h)) (mix (tens _ L) g ω)) c
    simp only [fun j => (app_lin (C := C d j) (s := scale S) (lift T (v h)) _).trans (lin_mix L _ g ω)] at this
    exact this
  have i2 : Integrable (fun ω => ‖(read S v dir h d (mix (tens _ L) g ω)).starProjection x‖ ^ 2) (normal _) :=
    i1.mono' m2.aestronglyMeasurable (ae_of_all _ fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pt ω))
  simp only [norm_inf (read_le h d _), norm_proj_row]
  rw [integral_sub (integrable_const _) i2, integral_const, probReal_univ, one_smul, le_sub_comm]
  refine (integral_mono i2 i1 pt).trans ?_
  rw [integral_finsetSum _ fun j _ => (an j).1]
  refine (sum_le_sum (g := fun j => μ j * (1 - lam)) fun j _ => (an j).2.trans_eq ?_).trans ?_
  · have : 0 < frob (lin (scale S) (C d j) p) := by rw [frob_lin, hc.size]; positivity
    rw [hlam]
    generalize frob (lin (scale S) (C d j) p) = F at this ⊢
    generalize w * t / f = c
    rw [show F - k * (c * F) = F * (1 - k * c) by ring, show F * (1 - k * c) + 2 * (c * F) = F * (1 - k * c + 2 * c) by ring,
      show F * (1 - k * c + 2 * c) * ((1 + r) * F) = F ^ 2 * ((1 - k * c + 2 * c) * (1 + r)) by ring, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 this.ne')]
  · rw [← sum_mul]; nlinarith [mul_le_mul_of_nonneg_right hμ (sub_nonneg.2 h1)]

end LowerBounds.Reject.Rests

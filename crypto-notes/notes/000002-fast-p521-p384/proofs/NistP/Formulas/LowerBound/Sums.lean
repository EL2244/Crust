import NistP.Formulas.LowerBound.Scaled
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting reductions: the model, and the targets `X', N', L'` in three variables

A step forms a sum of any number of products of known values (`ReachSum`). The results are in
`NistP.Formulas.LowerBound.Reductions`.
-/
namespace NistP.LowerBound

section Model
variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- `ReachSum V₀ k V`: `V` is the space of values known after `k` steps from `V₀`, each of which is
a sum of products of known values (an element of `V * V`, the span of all products). -/
inductive ReachSum (V₀ : Submodule K R) : ℕ → Submodule K R → Prop
  | base : ReachSum V₀ 0 V₀
  | step {k : ℕ} {V : Submodule K R} {w : R} :
      ReachSum V₀ k V → w ∈ V * V → ReachSum V₀ (k + 1) (V ⊔ Submodule.span K {w})

/-- A program of `k` multiplications is one of `k` sums of products. -/
theorem Reach.reachSum {V₀ V : Submodule K R} {k : ℕ} (h : Reach V₀ k V) : ReachSum V₀ k V := by
  induction h with
  | base => exact .base
  | step _ hf hg ih => exact ih.step (Submodule.mul_mem_mul hf hg)

theorem new_mem (V : Submodule K R) (w : R) : w ∈ V ⊔ Submodule.span K {w} :=
  mem_step.2 ⟨1, 0, V.zero_mem, by simp⟩

/-- If a step brings in `y`, then `y` can stand for the step. -/
theorem step_le {V : Submodule K R} {w y : R} (hy : y ∈ V ⊔ Submodule.span K {w}) (hn : y ∉ V) :
    V ⊔ Submodule.span K {w} ≤ V ⊔ Submodule.span K {y} := by
  obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
  have hc : c ≠ 0 := by rintro rfl; exact hn (by simpa using hv)
  refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  exact (Submodule.smul_mem_iff _ hc).1 (mem_step.2 ⟨1, -v, V.neg_mem hv, by simp⟩)

namespace ReachSum
variable {V₀ V : Submodule K R} {k : ℕ}

theorem base_le (h : ReachSum V₀ k V) : V₀ ≤ V := by
  induction h with
  | base => exact le_rfl
  | step _ _ ih => exact ih.trans le_sup_left

theorem zero_inv (h : ReachSum V₀ 0 V) : V = V₀ := by cases h; rfl

theorem succ_inv (h : ReachSum V₀ (k + 1) V) :
    ∃ W w, ReachSum V₀ k W ∧ w ∈ W * W ∧ V = W ⊔ Submodule.span K {w} := by
  cases h with
  | step h hw => exact ⟨_, _, h, hw, rfl⟩

theorem pad (h : ReachSum V₀ k V) {j : ℕ} (hj : k ≤ j) : ∃ W, ReachSum V₀ j W ∧ V ≤ W := by
  induction hj with
  | refl => exact ⟨V, h, le_rfl⟩
  | step _ ih =>
    obtain ⟨W, hW, hle⟩ := ih
    exact ⟨_, hW.step (Submodule.zero_mem _), hle.trans le_sup_left⟩

/-- The first `i` steps and the rest. -/
theorem split {i : ℕ} (h : ReachSum V₀ (i + k) V) : ∃ W, ReachSum V₀ i W ∧ ReachSum W k V := by
  induction k generalizing V with
  | zero => exact ⟨V, h, .base⟩
  | succ k ih =>
    obtain ⟨U, w, hU, hw, rfl⟩ := succ_inv (k := i + k) h
    obtain ⟨W, h₁, h₂⟩ := ih hU
    exact ⟨W, h₁, h₂.step hw⟩

theorem map_mul_mem {K' S : Type*} [Field K'] [CommRing S] [Algebra K' S] (φ : R →+* S)
    {W : Submodule K' S} (hle : ∀ y ∈ V, φ y ∈ W) {w : R} (hw : w ∈ V * V) : φ w ∈ W * W := by
  refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) fun f g hf hg => ?_
  · rw [map_mul]; exact Submodule.mul_mem_mul (hle f hf) (hle g hg)
  · rw [map_add]; exact Submodule.add_mem _ hf hg

section Map
variable {K' S : Type*} [Field K'] [CommRing S] [Algebra K' S] (φ : R →+* S) (σ : K → K')
  (hφ : ∀ (c : K) (y : R), φ (c • y) = σ c • φ y) {W₀ : Submodule K' S} (h₀ : ∀ y ∈ V₀, φ y ∈ W₀)
include hφ h₀

/-- A program is carried along a ring homomorphism that takes scalars to scalars. -/
theorem map (h : ReachSum V₀ k V) : ∃ W, ReachSum W₀ k W ∧ ∀ y ∈ V, φ y ∈ W := by
  induction h with
  | base => exact ⟨W₀, .base, h₀⟩
  | step _ hw ih =>
    obtain ⟨W, hW, hle⟩ := ih
    refine ⟨_, hW.step (map_mul_mem φ hle hw), fun y hy => ?_⟩
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    exact mem_step.2 ⟨σ c, φ v, hle v hv, by rw [map_add, hφ]⟩

/-- If the homomorphism makes a computed value free, a step is saved. -/
theorem map_save (h : ReachSum V₀ k V) {y : R} (hy : y ∈ V) (hn : y ∉ V₀) (hf : φ y ∈ W₀) :
    ∃ j W, k = j + 1 ∧ ReachSum W₀ j W ∧ ∀ v ∈ V, φ v ∈ W := by
  induction h with
  | base => exact absurd hy hn
  | @step k V w h hw ih =>
    by_cases hV : y ∈ V
    · obtain ⟨j, W, rfl, hW, hle⟩ := ih hV
      refine ⟨j + 1, _, rfl, hW.step (map_mul_mem φ hle hw), fun v hv => ?_⟩
      obtain ⟨c, v', hv', rfl⟩ := mem_step.1 hv
      exact mem_step.2 ⟨σ c, φ v', hle v' hv', by rw [map_add, hφ]⟩
    · obtain ⟨W, hW, hle⟩ := h.map φ σ hφ h₀
      refine ⟨k, W, rfl, hW, fun v hv => ?_⟩
      obtain ⟨c, v', hv', rfl⟩ := mem_step.1 (step_le hy hV hv)
      rw [map_add, hφ]
      exact W.add_mem (W.smul_mem _ (hW.base_le hf)) (hle v' hv')

end Map

/-- A step at most doubles a degree. -/
theorem bound (δ : R → ℕ) (hadd : ∀ f g, δ (f + g) ≤ max (δ f) (δ g))
    (hsmul : ∀ (c : K) f, δ (c • f) ≤ δ f) (hmul : ∀ f g, δ (f * g) ≤ δ f + δ g) {d : ℕ}
    (h₀ : ∀ f ∈ V₀, δ f ≤ d) (h : ReachSum V₀ k V) : ∀ f ∈ V, δ f ≤ 2 ^ k * d := by
  induction h with
  | base => simpa using h₀
  | @step k V w _ hw ih =>
    have hw' : δ w ≤ 2 ^ (k + 1) * d := by
      refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) fun f g hf hg => ?_
      · have := hmul f g
        have := ih f hf
        have := ih g hg
        rw [pow_succ, mul_right_comm]; omega
      · exact (hadd f g).trans (max_le hf hg)
    intro f hf
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hf
    refine (hadd _ _).trans (max_le ((hsmul _ _).trans hw') ((ih v hv).trans ?_))
    rw [pow_succ, mul_right_comm]; omega

/-- Each step adds one dimension at most: among more than `k` values known after `k` steps there is
a linear relation modulo what was known before. -/
theorem exists_relation (h : ReachSum V₀ k V) {m : ℕ} (hm : k < m) (f : Fin m → R)
    (hf : ∀ i, f i ∈ V) : ∃ c : Fin m → K, c ≠ 0 ∧ ∑ i, c i • f i ∈ V₀ := by
  let φ := Fintype.linearCombination K f
  have key : Module.finrank K (V.comap φ) ≤ Module.finrank K (V₀.comap φ) + k := by
    clear hf hm
    induction h with
    | base => simp
    | @step k V w _ _ ih =>
      by_cases hle : (V ⊔ Submodule.span K {w}).comap φ ≤ V.comap φ
      · exact (Submodule.finrank_mono hle).trans (by omega)
      · obtain ⟨p, hp, hn⟩ := SetLike.not_le_iff_exists.1 hle
        have hp0 : p ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
        have : (V ⊔ Submodule.span K {w}).comap φ ≤ V.comap φ ⊔ Submodule.span K {p} := by
          intro c hc
          obtain ⟨s, v, hv, e⟩ := mem_step.1 (step_le hp hn hc)
          refine mem_step.2 ⟨s, c - s • p, ?_, by simp⟩
          simpa [e] using hv
        have h1 := Submodule.finrank_add_le_finrank_add_finrank (V.comap φ) (Submodule.span K {p})
        rw [finrank_span_singleton hp0] at h1
        exact (Submodule.finrank_mono this).trans (by omega)
  have top : V.comap φ = ⊤ := eq_top_iff.2 fun c _ => by
    simpa [φ, Fintype.linearCombination_apply] using V.sum_mem fun i _ => V.smul_mem (c i) (hf i)
  have : V₀.comap φ ≠ ⊥ := fun h0 => by
    rw [top, h0] at key
    simp at key
    omega
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨c, h0, by simpa [φ, Fintype.linearCombination_apply] using hc⟩

end ReachSum
end Model

open MvPolynomial

variable {K : Type*} [Field K]

/-! ## Three variables -/
section Three

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)
local notation "T" => (Polynomial.X : Polynomial (A _))
local notation "κ" => Polynomial.C

/-- Evaluate a polynomial identity at a point. -/
local macro "at_pt " h:ident " := " e:term ", " a:term ", " b:term ", " c:term : tactic =>
  `(tactic| (have $h := congrArg (ev $a $b $c) $e
             simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero, map_one,
               ev_C, ev_x, ev_n, ev_l] at $h:ident))

/-- What is known after one step: affine values and multiples of one quadratic form `q`. -/
def OneStep (q : A K) (V : Submodule K (A K)) : Prop :=
  ∀ y ∈ V, ∃ c r a, IsLin r ∧ gr y = κ (C c) + κ r * T + κ (C a * q) * T ^ 2

theorem exists_oneStep {V : Submodule K (A K)} (h : ReachSum (inputs K (Fin 3)) 1 V) :
    ∃ q, OneStep q V := by
  obtain ⟨V₀, w, h₀, hw, rfl⟩ := h.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨c, r, q, hr, e⟩ : ∃ c r q, IsLin r ∧ gr w = κ (C c) + κ r * T + κ q * T ^ 2 := by
    refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) fun f g hf hg => ?_
    · obtain ⟨c, r, hr, e⟩ := gr_inputs hf
      obtain ⟨c', r', hr', e'⟩ := gr_inputs hg
      exact ⟨c * c', C c * r' + C c' * r, r * r', (hr'.C_mul _).add (hr.C_mul _), by
        simp only [map_add, map_mul, e, e']; ring⟩
    · obtain ⟨c, r, q, hr, e⟩ := hf
      obtain ⟨c', r', q', hr', e'⟩ := hg
      exact ⟨c + c', r + r', q + q', hr.add hr', by simp only [map_add, e, e']; ring⟩
  refine ⟨q, fun y hy => ?_⟩
  obtain ⟨a, v, hv, rfl⟩ := mem_step.1 hy
  obtain ⟨c', r', hr', e'⟩ := gr_inputs hv
  exact ⟨a * c + c', C a * r + r', a, (hr.C_mul _).add hr', by
    simp only [map_add, map_mul, gr_smul, e, e']; ring⟩

/-- Sums of products of such values have the parts `q s` and `k q²` in degrees three and four. -/
theorem OneStep.mul {q : A K} {V : Submodule K (A K)} (h : OneStep q V) {w : A K}
    (hw : w ∈ V * V) : ∃ p₀ p₁ p₂ s k, IsLin s ∧
      gr w = κ p₀ + κ p₁ * T + κ p₂ * T ^ 2 + κ (q * s) * T ^ 3 + κ (C k * q ^ 2) * T ^ 4 := by
  refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) fun f g hf hg => ?_
  · obtain ⟨c, r, a, hr, e⟩ := h f hf
    obtain ⟨c', r', a', hr', e'⟩ := h g hg
    exact ⟨C c * C c', C c * r' + C c' * r, r * r' + (C c * C a' + C c' * C a) * q,
      C a * r' + C a' * r, a * a', (hr'.C_mul _).add (hr.C_mul _), by
        simp only [map_add, map_mul, map_pow, e, e']; ring⟩
  · obtain ⟨p₀, p₁, p₂, s, k, hs, e⟩ := hf
    obtain ⟨p₀', p₁', p₂', s', k', hs', e'⟩ := hg
    exact ⟨p₀ + p₀', p₁ + p₁', p₂ + p₂', s + s', k + k', hs.add hs', by
      simp only [map_add, map_mul, map_pow, e, e']; ring⟩

theorem coeff_eq {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : A K}
    (h : κ a₀ + κ a₁ * T + κ a₂ * T ^ 2 + κ a₃ * T ^ 3 + κ a₄ * T ^ 4 + κ a₅ * T ^ 5 + κ a₆ * T ^ 6
      = κ b₀ + κ b₁ * T + κ b₂ * T ^ 2 + κ b₃ * T ^ 3 + κ b₄ * T ^ 4 + κ b₅ * T ^ 5
        + κ b₆ * T ^ 6) : a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ ∧ a₆ = b₆ := by
  have e := fun i => congrArg (fun p => p.coeff i) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X] at e
  exact ⟨by simpa using e 3, by simpa using e 4, by simpa using e 5, by simpa using e 6⟩

theorem gr_targets (γ α β : K) : gr (γ • dblX x n l + α • dblN x n l + β • dblL x n l : A K)
    = κ 0 + κ 0 * T + κ (C γ * l ^ 2) * T ^ 2 + κ (2 * C α * l ^ 3 - 2 * C γ * n ^ 2 * x) * T ^ 3
      + κ (C α * (n ^ 2 * (n ^ 2 - 6 * l * x)) + 3 * C β * l ^ 4) * T ^ 4
      + κ (C β * (l * n ^ 4 - 12 * l ^ 2 * n ^ 2 * x)) * T ^ 5
      + κ (9 * C β * n ^ 4 * x ^ 2) * T ^ 6 := by
  rw [map_add, map_add, gr_smul, gr_smul, gr_smul, gr_dblX, gr_dblN, gr_dblL]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  ring

/-- What is known after a second step is a sum of products, since `1` is known. -/
theorem step_le_mul {R : Type*} [CommRing R] [Algebra K R] {V : Submodule K R} (h1 : (1 : R) ∈ V)
    {w : R} (hw : w ∈ V * V) : V ⊔ Submodule.span K {w} ≤ V * V :=
  sup_le (fun v hv => by simpa using Submodule.mul_mem_mul hv h1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hw)

theorem low_degree {k : ℕ} {V₀ V : Submodule K (A K)} {d : ℕ}
    (h₀ : ∀ f ∈ V₀, (gr f).natDegree ≤ d) (h : ReachSum V₀ k V) :
    ∀ f ∈ V, (gr f).natDegree ≤ 2 ^ k * d :=
  h.bound (fun f => (gr f).natDegree)
    (fun f g => by rw [map_add]; exact Polynomial.natDegree_add_le _ _)
    (fun c f => by rw [gr_smul]; exact Polynomial.natDegree_C_mul_le _ _)
    (fun f g => by rw [map_mul]; exact Polynomial.natDegree_mul_le) h₀

theorem natDegree_inputs : ∀ f ∈ inputs K (Fin 3), (gr f).natDegree ≤ 1 := fun f hf => by
  obtain ⟨c, r, -, e⟩ := gr_inputs hf
  rw [e]; compute_degree

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- `N² (N² - 6 L X)` is not a multiple of a square: at `N = L = 1` it has degree one. -/
theorem not_sq' {q : A K} {k α : K} (h : C k * q ^ 2 = C α * (n ^ 2 * (n ^ 2 - 6 * l * x))) :
    α = 0 := by
  by_contra hα
  have e := congrArg (aeval ![(Polynomial.X : Polynomial K), 1, 1]) h
  simp only [map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X, Polynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e
  have h6 : -(6 * α) ≠ 0 := neg_ne_zero.2
    (mul_ne_zero (fun h => mul_ne_zero h2 h3 (by linear_combination h)) hα)
  have e' : Polynomial.C k * aeval ![(Polynomial.X : Polynomial K), 1, 1] q ^ 2
      = Polynomial.C (-(6 * α)) * Polynomial.X + Polynomial.C α := by
    rw [e]; simp only [map_neg, map_mul, map_ofNat]; ring
  have d := congrArg Polynomial.natDegree e'
  rw [Polynomial.natDegree_linear h6] at d
  by_cases hk : k = 0
  · simp [hk] at d
  · rw [Polynomial.natDegree_C_mul hk, Polynomial.natDegree_pow] at d
    omega

omit h3 in
/-- If `q` times a linear form is `N² X`, then `q` is `N²` or `N X`. -/
theorem factor_of_X {q s : A K} {γ : K} (hs : IsLin s) (hγ : γ ≠ 0)
    (h : q * s = -(2 * C γ * n ^ 2 * x)) : ev 1 1 1 q = ev 1 1 0 q ∧ ev 0 0 1 q = 0 := by
  have hγ2 := mul_ne_zero h2 hγ
  obtain ⟨a, b, rfl⟩ := hs.no_l 1 1 fun t ht => by
    at_pt p := h, 1, 1, t
    rw [ht] at p
    exact hγ2 (by linear_combination p)
  at_pt p := h, 1, 1, 1
  at_pt p' := h, 1, 1, 0
  have hab : a + b ≠ 0 := fun h0 => hγ2 (by linear_combination p - ev 1 1 1 q * h0)
  refine ⟨mul_right_cancel₀ hab (by linear_combination p - p'), ?_⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by simpa [ha] using hab
    have e : q * C b = -(2 * C γ * n * x) :=
      mul_right_cancel₀ n_ne (by rw [ha, map_zero] at h; linear_combination h)
    at_pt p₀ := e, 0, 0, 1
    exact (mul_eq_zero.1 (by linear_combination p₀)).resolve_right hb
  · have hb : b = 0 := by
      at_pt p₀ := h, b, (-a), 0
      exact (mul_eq_zero.1 (by linear_combination p₀)).resolve_left
        (mul_ne_zero hγ2 (pow_ne_zero 2 ha))
    have e : q * C a = -(2 * C γ * n ^ 2) :=
      mul_right_cancel₀ x_ne (by rw [hb, map_zero] at h; linear_combination h)
    at_pt p₀ := e, 0, 0, 1
    exact (mul_eq_zero.1 (by linear_combination p₀)).resolve_right ha

/-- Two steps give no combination of the targets but `X'`, and this determines `q`. -/
theorem two_steps {q : A K} {V : Submodule K (A K)} (h : OneStep q V) {γ α β : K}
    (hm : γ • dblX x n l + α • dblN x n l + β • dblL x n l ∈ V * V) :
    α = 0 ∧ β = 0 ∧ (γ ≠ 0 → ev 1 1 1 q = ev 1 1 0 q ∧ ev 0 0 1 q = 0) := by
  obtain ⟨p₀, p₁, p₂, s, k, hs, e⟩ := h.mul hm
  rw [gr_targets] at e
  obtain ⟨e3, e4, e5, -⟩ := coeff_eq (b₀ := p₀) (b₁ := p₁) (b₂ := p₂) (b₃ := q * s)
    (b₄ := C k * q ^ 2) (b₅ := 0) (b₆ := 0) (e.trans (by simp))
  at_pt p := e5, 0, 1, 1
  obtain rfl : β = 0 := by linear_combination p
  obtain rfl : α = 0 := not_sq' h2 h3 (q := q) (k := k) (by
    rw [map_zero] at e4; linear_combination -e4)
  exact ⟨rfl, rfl, fun hγ => factor_of_X h2 hs hγ (by rw [map_zero] at e3; linear_combination -e3)⟩

omit h3 in
/-- After `q` and `X'` a third step gives neither `N'` nor `L'` nor a combination of them. -/
theorem third_step {q : A K} {V : Submodule K (A K)} (h : OneStep q V)
    (hq : ev 1 1 1 q = ev 1 1 0 q) (hq' : ev 0 0 1 q = 0) {α β : K}
    (hm : α • dblN x n l + β • dblL x n l
      ∈ (V ⊔ Submodule.span K {dblX x n l}) * (V ⊔ Submodule.span K {dblX x n l})) :
    α = 0 ∧ β = 0 := by
  obtain ⟨ρ, y, hy, w, hw, e⟩ : ∃ ρ : K, ∃ y ∈ V, ∃ w ∈ V * V,
      α • dblN x n l + β • dblL x n l = w + y * dblX x n l + ρ • dblX x n l ^ 2 := by
    refine Submodule.mul_induction_on hm (fun f hf g hg => ?_) fun f g hf hg => ?_
    · obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hf
      obtain ⟨c', v', hv', rfl⟩ := mem_step.1 hg
      exact ⟨c * c', c • v' + c' • v, V.add_mem (V.smul_mem _ hv') (V.smul_mem _ hv), v * v',
        Submodule.mul_mem_mul hv hv', by simp only [smul_eq_C_mul, map_mul]; ring⟩
    · obtain ⟨ρ, y, hy, w, hw, rfl⟩ := hf
      obtain ⟨ρ', y', hy', w', hw', rfl⟩ := hg
      exact ⟨ρ + ρ', y + y', V.add_mem hy hy', w + w', Submodule.add_mem _ hw hw', by
        simp only [smul_eq_C_mul, map_add]; ring⟩
  obtain ⟨p₀, p₁, p₂, s, k, hs, ew⟩ := h.mul hw
  obtain ⟨c, r, a, hr, ey⟩ := h y hy
  have e' := gr_targets (0 : K) α β
  rw [zero_smul, zero_add, e, map_add, map_add, map_mul, gr_smul, map_pow, ew, ey, gr_dblX] at e'
  obtain ⟨e3, e4, e5, e6⟩ := coeff_eq (a₀ := p₀) (a₁ := p₁) (a₂ := p₂ + C c * l ^ 2)
    (a₃ := q * s + r * l ^ 2 - 2 * C c * n ^ 2 * x)
    (a₄ := C k * q ^ 2 + C a * q * l ^ 2 - 2 * r * n ^ 2 * x + C ρ * l ^ 4)
    (a₅ := -2 * C a * q * n ^ 2 * x - 4 * C ρ * l ^ 2 * n ^ 2 * x) (a₆ := 4 * C ρ * n ^ 4 * x ^ 2)
    (Eq.trans (by simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring) e')
  -- degree five is a multiple of `X`, which that of `L'` is not
  at_pt p5 := e5, 0, 1, 1
  obtain rfl : β = 0 := by linear_combination -p5
  at_pt p6 := e6, 1, 1, 0
  obtain rfl : ρ = 0 := mul_left_cancel₀ (mul_ne_zero h2 h2) (by linear_combination p6)
  -- the coefficient of `L` in `r` is `3 α` by degree four and `2 α` by degree three
  obtain ⟨r₀, r₁, r₂, rfl⟩ := hr
  at_pt p5' := e5, 1, 1, 1
  at_pt p4 := e4, 1, 1, 1
  at_pt p4' := e4, 1, 1, 0
  at_pt p3 := e3, 0, 0, 1
  rw [hq] at p5' p4
  rw [hq'] at p3
  refine ⟨mul_left_cancel₀ (mul_ne_zero h2 h2) ?_, rfl⟩
  linear_combination 2 * p4 - 2 * p4' + p5' + 4 * p3

/-- For a scale that is not constant every combination of the targets has degree five or more. -/
theorem natDegree_comb {u : A K} (hd : 1 ≤ (gr u).natDegree) {γ α β : K}
    (h : (gr (comb u γ α β)).natDegree < 3 + 2 * (gr u).natDegree) : γ = 0 ∧ α = 0 ∧ β = 0 := by
  obtain ⟨dX, dN, dL⟩ := natDegree_targets h2 h3 (K := K)
  have hU : gr u ≠ 0 := fun h0 => by simp [h0] at hd
  have term : ∀ (c : K) (k m : ℕ) (p : A K), (gr p).natDegree = m + 1 →
      (gr (c • (u ^ k * p))).natDegree ≤ k * (gr u).natDegree + (m + 1) ∧
      (c ≠ 0 → (gr (c • (u ^ k * p))).natDegree = k * (gr u).natDegree + (m + 1)) := by
    intro c k m p hp
    have hp0 : gr p ≠ 0 := fun h0 => by simp [h0] at hp
    have e : (gr u ^ k * gr p).natDegree = k * (gr u).natDegree + (m + 1) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero k hU) hp0, Polynomial.natDegree_pow, hp]
    rw [gr_smul, map_mul, map_pow]
    exact ⟨e ▸ Polynomial.natDegree_C_mul_le _ _,
      fun hc => by rw [Polynomial.natDegree_C_mul (C_ne_zero.2 hc), e]⟩
  obtain ⟨l₁, e₁⟩ := term γ 2 2 _ dX
  obtain ⟨l₂, e₂⟩ := term α 3 3 _ dN
  obtain ⟨-, e₃⟩ := term β 4 5 _ dL
  have hβ : β = 0 := by
    by_contra hβ
    rw [comb, map_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt, e₃ hβ] at h
    · omega
    · rw [e₃ hβ, map_add]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
  subst hβ
  have hα : α = 0 := by
    by_contra hα
    rw [comb, zero_smul, add_zero, map_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt
      (by rw [e₂ hα]; omega), e₂ hα] at h
    omega
  subst hα
  refine ⟨?_, rfl, rfl⟩
  by_contra hγ
  rw [comb, zero_smul, zero_smul, add_zero, add_zero, e₁ hγ] at h
  omega

omit h2 h3 in
theorem eq_C_of_natDegree {u : A K} (hd : (gr u).natDegree = 0) : ∃ c, u = C c := by
  obtain ⟨⟨c, hc⟩, -⟩ := gr_low u
  exact ⟨c, by rw [← eval_one_gr u, Polynomial.eq_C_of_natDegree_eq_zero hd, hc, Polynomial.eval_C]⟩

/-- Two steps give no combination of the scaled targets but the first; if they give it, a third
step gives no combination of the other two. -/
theorem three_steps {u : A K} (hu : u ≠ 0) {V₂ V₃ : Submodule K (A K)}
    (h : ReachSum (inputs K (Fin 3)) 2 V₂) (h' : ReachSum V₂ 1 V₃) {γ α β : K}
    (hm : comb u γ α β ∈ V₂) :
    α = 0 ∧ β = 0 ∧ (γ ≠ 0 → ∀ α β : K, comb u 0 α β ∈ V₃ → α = 0 ∧ β = 0) := by
  rcases Nat.eq_zero_or_pos (gr u).natDegree with hd | hd
  · obtain ⟨c, rfl⟩ := eq_C_of_natDegree hd
    have hc : c ≠ 0 := fun h0 => hu (by rw [h0, map_zero])
    have ec : ∀ γ α β : K, comb (C c) γ α β = (γ * c ^ 2) • dblX x n l + (α * c ^ 3) • dblN x n l
        + (β * c ^ 4) • dblL x n l := fun γ α β => by
      simp only [comb, smul_eq_C_mul, map_mul, map_pow]; ring
    have fin : ∀ {α : K} {i : ℕ}, α * c ^ i = 0 → α = 0 := fun h =>
      (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hc)
    obtain ⟨V₁, w, h₁, hw, rfl⟩ := h.succ_inv
    obtain ⟨q, hq⟩ := exists_oneStep h₁
    rw [ec] at hm
    obtain ⟨hα, hβ, hγ⟩ := two_steps h2 h3 hq (step_le_mul (h₁.base_le one_mem_inputs) hw hm)
    refine ⟨fin hα, fin hβ, fun hγ0 α' β' hm' => ?_⟩
    have hγc := mul_ne_zero hγ0 (pow_ne_zero 2 hc)
    rw [hα, hβ, zero_smul, zero_smul, add_zero, add_zero, Submodule.smul_mem_iff _ hγc] at hm
    have le := step_le hm fun hX => by
      have := low_degree natDegree_inputs h₁ _ hX
      rw [(natDegree_targets h2 h3).1] at this
      omega
    obtain ⟨W, w', h₀, hw', rfl⟩ := h'.succ_inv
    obtain rfl := h₀.zero_inv
    have hm'' := step_le_mul (h.base_le one_mem_inputs) hw' hm'
    rw [ec, zero_mul, zero_smul, zero_add] at hm''
    obtain ⟨e₁, e₂⟩ := third_step h2 hq (hγ hγc).1 (hγ hγc).2 (mul_le_mul' le le hm'')
    exact ⟨fin e₁, fin e₂⟩
  · have := low_degree natDegree_inputs h _ hm
    obtain ⟨rfl, rfl, rfl⟩ := natDegree_comb h2 h3 hd (γ := γ) (α := α) (β := β) (by omega)
    exact ⟨rfl, rfl, fun h => absurd rfl h⟩

theorem four_steps_le {u : A K} (hu : u ≠ 0) {k : ℕ} {V : Submodule K (A K)}
    (h : ReachSum (inputs K (Fin 3)) k V) (hX : u ^ 2 * dblX x n l ∈ V)
    (hN : u ^ 3 * dblN x n l ∈ V) : 4 ≤ k := by
  by_contra hk
  obtain ⟨W, hW, le⟩ := h.pad (j := 2 + 1) (by omega)
  obtain ⟨V₂, h₂, h'⟩ := hW.split
  obtain ⟨c, hc, hm⟩ := h'.exists_relation (m := 2) (by omega)
    ![u ^ 2 * dblX x n l, u ^ 3 * dblN x n l] (fun i => by fin_cases i <;> simp [le hX, le hN])
  obtain ⟨hα, -, hγ⟩ := three_steps h2 h3 hu h₂ h' (γ := c 0) (α := c 1) (β := 0)
    (by simpa [comb] using hm)
  have := hγ (fun h0 => hc (by ext i; fin_cases i <;> simp [h0, hα])) 1 0
    (by simpa [comb] using le hN)
  simp at this

theorem five_steps_le {u : A K} (hu : u ≠ 0) {k : ℕ} {V : Submodule K (A K)}
    (h : ReachSum (inputs K (Fin 3)) k V) (hX : u ^ 2 * dblX x n l ∈ V)
    (hN : u ^ 3 * dblN x n l ∈ V) (hL : u ^ 4 * dblL x n l ∈ V) : 5 ≤ k := by
  by_contra hk
  obtain ⟨W, hW, le⟩ := h.pad (j := 2 + 2) (by omega)
  obtain ⟨V₂, h₂, h'⟩ := hW.split
  obtain ⟨V₃, h₃, h''⟩ := ReachSum.split (i := 1) (k := 1) h'
  obtain ⟨c, hc, hm⟩ := h'.exists_relation (m := 3) (by omega)
    ![u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l]
    (fun i => by fin_cases i <;> simp [le hX, le hN, le hL])
  obtain ⟨hα, hβ, hγ⟩ := three_steps h2 h3 hu h₂ h₃ (γ := c 0) (α := c 1) (β := c 2)
    (by simpa [comb, Fin.sum_univ_three] using hm)
  obtain ⟨d, hd, hm'⟩ := h''.exists_relation (m := 2) (by omega)
    ![u ^ 3 * dblN x n l, u ^ 4 * dblL x n l] (fun i => by fin_cases i <;> simp [le hN, le hL])
  have := hγ (fun h0 => hc (by ext i; fin_cases i <;> simp [h0, hα, hβ])) (d 0) (d 1)
    (by simpa [comb] using hm')
  exact hd (by ext i; fin_cases i <;> simp [this.1, this.2])

end Three

end NistP.LowerBound

import Mathlib
/-! Basic notions: expectation, order, projectors, unitaries, the ridge filter. -/
open scoped InnerProductSpace
open LinearMap Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

scoped postfix:max "†" => LinearMap.adjoint

/-- The expectation ⟨χ|X|χ⟩ (real part). -/
def ev (X : E →ₗ[ℂ] E) (χ : E) : ℝ := (⟪χ, X χ⟫_ℂ).re

/-- Operator order as an order of quadratic forms. -/
def Le (X Y : E →ₗ[ℂ] E) : Prop := ∀ χ, ev X χ ≤ ev Y χ
scoped infix:50 " ≼ " => Le

structure Pos (X : E →ₗ[ℂ] E) : Prop where
  sym : X.IsSymmetric
  nonneg : ∀ χ, 0 ≤ ev X χ

structure Proj (P : E →ₗ[ℂ] E) : Prop where
  sym : P.IsSymmetric
  idem : P * P = P

structure Uni (U : E →ₗ[ℂ] E) : Prop where
  left : U† * U = 1
  right : U * U† = 1

theorem nsq (y : E) : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
theorem re_symm (x y : E) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]
theorem nadd (x y : E) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
  norm_add_sq (𝕜 := ℂ) x y
theorem nsub (x y : E) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
  norm_sub_sq (𝕜 := ℂ) x y
theorem nsmul (c : ℝ) (x : E) : ‖(c : ℂ) • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem re_smul_right (c : ℝ) (x y : E) : (⟪x, (c : ℂ) • y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re := by
  rw [inner_smul_right, Complex.re_ofReal_mul]
theorem re_smul_left (c : ℝ) (x y : E) : (⟪(c : ℂ) • x, y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re := by
  rw [re_symm, re_smul_right, re_symm]
theorem re_le (x y : E) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ := re_inner_le_norm (𝕜 := ℂ) x y
theorem two_re (x y : E) {c : ℝ} (hc : 0 < c) : 2 * (⟪x, y⟫_ℂ).re ≤ ‖x‖ ^ 2 / c + c * ‖y‖ ^ 2 := by
  have h := re_le x y
  have : 0 ≤ (‖x‖ - c * ‖y‖) ^ 2 / c := by positivity
  have e : (‖x‖ - c * ‖y‖) ^ 2 / c = ‖x‖ ^ 2 / c + c * ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) := by
    field_simp; ring
  linarith

@[simp] theorem ev_add (X Y : E →ₗ[ℂ] E) (χ : E) : ev (X + Y) χ = ev X χ + ev Y χ := by
  simp [ev, inner_add_right]
@[simp] theorem ev_sub (X Y : E →ₗ[ℂ] E) (χ : E) : ev (X - Y) χ = ev X χ - ev Y χ := by
  simp [ev, inner_sub_right]
@[simp] theorem ev_smul (c : ℝ) (X : E →ₗ[ℂ] E) (χ : E) : ev ((c : ℂ) • X) χ = c * ev X χ := by
  simp only [ev, LinearMap.smul_apply, re_smul_right]
@[simp] theorem ev_one (χ : E) : ev 1 χ = ‖χ‖ ^ 2 := nsq χ
@[simp] theorem ev_zero (χ : E) : ev 0 χ = 0 := by simp [ev]
@[simp] theorem ev_zero' (X : E →ₗ[ℂ] E) : ev X 0 = 0 := by simp [ev]
theorem ev_sum {ι : Type*} (s : Finset ι) (X : ι → E →ₗ[ℂ] E) (χ : E) :
    ev (∑ i ∈ s, X i) χ = ∑ i ∈ s, ev (X i) χ := by
  simp [ev, LinearMap.sum_apply, inner_sum]
theorem ev_vsmul (X : E →ₗ[ℂ] E) (c : ℝ) (χ : E) : ev X ((c : ℂ) • χ) = c ^ 2 * ev X χ := by
  simp only [ev, map_smul, re_smul_right, re_smul_left]; ring
theorem ev_conj (J : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (χ : E) : ev (J† ∘ₗ Y ∘ₗ J) χ = ev Y (J χ) := by
  simp [ev, adjoint_inner_right]
theorem ev_conj' (J : E →ₗ[ℂ] F) (X : E →ₗ[ℂ] E) (ψ : F) : ev (J ∘ₗ X ∘ₗ J†) ψ = ev X (J† ψ) := by
  simp [ev, adjoint_inner_left]
theorem ev_gram (S : F →ₗ[ℂ] E) (χ : E) : ev (S ∘ₗ S†) χ = ‖S† χ‖ ^ 2 := by
  rw [← nsq]; simp only [ev, comp_apply, adjoint_inner_left]
theorem ev_gram' (J : E →ₗ[ℂ] F) (χ : E) : ev (J† ∘ₗ J) χ = ‖J χ‖ ^ 2 := by
  rw [← nsq]; simp only [ev, comp_apply, adjoint_inner_right]
theorem ev_sandwich {P : E →ₗ[ℂ] E} (hP : P.IsSymmetric) (X : E →ₗ[ℂ] E) (χ : E) :
    ev (P * X * P) χ = ev X (P χ) := by
  simp only [ev, Module.End.mul_apply, ← hP χ]

/-- On self-adjoint operators the order is the Loewner order. -/
theorem le_iff_loewner {X Y : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric) :
    X ≼ Y ↔ X ≤ Y := by
  rw [LinearMap.le_def]
  constructor
  · intro h
    refine ⟨hY.sub hX, fun x => ?_⟩
    have := h x
    have e : ev (Y - X) x = RCLike.re ⟪(Y - X) x, x⟫_ℂ := re_symm _ _
    rw [← e, ev_sub]; linarith
  · intro h x
    have := h.2 x
    have e : ev (Y - X) x = RCLike.re ⟪(Y - X) x, x⟫_ℂ := re_symm _ _
    rw [← e, ev_sub] at this; linarith

theorem sym_adj {X : E →ₗ[ℂ] E} (h : X.IsSymmetric) : X† = X := h.adjoint_eq
theorem sym_of_adj {X : E →ₗ[ℂ] E} (h : X† = X) : X.IsSymmetric := fun x y => by
  rw [← adjoint_inner_right, h]
theorem adj_mul (X Y : E →ₗ[ℂ] E) : (X * Y)† = Y† * X† := adjoint_comp X Y
theorem adj_one : (1 : E →ₗ[ℂ] E)† = 1 := sym_adj fun _ _ => rfl
theorem sym_one : (1 : E →ₗ[ℂ] E).IsSymmetric := fun _ _ => rfl
theorem sym_rsmul {X : E →ₗ[ℂ] E} (h : X.IsSymmetric) (c : ℝ) : ((c : ℂ) • X).IsSymmetric :=
  h.smul (Complex.conj_ofReal c)
theorem sym_conj (J : E →ₗ[ℂ] F) {Y : F →ₗ[ℂ] F} (h : Y.IsSymmetric) :
    (J† ∘ₗ Y ∘ₗ J).IsSymmetric := fun x y => by
  simp only [comp_apply, adjoint_inner_left, adjoint_inner_right, h (J x)]
theorem sym_conj' (J : E →ₗ[ℂ] F) {X : E →ₗ[ℂ] E} (h : X.IsSymmetric) :
    (J ∘ₗ X ∘ₗ J†).IsSymmetric := fun x y => by
  simp only [comp_apply]
  rw [← adjoint_inner_right, h, adjoint_inner_left]
theorem comm_adj {X A : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (h : X * A = A * X) : X * A† = A† * X := by
  have := congrArg LinearMap.adjoint h
  rw [adj_mul, adj_mul, sym_adj hX] at this
  exact this.symm

theorem Pos.gram (S : F →ₗ[ℂ] E) : Pos (S ∘ₗ S†) :=
  ⟨sym_conj' S sym_one, fun χ => by rw [ev_gram]; positivity⟩
theorem Pos.zero : Pos (0 : E →ₗ[ℂ] E) := ⟨IsSymmetric.zero, fun _ => by simp⟩
theorem Pos.add {X Y : E →ₗ[ℂ] E} (h : Pos X) (k : Pos Y) : Pos (X + Y) :=
  ⟨h.sym.add k.sym, fun χ => by rw [ev_add]; linarith [h.nonneg χ, k.nonneg χ]⟩
theorem Pos.smul {X : E →ₗ[ℂ] E} (h : Pos X) {c : ℝ} (hc : 0 ≤ c) : Pos ((c : ℂ) • X) :=
  ⟨sym_rsmul h.sym c, fun χ => by rw [ev_smul]; exact mul_nonneg hc (h.nonneg χ)⟩
theorem Pos.sum {ι : Type*} (s : Finset ι) {X : ι → E →ₗ[ℂ] E} (h : ∀ i ∈ s, Pos (X i)) :
    Pos (∑ i ∈ s, X i) :=
  Finset.sum_induction _ Pos (fun _ _ => Pos.add) Pos.zero h
theorem Pos.conj (J : E →ₗ[ℂ] F) {Y : F →ₗ[ℂ] F} (h : Pos Y) : Pos (J† ∘ₗ Y ∘ₗ J) :=
  ⟨sym_conj J h.sym, fun χ => by rw [ev_conj]; exact h.nonneg _⟩
theorem Pos.conj' (J : E →ₗ[ℂ] F) {X : E →ₗ[ℂ] E} (h : Pos X) : Pos (J ∘ₗ X ∘ₗ J†) :=
  ⟨sym_conj' J h.sym, fun χ => by rw [ev_conj']; exact h.nonneg _⟩
theorem Pos.sandwich {P X : E →ₗ[ℂ] E} (hP : P.IsSymmetric) (h : Pos X) : Pos (P * X * P) :=
  ⟨fun x y => by simp only [Module.End.mul_apply]; rw [hP, h.sym, hP],
   fun χ => by rw [ev_sandwich hP]; exact h.nonneg _⟩

namespace Proj
variable {P Q : E →ₗ[ℂ] E}
theorem ap (h : Proj P) (x : E) : P (P x) = P x := congrArg (· x) (congrArg DFunLike.coe h.idem)
theorem ev_eq (h : Proj P) (χ : E) : ev P χ = ‖P χ‖ ^ 2 := by
  rw [← nsq, h.sym, h.ap]; rfl
theorem pos (h : Proj P) : Pos P := ⟨h.sym, fun χ => by rw [h.ev_eq]; positivity⟩
theorem one : Proj (1 : E →ₗ[ℂ] E) := ⟨sym_one, mul_one _⟩
theorem zero : Proj (0 : E →ₗ[ℂ] E) := ⟨IsSymmetric.zero, mul_zero _⟩
theorem compl (h : Proj P) : Proj (1 - P) :=
  ⟨sym_one.sub h.sym, by rw [mul_sub, sub_mul, sub_mul, h.idem]; simp⟩
theorem pyth (h : Proj P) (χ : E) : ‖P χ‖ ^ 2 + ‖(1 - P) χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  rw [← h.ev_eq, ← h.compl.ev_eq]; simp
theorem le (h : Proj P) (χ : E) : ‖P χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
  rw [← h.pyth χ]; exact le_add_of_nonneg_right (by positivity)
theorem le' (h : Proj P) (χ : E) : ‖P χ‖ ≤ ‖χ‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h.le χ)
theorem mul (h : Proj P) (k : Proj Q) (c : P * Q = Q * P) : Proj (P * Q) :=
  ⟨sym_of_adj (by rw [adj_mul, sym_adj h.sym, sym_adj k.sym, c]), by
    calc P * Q * (P * Q) = P * (Q * P) * Q := by noncomm_ring
      _ = (P * P) * (Q * Q) := by rw [← c]; noncomm_ring
      _ = P * Q := by rw [h.idem, k.idem]⟩
theorem ite (h : Proj P) (p : Prop) [Decidable p] : Proj (if p then P else 0) := by
  split_ifs; exacts [h, zero]
/-- P ≤ Q for projectors with Q P = P. -/
theorem le_of (h : Proj P) (k : Proj Q) (c : Q * P = P) (χ : E) : ‖P χ‖ ^ 2 ≤ ‖Q χ‖ ^ 2 := by
  have c' : P * Q = P := by
    have := congrArg LinearMap.adjoint c
    rwa [adj_mul, sym_adj h.sym, sym_adj k.sym] at this
  have : P χ = P (Q χ) := by rw [← Module.End.mul_apply, c']
  rw [this]; exact h.le _
theorem split (h : Proj P) (a b : E) : ‖P a + (1 - P) b‖ ^ 2 = ‖P a‖ ^ 2 + ‖(1 - P) b‖ ^ 2 := by
  rw [nadd, h.sym]; simp [h.ap]
end Proj

/-- A family of mutually orthogonal projectors. -/
structure Orth {ι : Type*} (V : ι → E →ₗ[ℂ] E) : Prop where
  proj : ∀ i, Proj (V i)
  orth : ∀ i j, i ≠ j → V i * V j = 0

theorem Orth.mul_sum {ι : Type*} [DecidableEq ι] {V : ι → E →ₗ[ℂ] E} (h : Orth V) (s t : Finset ι) :
    (∑ i ∈ s, V i) * (∑ i ∈ t, V i) = ∑ i ∈ s ∩ t, V i := by
  rw [Finset.sum_mul_sum]
  have : ∀ i ∈ s, ∑ j ∈ t, V i * V j = if i ∈ t then V i else 0 := fun i _ => by
    rw [← Finset.sum_ite_eq t i (fun _ => V i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with e
    · subst e; exact (h.proj i).idem
    · exact h.orth i j e
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
theorem Orth.sum {ι : Type*} {V : ι → E →ₗ[ℂ] E} (h : Orth V) (s : Finset ι) :
    Proj (∑ i ∈ s, V i) := by
  classical
  exact ⟨(Pos.sum s fun i _ => (h.proj i).pos).sym, by rw [h.mul_sum, Finset.inter_self]⟩
theorem Orth.norm_sum {ι : Type*} {V : ι → E →ₗ[ℂ] E} (h : Orth V) (s : Finset ι) (χ : E) :
    ‖(∑ i ∈ s, V i) χ‖ ^ 2 = ∑ i ∈ s, ‖V i χ‖ ^ 2 := by
  rw [← (h.sum s).ev_eq, ev_sum]; exact Finset.sum_congr rfl fun i _ => (h.proj i).ev_eq χ
theorem Orth.sum_le {ι : Type*} {V : ι → E →ₗ[ℂ] E} (h : Orth V) (s : Finset ι) (χ : E) :
    ∑ i ∈ s, ‖V i χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
  rw [← h.norm_sum]; exact (h.sum s).le χ
/-- A projector that commutes with H: ⟨Nψ|H|Nψ⟩ = ⟨ψ|NH|ψ⟩. -/
theorem ev_comm {N H : E →ₗ[ℂ] E} (hN : Proj N) (c : N * H = H * N) (ψ : E) :
    ev H (N ψ) = ev (N * H) ψ := by
  rw [← ev_sandwich hN.sym, mul_assoc, ← c, ← mul_assoc, hN.idem]

namespace Uni
variable {U W : E →ₗ[ℂ] E}
theorem one : Uni (1 : E →ₗ[ℂ] E) := ⟨by rw [adj_one, mul_one], by rw [adj_one, mul_one]⟩
theorem mul (h : Uni U) (k : Uni W) : Uni (U * W) :=
  ⟨by rw [adj_mul, mul_assoc, ← mul_assoc U†, h.left, one_mul, k.left],
   by rw [adj_mul, mul_assoc, ← mul_assoc W, k.right, one_mul, h.right]⟩
theorem adj (h : Uni U) : Uni U† := ⟨by rw [adjoint_adjoint, h.right], by rw [adjoint_adjoint, h.left]⟩
theorem norm (h : Uni U) (x : E) : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← ev_gram']; show ev (U† * U) x = _; rw [h.left, ev_one]
theorem pow (h : Uni U) (n : ℕ) : Uni (U ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem refl {P : E →ₗ[ℂ] E} (h : Proj P) : Uni (1 - 2 * P) := by
  have s : (1 - 2 * P)† = 1 - 2 * P := by
    rw [two_mul]; exact sym_adj (sym_one.sub (h.sym.add h.sym))
  have e : (1 - 2 * P) * (1 - 2 * P) = 1 := by
    calc (1 - 2 * P) * (1 - 2 * P) = 1 - 4 * P + 4 * (P * P) := by noncomm_ring
      _ = 1 := by rw [h.idem]; noncomm_ring
  exact ⟨by rw [s, e], by rw [s, e]⟩
theorem neg (h : Uni U) : Uni (-U) := ⟨by simpa using h.left, by simpa using h.right⟩
end Uni

/-- The frame X ↦ A X A†. -/
def fr (A X : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := A * X * A†
theorem fr_mul {A : E →ₗ[ℂ] E} (h : Uni A) (X Y : E →ₗ[ℂ] E) : fr A X * fr A Y = fr A (X * Y) := by
  calc fr A X * fr A Y = A * X * (A† * A) * Y * A† := by unfold fr; noncomm_ring
    _ = _ := by rw [h.left]; unfold fr; noncomm_ring
theorem fr_fix {A D : E →ₗ[ℂ] E} (h : Uni A) (c : D * A = A * D) : fr A D = D := by
  unfold fr; rw [← c, mul_assoc, h.right, mul_one]
theorem fr_proj {A P : E →ₗ[ℂ] E} (h : Uni A) (k : Proj P) : Proj (fr A P) :=
  ⟨sym_conj' A k.sym, by rw [fr_mul h, k.idem]⟩
theorem fr_norm {A : E →ₗ[ℂ] E} (h : Uni A) (X : E →ₗ[ℂ] E) (x : E) :
    ‖fr A X x‖ ^ 2 = ‖X (A† x)‖ ^ 2 := h.norm _
theorem fr_comm {A D X : E →ₗ[ℂ] E} (h : Uni A) (c : D * A = A * D) (k : D * X = X * D) :
    D * fr A X = fr A X * D := by
  calc D * fr A X = fr A D * fr A X := by rw [fr_fix h c]
    _ = fr A X * fr A D := by rw [fr_mul h, fr_mul h, k]
    _ = _ := by rw [fr_fix h c]

/-! ### The ridge operator -/

/-- The operator τ (X + τ)⁻¹. -/
def ridge (τ : ℝ) (X : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (τ : ℂ) • Ring.inverse (X + (τ : ℂ) • 1)

section ridge
variable {τ : ℝ} {X : E →ₗ[ℂ] E}
theorem shift_unit (hX : Pos X) (hτ : 0 < τ) : IsUnit (X + (τ : ℂ) • (1 : E →ₗ[ℂ] E)) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have e : ev (X + (τ : ℂ) • (1 : E →ₗ[ℂ] E)) x = 0 := by rw [ev, hx]; simp
  rw [ev_add, ev_smul, ev_one] at e
  have h1 := hX.nonneg x
  have h2 : τ * ‖x‖ ^ 2 ≤ 0 := by linarith
  have h3 : ‖x‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hτ hc]
  have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  exact norm_eq_zero.1 this
theorem shift_ridge (hX : Pos X) (hτ : 0 < τ) :
    (X + (τ : ℂ) • 1) * ridge τ X = (τ : ℂ) • 1 := by
  rw [ridge, mul_smul_comm, Ring.mul_inverse_cancel _ (shift_unit hX hτ)]
theorem ridge_shift (hX : Pos X) (hτ : 0 < τ) :
    ridge τ X * (X + (τ : ℂ) • 1) = (τ : ℂ) • 1 := by
  rw [ridge, smul_mul_assoc, Ring.inverse_mul_cancel _ (shift_unit hX hτ)]
theorem ridge_eq (hX : Pos X) (hτ : 0 < τ) (χ : E) :
    χ = ridge τ X χ + ((τ⁻¹ : ℝ) : ℂ) • X (ridge τ X χ) := by
  have h : X (ridge τ X χ) + (τ : ℂ) • ridge τ X χ = (τ : ℂ) • χ :=
    congrArg (· χ) (congrArg DFunLike.coe (shift_ridge hX hτ))
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [eq_sub_of_add_eq h, smul_sub, smul_smul, smul_smul]
  simp [hτ']
theorem ridge_comm (hX : Pos X) (hτ : 0 < τ) {A : E →ₗ[ℂ] E} (c : A * X = X * A) :
    A * ridge τ X = ridge τ X * A := by
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have c' : A * (X + (τ : ℂ) • 1) = (X + (τ : ℂ) • 1) * A := by
    rw [mul_add, add_mul, c]; simp
  have : (τ : ℂ) • (A * ridge τ X) = (τ : ℂ) • (ridge τ X * A) := by
    calc (τ : ℂ) • (A * ridge τ X) = (ridge τ X * (X + (τ : ℂ) • 1)) * A * ridge τ X := by
          rw [ridge_shift hX hτ]; simp
      _ = ridge τ X * A * ((X + (τ : ℂ) • 1) * ridge τ X) := by
          rw [mul_assoc (ridge τ X), ← c']; noncomm_ring
      _ = _ := by rw [shift_ridge hX hτ]; simp
  exact smul_right_injective _ hτ' this
theorem ridge_val (hX : Pos X) (hτ : 0 < τ) (χ : E) :
    ev (ridge τ X) χ = ‖ridge τ X χ‖ ^ 2 + ev X (ridge τ X χ) / τ := by
  rw [ev, re_symm]
  nth_rw 2 [ridge_eq hX hτ χ]
  rw [inner_add_right, Complex.add_re, nsq, re_smul_right, ev]; ring
theorem ridge_pos (hX : Pos X) (hτ : 0 < τ) : Pos (ridge τ X) := by
  refine ⟨fun x y => ?_, fun χ => ?_⟩
  · nth_rw 1 [ridge_eq hX hτ y]
    nth_rw 2 [ridge_eq hX hτ x]
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, hX.sym (ridge τ X x)]
  · rw [ridge_val hX hτ]; have := hX.nonneg (ridge τ X χ); positivity
/-- Dual form: every η gives a lower bound. -/
theorem ridge_dual (hX : Pos X) (hτ : 0 < τ) (χ η : E) :
    2 * (⟪η, χ⟫_ℂ).re - ‖η‖ ^ 2 - ev X η / τ ≤ ev (ridge τ X) χ := by
  set r := ridge τ X χ with hr
  have h0 := hX.nonneg (η - r)
  have e1 : ev X (η - r) = ev X η - 2 * (⟪η, X r⟫_ℂ).re + ev X r := by
    simp only [ev, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]
    rw [← hX.sym r η, re_symm (X r) η]; ring
  have e2 : (⟪η, χ⟫_ℂ).re = (⟪η, r⟫_ℂ).re + (⟪η, X r⟫_ℂ).re / τ := by
    nth_rw 1 [ridge_eq hX hτ χ]
    rw [inner_add_right, Complex.add_re, re_smul_right]; ring
  have e3 := nsub η r
  have h1 : 0 ≤ ev X (η - r) / τ := div_nonneg h0 hτ.le
  rw [ridge_val hX hτ, e2]
  rw [e1, add_div, sub_div, mul_div_assoc] at h1
  nlinarith [sq_nonneg ‖η - r‖]
theorem ridge_dual_eq (hX : Pos X) (hτ : 0 < τ) (χ : E) :
    ev (ridge τ X) χ = 2 * (⟪ridge τ X χ, χ⟫_ℂ).re - ‖ridge τ X χ‖ ^ 2 - ev X (ridge τ X χ) / τ := by
  have := ridge_val hX hτ χ
  have e : (⟪ridge τ X χ, χ⟫_ℂ).re = ev (ridge τ X) χ := re_symm _ _
  rw [e]; linarith
theorem ridge_anti {Y : E →ₗ[ℂ] E} (hX : Pos X) (hY : Pos Y) (hτ : 0 < τ) (h : Y ≼ X) :
    ridge τ X ≼ ridge τ Y := fun χ => by
  have := ridge_dual hY hτ χ (ridge τ X χ)
  have h2 : ev Y (ridge τ X χ) / τ ≤ ev X (ridge τ X χ) / τ := by gcongr; exact h _
  rw [ridge_dual_eq hX hτ]; linarith
theorem ridge_le (hX : Pos X) (hτ : 0 < τ) (S : F →ₗ[ℂ] E) (h : S ∘ₗ S† ≼ X) (χ : E) (ξ : F) :
    ev (ridge τ X) χ ≤ ‖χ - S ξ‖ ^ 2 + τ * ‖ξ‖ ^ 2 := by
  set r := ridge τ X χ with hr
  have h1 := two_re r (χ - S ξ) one_pos
  have h2 := two_re (S† r) ξ hτ
  have h3 : ‖S† r‖ ^ 2 / τ ≤ ev X r / τ := by gcongr; rw [← ev_gram]; exact h r
  rw [adjoint_inner_left] at h2
  rw [inner_sub_right, Complex.sub_re] at h1
  rw [ridge_dual_eq hX hτ]; linarith
theorem ridge_attain (hτ : 0 < τ) (S : F →ₗ[ℂ] E) (χ : E) :
    ∃ ξ : F, ev (ridge τ (S ∘ₗ S†)) χ = ‖χ - S ξ‖ ^ 2 + τ * ‖ξ‖ ^ 2 := by
  set r := ridge τ (S ∘ₗ S†) χ with hr
  refine ⟨((τ⁻¹ : ℝ) : ℂ) • S† r, ?_⟩
  have e : χ - S (((τ⁻¹ : ℝ) : ℂ) • S† r) = r := by
    rw [sub_eq_iff_eq_add, map_smul]; exact ridge_eq (Pos.gram S) hτ χ
  rw [e, ridge_val (Pos.gram S) hτ, ev_gram, nsmul, ← hr]; field_simp
theorem ridge_le_one (hX : Pos X) (hτ : 0 < τ) (χ : E) : ev (ridge τ X) χ ≤ ‖χ‖ ^ 2 := by
  simpa using ridge_le hX hτ (0 : E →ₗ[ℂ] E) (fun x => by simpa using hX.nonneg x) χ 0
end ridge
attribute [irreducible] ridge

end QuantumRewinding

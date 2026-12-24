import HelpersCores.Wire.Statement.Game
import HelpersCores.Proof.Values
/-! # Points from a value and named points -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Polynomial
variable {k ι M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {pt : ι → k} {C : Finset ι} {h : ℕ}

theorem nodes_inj (inj : Injective pt) (ne : ∀ a, pt a ≠ 0) : Injective fun o : Option ι => o.elim 0 pt := by
  rintro (_ | a) (_ | b) e
  exacts [rfl, absurd e.symm (ne b), absurd e (ne a), congrArg some (inj e)]
variable (pt C h) in
/-- The coefficients of the sharing. -/
def fit (v : M) (ν : ι → M) (e : Fin (h + 1)) : M := ∑ o ∈ insertNone C, (Lagrange.basis (insertNone C) (·.elim 0 pt) o).coeff e • o.elim v ν
variable (inj : Injective pt) (ne : ∀ a, pt a ≠ 0)
include inj ne
theorem fit_at (hC : #C = h) (v : M) (ν : ι → M) (x : k) :
    pointAt (fit pt C h v ν) x = ∑ o ∈ insertNone C, (Lagrange.basis (insertNone C) (·.elim 0 pt) o).eval x • o.elim v ν := by
  simp only [pointAt, fit, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun o ho => ?_
  rw [← sum_smul, eval_eq_sum_range' (n := h + 1) (by rw [Lagrange.natDegree_basis (nodes_inj inj ne).injOn ho, card_insertNone, hC]; omega), sum_range]
  simp only [mul_comm]
theorem at_node {o₀ : Option ι} (h₀ : o₀ ∈ insertNone C) (f : Option ι → M) :
    ∑ o ∈ insertNone C, (Lagrange.basis (insertNone C) (·.elim 0 pt) o).eval (o₀.elim 0 pt) • f o = f o₀ := by
  rw [sum_eq_single_of_mem o₀ h₀ fun o _ e => by rw [Lagrange.eval_basis_of_ne (v := (·.elim 0 pt)) e h₀, zero_smul], Lagrange.eval_basis_self (nodes_inj inj ne).injOn h₀, one_smul]
theorem point_fit (hC : #C = h) (v : M) (ν : ι → M) (a : ι) : point pt C v ν a = pointAt (fit pt C h v ν) (pt a) := (fit_at inj ne hC v ν _).symm
theorem fit_zero (hC : #C = h) (v : M) (ν : ι → M) : fit pt C h v ν 0 = v := by
  have := (fit_at inj ne hC v ν 0).trans (at_node inj ne (o₀ := none) none_mem_insertNone _)
  simpa [pointAt, Fin.sum_univ_succ] using this
theorem point_named {a : ι} (ha : a ∈ C) (v : M) (ν : ι → M) : point pt C v ν a = ν a := at_node inj ne (o₀ := some a) (some_mem_insertNone.2 ha) _
theorem point_const (v : M) (a : ι) : point pt C v (fun _ => v) a = v := by
  have : ∀ o : Option ι, o.elim v (fun _ => v) = v := by rintro (_ | _) <;> rfl
  simp only [point, this, ← sum_smul, ← eval_finsetSum, Lagrange.sum_basis (nodes_inj inj ne).injOn ⟨none, none_mem_insertNone⟩, eval_one, one_smul]
omit inj ne in
theorem point_map (φ : M →ₗ[k] N) (v : M) (ν : ι → M) (a : ι) : φ (point pt C v ν a) = point pt C (φ v) (fun c => φ (ν c)) a := by
  simp only [point, map_sum, map_smul]; exact sum_congr rfl fun o _ => by cases o <;> rfl
omit inj ne in
theorem point_sub (v v' : M) (ν ν' : ι → M) (a : ι) : point pt C (v - v') (fun c => ν c - ν' c) a = point pt C v ν a - point pt C v' ν' a := by
  simp only [point, ← sum_sub_distrib, ← smul_sub]; exact sum_congr rfl fun o _ => by cases o <;> rfl
omit inj ne in
theorem split_sum [DecidableEq ι] {A : Type} [AddCommGroup A] (R D : Finset ι) (f : ι → A) : ∑ a ∈ R \ D, f a = ∑ a ∈ R, f a - ∑ a ∈ R ∩ D, f a := by
  rw [← sum_sdiff (inter_subset_left (s₁ := R) (s₂ := D)), sdiff_inter_self_left, add_sub_cancel_right]
/-- The weighted points outside `D` add to the value less the named ones. -/
theorem sum_points [d : DecidableEq ι] (hC : #C = h) {R D : Finset ι} (hR : #R = h + 1) (hD : D ⊆ C) (v : M) (ν : ι → M) :
    ∑ a ∈ R \ D, weightAt pt R a • point pt C v ν a = v - rest pt R D ν := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  have := (weights k ι M M M h pt R (fit pt C h v ν) 0 0 inj).1 hR (.id M)
  simp only [AddMonoidHom.id_apply, ← point_fit inj ne hC, fit_zero inj ne hC] at this
  rw [split_sum, this]
  exact congrArg _ (sum_congr rfl fun a ha => by rw [point_named inj ne (hD (mem_inter.1 ha).2)])
theorem sum_products [DecidableEq ι] {P : Type} [AddCommGroup P] [Module k P] (hC : #C = h) {R D : Finset ι} (hR : #R = 2 * h + 1) (hD : D ⊆ C) (β : M →ₗ[k] N →ₗ[k] P)
    (v : M) (ν : ι → M) (v' : N) (ν' : ι → N) : ∑ a ∈ R \ D, weightAt pt R a • β (point pt C v ν a) (point pt C v' ν' a) =
      β v v' - ∑ a ∈ R ∩ D, weightAt pt R a • β (ν a) (ν' a) := by
  have := (weights k ι M N P h pt R (fit pt C h v ν) 0 (fit pt C h v' ν') inj).2.1 hR β
  simp only [← point_fit inj ne hC, fit_zero inj ne hC] at this
  rw [split_sum, this]
  exact congrArg _ (sum_congr rfl fun a ha => by rw [point_named inj ne (hD (mem_inter.1 ha).2), point_named inj ne (hD (mem_inter.1 ha).2)])
end HelpersCores.Wire

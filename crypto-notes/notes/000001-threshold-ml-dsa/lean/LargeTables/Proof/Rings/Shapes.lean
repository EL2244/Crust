import LargeTables.Proof.Rings.Fill

/-! # Shapes exist: the kernel of any linear map on the slots is a domain -/
noncomputable section
namespace LargeTables.Ring
open Finset Function Classical
variable {H σ : Type} [Fintype σ] (k : Ring H σ)

/-- The element θ with tr(θ y) = φ(y). -/
def form (φ : k.P →ₗ[k.A] k.A) : k.P := ∑ t, φ (k.basis t) • k.dual t
theorem tr_form (φ : k.P →ₗ[k.A] k.A) (y : k.P) : k.tr (k.form φ * y) = φ y := by
  conv_rhs => rw [← k.basis.sum_repr y]
  simp only [form, sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  exact sum_congr rfl fun t _ => by rw [mul_comm (k.dual t), tr_basis_dual, mul_comm]
/-- The shape on the slots U whose rows are the coordinates of φ. -/
def kernel (U : Finset σ) (φ : (σ → k.P) →ₗ[k.A] σ → k.P) : k.Shape :=
  ⟨U, fun i s => k.form (k.basis.coord i.2 ∘ₗ LinearMap.proj i.1 ∘ₗ φ ∘ₗ LinearMap.single k.A (fun _ => k.P) s)⟩
theorem guarded_kernel (U : Finset σ) (φ : (σ → k.P) →ₗ[k.A] σ → k.P) (i : σ × Fin k.w) (m : σ → k.P) :
    guarded ((k.kernel U φ).guards i) m = k.basis.repr (φ m i.1) i.2 := by
  conv_rhs => rw [← univ_sum_single m]
  simp [guarded, kernel, tr_form, map_sum]
theorem mem_kernel {U : Finset σ} {φ : (σ → k.P) →ₗ[k.A] σ → k.P} {m : σ → k.P} :
    m ∈ (k.kernel U φ).domain ↔ (∀ s ∉ U, m s = 0) ∧ φ m = 0 := by
  rw [Shape.mem_domain]
  refine and_congr_right fun _ => ⟨fun h => funext fun s => k.basis.ext_elem fun t => ?_, fun h i => by simp [guarded_kernel, h]⟩
  simpa [guarded_kernel] using h (s, t)
/-- Lanes in the slots U. -/
def lanesOn (U : Finset σ) : k.Shape := k.kernel U (LinearMap.pi fun s => (LinearMap.id - k.inn ∘ₗ k.out) ∘ₗ LinearMap.proj s)
theorem mem_lanesOn {U : Finset σ} {m : σ → k.P} : m ∈ (k.lanesOn U).domain ↔ (∀ s ∉ U, m s = 0) ∧ ∀ s, ∃ x, m s = k.inn x := by
  rw [lanesOn, mem_kernel]
  refine and_congr_right fun _ => ⟨fun h s => ⟨k.out (m s), sub_eq_zero.1 (by simpa using congrFun h s)⟩, fun h => funext fun s => ?_⟩
  obtain ⟨x, hx⟩ := h s
  simp [hx, out_inn]
theorem laned_lanesOn : (k.lanesOn univ).Laned := ⟨rfl, fun _ => by simp [mem_lanesOn]⟩
/-- One value in all slots of U, read in slot s₀ and lane b. -/
def plainOn (U : Finset σ) (s₀ : σ) (b : k.Lane) : k.Shape := k.kernel U (LinearMap.pi fun s =>
  if s ∈ U then LinearMap.proj s - Algebra.linearMap k.A k.P ∘ₗ LinearMap.proj b ∘ₗ k.out ∘ₗ (LinearMap.proj s₀ : (σ → k.P) →ₗ[k.A] k.P) else 0)
theorem mem_plainOn {U : Finset σ} {s₀ : σ} (h₀ : s₀ ∈ U) {b : k.Lane} {m : σ → k.P} :
    m ∈ (k.plainOn U s₀ b).domain ↔ (∀ s ∉ U, m s = 0) ∧ ∃ a : k.A, ∀ s ∈ U, m s = algebraMap k.A k.P a := by
  rw [plainOn, mem_kernel]
  refine and_congr_right fun _ => ⟨fun h => ⟨k.out (m s₀) b, fun s hs => sub_eq_zero.1 (by simpa [hs] using congrFun h s)⟩, ?_⟩
  rintro ⟨a, ha⟩
  funext s
  by_cases hs : s ∈ U <;> simp [hs, ha s, ha s₀ h₀, out_algebraMap]
theorem plain_plainOn (s₀ : σ) (b : k.Lane) : (k.plainOn univ s₀ b).Plain := ⟨rfl, fun _ => by simp [k.mem_plainOn (mem_univ s₀)]⟩
/-- Values of trace zero in the slots U. -/
def tracelessOn (U : Finset σ) : k.Shape := k.kernel U (LinearMap.pi fun s => Algebra.linearMap k.A k.P ∘ₗ k.tr ∘ₗ LinearMap.proj s)
theorem mem_tracelessOn (b : k.Lane) {U : Finset σ} {m : σ → k.P} : m ∈ (k.tracelessOn U).domain ↔ (∀ s ∉ U, m s = 0) ∧ ∀ s, k.tr (m s) = 0 := by
  rw [tracelessOn, mem_kernel]
  refine and_congr_right fun _ => ⟨fun h s => ?_, fun h => funext fun s => by simp [h s]⟩
  have := congrArg (k.out · b) (congrFun h s)
  simpa [out_algebraMap] using this
/-- All slots in use, with values that are zero off the slots T. -/
def lowOn (T : Finset σ) : k.Shape := k.kernel univ (LinearMap.pi fun s => if s ∈ T then 0 else LinearMap.proj s)
theorem mem_lowOn {T : Finset σ} {m : σ → k.P} : m ∈ (k.lowOn T).domain ↔ ∀ s ∉ T, m s = 0 := by
  rw [lowOn, mem_kernel]
  refine ⟨fun h s hs => by simpa [hs] using congrFun h.2 s, fun h => ⟨by simp, funext fun s => ?_⟩⟩
  by_cases hs : s ∈ T <;> simp [hs, h s]
/-- Whole values in the slots U. -/
theorem mem_whole {U : Finset σ} {m : σ → k.P} : m ∈ (⟨U, 0⟩ : k.Shape).domain ↔ ∀ s ∉ U, m s = 0 := by simp [Shape.mem_domain, guarded]
/-- A ring with a nonzero element has a lane. -/
theorem lane_nonempty [Nontrivial k.P] : Nonempty k.Lane := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact one_ne_zero (k.inn_one.symm.trans (by rw [Subsingleton.elim (1 : k.Lane → k.A) 0, map_zero]))
theorem exists_shapes [Nontrivial k.P] (s₀ : σ) : ∃ h h' : k.Shape, h.Laned ∧ h'.Plain :=
  ⟨_, _, k.laned_lanesOn, k.plain_plainOn s₀ k.lane_nonempty.some⟩

end LargeTables.Ring

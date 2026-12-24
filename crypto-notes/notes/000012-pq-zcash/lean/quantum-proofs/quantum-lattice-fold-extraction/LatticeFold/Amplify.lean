import QuantumRewinding.OperatorTools
import LatticeFold.Angles
/-! Fixed-point amplification. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The gate exp(iθP) for a projector P. -/
def phase (θ : ℝ) (P : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := 1 + (Complex.exp (θ * Complex.I) - 1) • P
/-- For each pair of angles in turn, a gate on S (success) and then a gate on D. -/
def gates (D S : E →ₗ[ℂ] E) : List (ℝ × ℝ) → E →ₗ[ℂ] E
  | [] => 1
  | a :: l => gates D S l * (phase a.2 D * phase a.1 S)
/-- (L − 1)/2, for the least odd L ≥ ln(2/√β)/√τ. -/
def pairs (τ β : ℝ) : ℕ := ⌈(Real.log (2 / √β) / √τ - 1) / 2⌉₊

/-- The angles l realise the function a: D W† S W D = a(D S D) on im D, for all projectors. -/
def Realises (l : List (ℝ × ℝ)) (a : ℝ → ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (D S : E →ₗ[ℂ] E), Proj D → Proj S →
    ∀ (x : ℝ) (s : E), D s = s → D (S s) = (x : ℂ) • s → D ((gates D S l)† (S (gates D S l s))) = (a x : ℂ) • s

section gates
variable {D S C P : E →ₗ[ℂ] E}
theorem phase_adj (hP : Proj P) (θ : ℝ) : (phase θ P)† = phase (-θ) P := by
  rw [phase, phase, map_add, adj_one, LinearMap.adjoint.map_smulₛₗ, sym_adj hP.sym, map_sub, map_one, ← Complex.exp_conj]
  simp
theorem phase_mul (hP : Proj P) (θ η : ℝ) : phase θ P * phase η P = phase (θ + η) P := by
  simp only [phase, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hP.idem, Complex.ofReal_add, Complex.exp_add]
  module
theorem phase_uni (hP : Proj P) (θ : ℝ) : Uni (phase θ P) :=
  ⟨by rw [phase_adj hP, phase_mul hP]; simp [phase], by rw [phase_adj hP, phase_mul hP]; simp [phase]⟩
theorem gates_uni (hD : Proj D) (hS : Proj S) : ∀ l, Uni (gates D S l)
  | [] => Uni.one
  | _ :: l => (gates_uni hD hS l).mul ((phase_uni hD _).mul (phase_uni hS _))
theorem phase_comm (h : C * P = P * C) (θ : ℝ) : Commute C (phase θ P) :=
  (Commute.one_right C).add_right (Commute.smul_right h _)
theorem gates_comm (hD : C * D = D * C) (hS : C * S = S * C) : ∀ l, Commute C (gates D S l)
  | [] => Commute.one_right C
  | _ :: l => (gates_comm hD hS l).mul_right ((phase_comm hD _).mul_right (phase_comm hS _))
theorem phase_ap (θ : ℝ) (v : E) : phase θ P v = v + (rot θ - 1) • P v := rfl
variable {x : ℝ} {s : E}
theorem gates_span (hS : Proj S) (h : D s = s) (k : D (S s) = (x : ℂ) • s) : ∀ (l : List (ℝ × ℝ)) (p : ℂ × ℂ),
    gates D S l (p.1 • s + (p.2 - p.1) • S s) = (walk x l p).1 • s + ((walk x l p).2 - (walk x l p).1) • S s
  | [], _ => rfl
  | a :: l, p => by
    rw [walk, ← gates_span hS h k l, gates, Module.End.mul_apply, Module.End.mul_apply]
    congr 1
    simp only [phase_ap, map_add, map_smul, hS.ap, h, k, turn]
    module
theorem gates_back (hD : Proj D) (hS : Proj S) (h : D s = s) (k : D (S s) = (x : ℂ) • s) :
    ∀ (l : List (ℝ × ℝ)) (a b : ℂ), ∃ a' b' : ℂ, (gates D S l)† (a • s + b • S s) = a' • s + b' • S s
  | [], a, b => ⟨a, b, by rw [gates, adj_one]; rfl⟩
  | c :: l, a, b => by
    obtain ⟨a', b', e⟩ := gates_back hD hS h k l a b
    refine ⟨a' + (rot (-c.2) - 1) * (a' + b' * x), b' + (rot (-c.1) - 1) * (a' + (rot (-c.2) - 1) * (a' + b' * x) + b'), ?_⟩
    rw [gates, adj_mul, adj_mul, phase_adj hD, phase_adj hS, Module.End.mul_apply, e, Module.End.mul_apply]
    simp only [phase_ap, map_add, map_smul, hS.ap, h, k]
    module
end gates

theorem realises (l : List (ℝ × ℝ)) : Realises l fun x => x * ‖(walk x l (1, 1)).2‖ ^ 2 := by
  intro E _ _ _ D S hD hS x s h k
  have e := gates_span hS h k l (1, 1)
  simp only [one_smul, sub_self, zero_smul, add_zero] at e
  have e' : S (gates D S l s) = (0 : ℂ) • s + (walk x l (1, 1)).2 • S s := by
    rw [e]; simp only [map_add, map_smul, hS.ap]; module
  obtain ⟨a, b, f⟩ := gates_back hD hS h k l 0 (walk x l (1, 1)).2
  have g : D ((gates D S l)† (S (gates D S l s))) = (a + b * x) • s := by
    rw [e', f]; simp only [map_add, map_smul, h, k]; module
  by_cases s0 : s = 0
  · simp [s0]
  have i := congrArg (⟪s, ·⟫_ℂ) g
  have j : ⟪S s, S s⟫_ℂ = x * ⟪s, s⟫_ℂ := by
    rw [hS.sym, hS.ap, ← inner_smul_right, ← k, ← hD.sym, h]
  simp only [← hD.sym s, h, LinearMap.adjoint_inner_right, inner_smul_right] at i
  rw [← hS.ap, ← hS.sym, e', zero_smul, zero_add, inner_smul_left, inner_smul_right, j, ← mul_assoc, ← mul_assoc,
    Complex.conj_mul'] at i
  rw [g, ← mul_right_cancel₀ (inner_self_ne_zero.2 s0) i]; push_cast; rw [mul_comm]

theorem exists_angles {τ β : ℝ} (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) : ∃ l : List (ℝ × ℝ), l.length = pairs τ β ∧
    ∃ a : ℝ → ℝ, Realises l a ∧ ∀ x, 0 ≤ x → x ≤ 1 →
      0 ≤ a x ∧ a x ≤ 1 ∧ (τ ≤ x → 1 - β ≤ a x) ∧ a x ≤ (2 * pairs τ β + 1) ^ 2 * x := by
  obtain ⟨l, e, h⟩ := scalar_angles τ0 β0 β1 (n := pairs τ β) (by
    linarith [Nat.le_ceil ((Real.log (2 / √β) / √τ - 1) / 2),
      show (pairs τ β : ℝ) = ⌈(Real.log (2 / √β) / √τ - 1) / 2⌉₊ from rfl])
  exact ⟨l, e, _, realises l, h⟩

open Classical in
/-- The angles for the threshold τ and the error β. They depend on nothing else. -/
def angles (τ β : ℝ) : List (ℝ × ℝ) := if h : 0 < τ ∧ 0 < β ∧ β < 1 then (exists_angles h.1 h.2.1 h.2.2).choose else []
/-- The operator W. -/
def amp (τ β : ℝ) (D S : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := gates D S (angles τ β)
open Classical in
/-- The function 𝖺. -/
def ampFn (τ β : ℝ) : ℝ → ℝ :=
  if h : 0 < τ ∧ 0 < β ∧ β < 1 then (exists_angles h.1 h.2.1 h.2.2).choose_spec.2.choose else fun _ => 0

variable {D S C : E →ₗ[ℂ] E} {τ β : ℝ}
theorem amp_spec (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) : (angles τ β).length = pairs τ β ∧
    Realises (angles τ β) (ampFn τ β) ∧ ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ ampFn τ β x ∧ ampFn τ β x ≤ 1 ∧
      (τ ≤ x → 1 - β ≤ ampFn τ β x) ∧ ampFn τ β x ≤ (2 * pairs τ β + 1) ^ 2 * x := by
  rw [angles, ampFn, dif_pos ⟨τ0, β0, β1⟩, dif_pos ⟨τ0, β0, β1⟩]
  exact ⟨(exists_angles τ0 β0 β1).choose_spec.1, (exists_angles τ0 β0 β1).choose_spec.2.choose_spec⟩
theorem amp_uni (hD : Proj D) (hS : Proj S) (τ β : ℝ) : Uni (amp τ β D S) := gates_uni hD hS _
theorem amp_comm (hD : C * D = D * C) (hS : C * S = S * C) (τ β : ℝ) : C * amp τ β D S = amp τ β D S * C :=
  gates_comm hD hS _
theorem pairs_le (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) : (2 * pairs τ β + 1 : ℝ) ≤ Real.log (2 / √β) / √τ + 2 := by
  have a : 0 ≤ Real.log (2 / √β) / √τ := div_nonneg (Real.log_nonneg (by
    rw [le_div_iff₀ (Real.sqrt_pos.2 β0)]; linarith [Real.sqrt_le_one.2 β1.le])) (Real.sqrt_nonneg _)
  rcases le_total ((Real.log (2 / √β) / √τ - 1) / 2) 0 with h | h
  · rw [pairs, Nat.ceil_eq_zero.2 h]; push_cast; linarith
  · linarith [Nat.ceil_lt_add_one h, show (pairs τ β : ℝ) = ⌈(Real.log (2 / √β) / √τ - 1) / 2⌉₊ from rfl]
theorem sandwich_sym (hD : Proj D) (hS : Proj S) : (D * S * D).IsSymmetric := (hS.pos.sandwich hD.sym).sym
theorem sandwich_el (hD : Proj D) (hS : Proj S) (i : Ix E) :
    0 ≤ el (sandwich_sym hD hS) i ∧ el (sandwich_sym hD hS) i ≤ 1 := by
  rw [el_eq, ev_sandwich hD.sym, hS.ev_eq]
  exact ⟨sq_nonneg _, ((hS.le _).trans (hD.le _)).trans_eq (eb_norm _ i)⟩
/-- D W† S W D is the function 𝖺 of D S D. -/
theorem amp_fn (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) (hD : Proj D) (hS : Proj S) :
    IsFn (D * S * D) (fun x => (ampFn τ β x : ℂ)) (D * ((amp τ β D S)† * S * amp τ β D S) * D) := fun x v h => by
  obtain ⟨-, r, b⟩ := amp_spec τ0 β0 β1
  have e : D (S (D v)) = (x : ℂ) • D v := by
    have := congrArg D h
    rwa [Module.End.mul_apply, Module.End.mul_apply, hD.ap, map_smul] at this
  refine (r E D S hD hS x (D v) (hD.ap v) e).trans ?_
  by_cases x0 : x = 0
  · have := b 0 le_rfl zero_le_one
    have z := le_antisymm (this.2.2.2.trans_eq (mul_zero _)) this.1
    simp [x0, z]
  · rw [smul_right_injective E (Complex.ofReal_ne_zero.2 x0) (e.symm.trans h)]
theorem amp_loss (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) (hD : Proj D) (hS : Proj S) {x : E} (hx : D x = x) :
    ‖x‖ ^ 2 - ‖S (amp τ β D S x)‖ ^ 2
      = ∑ i, (1 - ampFn τ β (el (sandwich_sym hD hS) i)) * co (sandwich_sym hD hS) x i := by
  have := (amp_fn τ0 β0 β1 hD hS).ev (sandwich_sym hD hS) x
  rw [ev_sandwich hD.sym, hx] at this
  rw [← hS.ev_eq, ← ev_conj, ← sum_co (sandwich_sym hD hS)]
  simp only [sub_mul, one_mul, sum_sub_distrib]
  exact congrArg _ this
end LatticeFold

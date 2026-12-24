import QuantumRewinding.OracleCells
import LatticeFold.Amplify
/-! The statements on fixed-point amplification. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Fixed-point amplification. L = 2·pairs τ β + 1 is the least odd integer above ln(2/√β)/√τ, the operator
amp τ β D S has (L − 1)/2 gates on each projector, and D W† S W D is the function 𝖺 of D S D. -/
theorem fixed_point {τ β : ℝ} (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) :
    (∀ n : ℕ, pairs τ β ≤ n ↔ Real.log (2 / √β) / √τ ≤ 2 * n + 1) ∧
    (2 * pairs τ β + 1 : ℝ) ≤ Real.log (2 / √β) / √τ + 2 ∧ (angles τ β).length = pairs τ β ∧
    (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ ampFn τ β x ∧ ampFn τ β x ≤ 1 ∧ (τ ≤ x → 1 - β ≤ ampFn τ β x) ∧
      ampFn τ β x ≤ (2 * pairs τ β + 1) ^ 2 * x) ∧
    ∀ D S : E →ₗ[ℂ] E, Proj D → Proj S → amp τ β D S = gates D S (angles τ β) ∧ Uni (amp τ β D S) ∧
      IsFn (D * S * D) (fun x => (ampFn τ β x : ℂ)) (D * ((amp τ β D S)† * S * amp τ β D S) * D) :=
  ⟨fun n => Nat.ceil_le.trans ⟨fun h => by linarith, fun h => by linarith⟩, pairs_le τ0 β0 β1, (amp_spec τ0 β0 β1).1,
    (amp_spec τ0 β0 β1).2.2, fun _ _ hD hS => ⟨rfl, amp_uni hD hS τ β, amp_fn τ0 β0 β1 hD hS⟩⟩

/-- A gate turns the image of the projector by its angle and fixes the kernel. -/
theorem gate_pinned (θ : ℝ) (P : E →ₗ[ℂ] E) (v : E) :
    (P v = v → phase θ P v = Complex.exp (θ * Complex.I) • v) ∧ (P v = 0 → phase θ P v = v) :=
  ⟨fun h => by rw [phase_ap, h, rot]; module, fun h => by simp [phase_ap, h]⟩

/-- Every value x in [0, 1] is an eigenvalue of some D S D, so a list of angles fixes its function. Hence the gates
are needed: a list that lifts τ to 1 − β has (2·length + 1)²τ ≥ 1 − β, and the empty list changes nothing. -/
theorem gates_needed {l : List (ℝ × ℝ)} {a : ℝ → ℝ} (h : Realises l a) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    a x ≤ (2 * l.length + 1) ^ 2 * x ∧ (l = [] → a x = x) := by
  obtain ⟨s, hs⟩ : ∃ s : Reg Bool ℂ, s = WithLp.toLp 2 fun b => if b then ((√x : ℝ) : ℂ) else (√(1 - x) : ℝ) := ⟨_, rfl⟩
  have ad : ∀ y, (LinearMap.toSpanSingleton ℂ _ s)† y = ⟪s, y⟫_ℂ := fun y => by
    simpa using LinearMap.adjoint_inner_right (LinearMap.toSpanSingleton ℂ _ s) 1 y
  have ap : ∀ y, (LinearMap.toSpanSingleton ℂ _ s ∘ₗ (LinearMap.toSpanSingleton ℂ _ s)†) y = ⟪s, y⟫_ℂ • s := fun y => by
    rw [LinearMap.comp_apply, ad]; rfl
  have n : ⟪s, s⟫_ℂ = 1 := by
    simp only [hs, PiLp.inner_apply, Fintype.sum_bool, RCLike.inner_apply, if_true, Bool.false_eq_true, if_false,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt x0, Real.mul_self_sqrt (sub_nonneg.2 x1)]
    push_cast; ring
  have m : ⟪s, pj (· = true) s⟫_ℂ = x := by
    simp only [hs, PiLp.inner_apply, Fintype.sum_bool, RCLike.inner_apply, pj_ap, if_true, Bool.false_eq_true, if_false,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt x0, zero_mul, add_zero]
  have hD : Proj (LinearMap.toSpanSingleton ℂ _ s ∘ₗ (LinearMap.toSpanSingleton ℂ _ s)†) :=
    ⟨(Pos.gram _).sym, LinearMap.ext fun y => by rw [Module.End.mul_apply, ap, ap, inner_smul_right, n, mul_one]⟩
  have e1 := (ap s).trans (by rw [n, one_smul])
  have e2 := (ap _).trans (congrArg (· • s) m)
  have e := (h _ _ _ hD (pj_proj _) x s e1 e2).symm.trans (realises l _ _ _ hD (pj_proj _) x s e1 e2)
  have s0 : s ≠ 0 := fun z => by simp [z] at n
  rw [Complex.ofReal_injective (smul_left_injective ℂ s0 e)]
  exact ⟨walk_le x0 x1 l, fun z => by simp [z, walk]⟩
end LatticeFold

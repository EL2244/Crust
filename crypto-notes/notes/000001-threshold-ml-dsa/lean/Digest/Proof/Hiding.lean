import Digest.Statement

/-!
# Module-LWE hides the planted table

Three tables: both lower rows uniform, the first row planted, both rows planted. Each distribution
is a function of uniform coins, so each identity below is a bijection between two sets of coins.
-/

namespace Digest

open Matrix PMF

section Uniform
variable {α β γ : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

/-- Two uniform draws are one uniform draw of a pair. -/
theorem bind_uniform_pair (f : α → β → PMF γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).bind (f a)) =
      (uniformOfFintype (α × β)).bind fun z => f z.1 z.2 := by
  ext x
  simp only [bind_apply, uniformOfFintype_apply, ENNReal.tsum_prod', Fintype.card_prod, Nat.cast_mul,
    ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]

/-- A bijection carries a uniform draw to a uniform draw. -/
theorem bind_uniform_equiv (e : α ≃ β) (f : β → PMF γ) :
    ((uniformOfFintype α).bind fun a => f (e a)) = (uniformOfFintype β).bind f := by
  ext x
  simp only [bind_apply, uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun b => (Fintype.card β : ENNReal)⁻¹ * f b x

end Uniform

private instance (η : ℕ) : Nonempty (Coins η) := inferInstance

variable {A : Type} [Fintype A] [DecidableEq A] (D : (A → KeyMatrix) → PMF Bool)

/-- Uniform samples and a uniform second row make a uniform table. -/
theorem mix₀_uniform : (uniformOfFintype (Samples (A × Fin 2))).bind (mix₀ D) =
    (uniformOfFintype (A → KeyMatrix)).bind D := by
  let e : Samples (A × Fin 2) × (A → Fin 2 → RP) ≃ (A → KeyMatrix) :=
    { toFun z α := stack (fun c => (z.1 (α, c)).1) ![fun c => (z.1 (α, c)).2, z.2 α]
      invFun T := (fun i => (fun t => T i.1 (.inl t) i.2, T i.1 (.inr 0) i.2), fun α c => T α (.inr 1) c)
      left_inv _ := rfl
      right_inv T := by
        funext α t c
        rcases t with t | r
        · rfl
        · fin_cases r <;> rfl }
  unfold mix₀
  rw [bind_uniform_pair]
  exact bind_uniform_equiv e D

/-- The middle table: the first reduction on real samples is the second on uniform ones. -/
theorem mix₀_real : (realSamples (A × Fin 2)).bind (mix₀ D) =
    (uniformOfFintype (Samples (A × Fin 2))).bind (mix₁ D) := by
  let e : ((Fin 16 → Coins 1) × (A × Fin 2 → (Fin 16 → RP) × Coins 6)) × (A → Fin 2 → RP) ≃
      Samples (A × Fin 2) × ((Fin 16 → Coins 1) × (A → Fin 2 → Coins 6)) :=
    { toFun z := (fun i => ((z.1.2 i).1, z.2 i.1 i.2), z.1.1, fun α c => (z.1.2 (α, c)).2)
      invFun z := ((z.2.1, fun i => ((z.1 i).1, z.2.2 i.1 i.2)), fun α c => (z.1 (α, c)).2)
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold mix₀ mix₁ realSamples
  rw [bind_map, Function.comp_def, bind_uniform_pair, bind_uniform_pair, ← bind_uniform_equiv e]
  rfl

/-- The second reduction on real samples gives the planted table. -/
theorem mix₁_real : (realSamples (A × Fin 2)).bind (mix₁ D) = (world A).bind fun w => D w.2 := by
  let e : ((Fin 16 → Coins 1) × (A × Fin 2 → (Fin 16 → RP) × Coins 6)) ×
        ((Fin 16 → Coins 1) × (A → Fin 2 → Coins 6)) ≃
      (Fin 2 → Fin 16 → Coins 1) × (A → Fin 2 → (Fin 16 → RP) × (Fin 2 → Coins 6)) :=
    { toFun z := (![z.2.1, z.1.1], fun α c => ((z.1.2 (α, c)).1, ![z.2.2 α c, (z.1.2 (α, c)).2]))
      invFun z := ((z.1 1, fun i => ((z.2 i.1 i.2).1, (z.2 i.1 i.2).2 1)), z.1 0, fun α c => (z.2 α c).2 0)
      left_inv _ := rfl
      right_inv z := by
        refine Prod.ext (funext fun r => ?_) (funext fun α => funext fun c => Prod.ext rfl (funext fun r => ?_)) <;>
          fin_cases r <;> rfl }
  unfold mix₁ realSamples world
  rw [bind_map, bind_map, Function.comp_def, Function.comp_def, bind_uniform_pair,
    ← bind_uniform_equiv e]
  congr 1
  funext z
  congr 1
  funext α
  congr 1
  funext r
  fin_cases r <;> rfl

theorem hides : Hiding := by
  intro A _ _ D
  rw [mlweAdv, mlweAdv, mix₀_uniform, mix₀_real, mix₁_real, add_comm]
  exact abs_sub_le _ _ _

end Digest

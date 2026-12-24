import MoulinHelped.Fallback.Coordinator
import MoulinHelped.Proof.Correct.Phase
/-! The number of valid signatures at a table. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Correct
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

/-- Attempt τ has a pick and its signature is valid. -/
def ValidAt (v : ℕ → Phase G) (τ : ℕ) : Prop := let A := g (.a (v 0).key.rho); ∃ p ∈ picksAt g (v 0) τ, ∃ wt ∈ (v 0).digits A τ,
  Accepted g ((v 0).key.pk A) (v 0).msg (assemble ((v 0).key.pk A) wt p ((v τ).z (picksAt g (v 0)) p))
theorem valid_count (v : ℕ → Phase G) : fixed g (validSignatures v) = .pure (((v 0).taken (picksAt g (v 0))).countP fun τ => τ < 32 ∧ ValidAt g v τ) := by
  set A := g (.a (v 0).key.rho) with hA
  have e : fixed g (each 32 fun τ : Fin 32 => ((v 0).digits A τ).elim (pure none)
      (pickOffset (v 0).d.task.row hash A (Up.Table.mu g ((v 0).key.pk A) (v 0).msg))) =
      PMF.pure fun τ : Fin 32 => ((v 0).digits A τ).bind (Up.Table.pick g (v 0).d.task.row A (Up.Table.mu g ((v 0).key.pk A) (v 0).msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases (v 0).digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => ((v 0).digits A τ).bind (Up.Table.pick g (v 0).d.task.row A
      (Up.Table.mu g ((v 0).key.pk A) (v 0).msg))) ⟨τ, h⟩ else none) = picksAt g (v 0) := funext fun τ => by
    simp only [picksAt, Ask.ans, dite_eq_ite, A]
  rw [validSignatures, fixed_bind, show fixed g (call (Ora.a (v 0).key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash ((v 0).key.pk A) (v 0).msg) = PMF.pure (Up.Table.mu g ((v 0).key.pk A) (v 0).msg) from rfl, PMF.pure_bind,
    fixed_bind, e, PMF.pure_bind]
  dsimp only
  rw [pk, fixed_bind, Up.fixed_each_pure g (a := fun τ : Fin 32 => ValidAt g v τ) fun τ => ?_, PMF.pure_bind, fixed_pure]
  · congr 2; funext τ; simp
  rw [congrFun pk τ, ValidAt]
  rcases picksAt g (v 0) τ with _ | p <;> rcases (v 0).digits A τ with _ | wt
  iterate 3 exact congrArg PMF.pure (by simp)
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Accepted, accepts_eq, ← hA]
  refine congrArg PMF.pure (propext ⟨fun h => by rw [eq_true h], fun h => ?_⟩)
  have := congrArg PMF.support h
  simpa using this
end MoulinHelped.Fallback

import Model.PE.Plain
set_option exponentiation.threshold 400
namespace E2E.PE
open Lean.Grind MM Fields Skel Classical

theorem engAt_eq (R : Par) : engAt R = (mach R).toP.sys := rfl

theorem close_of {R : Par} {Φ : Type} [FinT Φ] [Nonempty Φ] {nw : Nw Φ} (s : StSound R) (r : StReplay R) (l : StLazy R)
    (m : HasMove R nw) (law : ∀ ω t c a, Dist.Eqv ((unifT Φ).map (nw ω t c a)) (R.fresh ω t c a)) :
    SysClose (1 / 2 ^ 384) (engAt R) (engKB R) := by
  have h1 := (mach R).guard_close (bad R) (Nat.two_pow_pos 384) s
  have h2 := SysClose.trans' (SysClose.trans' (SysClose.trans' h1 (SysDom.close (PMach.dom_ignore _ Φ)))
    (SysDom.close (r Φ nw m))) (SysDom.close (l Φ nw law))
  rw [engAt_eq]
  intro α T
  refine (h2 α T).mono (le_of_eq' ?_)
  simp only [Rat.add_zero]; rw [Rat.natCast_pow]; rfl

theorem hopEB_void : StmtEB := fun _ h k np => absurd ⟨k, (h.K_ok k).2⟩ np

theorem hopEK_of (s : ∀ R : Par, R.Ok → R.kind ≠ .reshare → ¬ R.pk → StSound R) (r : ∀ R : Par, R.Ok → R.kind ≠ .reshare → ¬ R.pk → StReplay R)
    (l : ∀ R, StLazy R) (c : ∀ R : Par, R.Ok → R.kind ≠ .reshare → ¬ R.pk → StCore R) (m : StMoveK) (law : StLawK) : StmtEK := fun R h k => by
  have k' : R.kind ≠ .reshare := by rw [k]; decide
  have np : ¬ R.pk := npk_of (by rw [k]; decide)
  refine close_of (s R h k' np) (r R h k' np) (l R) (m R h k (c R h k' np)) fun ω t cs a g => ?_
  have := law fun d => g (newK a (Par.wide (R.viewAt ω t R.i0)) d, leadK a (Par.wide (R.viewAt ω t R.i0)) d, fun _ => 0)
  unfold Par.fresh; rw [if_pos k]
  simp only [Dist.E_map] at this ⊢; exact this

end E2E.PE

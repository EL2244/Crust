import Refine.MoulinHelpedSealed.Inner.Loops
/-! # No call changes the parts of the task -/
noncomputable section
namespace Refine.Helped.Shut
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
variable {α β γ : Type}

/-- Each value that the call returns meets Q. -/
def Gives (x : Result α) (Q : α → Prop) : Prop := ∀ a, x = ok a → Q a
theorem Gives.ret {a : α} {Q : α → Prop} (h : Q a) : Gives (ok a) Q := fun _ e => Result.ok_injective e ▸ h
theorem Gives.bind {x : Result α} {k : α → Result β} {R : α → Prop} {Q : β → Prop} (h : Gives x R) (g : ∀ a, R a → Gives (k a) Q) : Gives (x >>= k) Q :=
  fun b e => let ⟨a, ea, u⟩ := of_bind e; g a (h a ea) b u
theorem Gives.any {x : Result α} {k : α → Result β} {Q : β → Prop} (g : ∀ a, Gives (k a) Q) : Gives (x >>= k) Q :=
  Gives.bind (R := fun _ => True) (fun _ _ => trivial) fun a _ => g a
theorem Gives.pair {x : Result (α × γ)} {k : α → γ → Result β} {Q : β → Prop} (g : ∀ a c, Gives (k a c) Q) : Gives (x >>= Std.uncurry k) Q :=
  Gives.any fun ⟨a, c⟩ => g a c
theorem Gives.un {p : α × γ} {k : α → γ → Result β} {Q : β → Prop} (g : ∀ a c, Gives (k a c) Q) : Gives (Std.uncurry k p) Q := g p.1 p.2
theorem Gives.with {x : Result (α × γ)} {k : α → γ → Result β} {R : α × γ → Prop} {Q : β → Prop} (h : Gives x R) (g : ∀ a c, R (a, c) → Gives (k a c) Q) :
    Gives (x >>= Std.uncurry k) Q := h.bind fun ⟨a, c⟩ => g a c
variable [E : moulin_majority.Ext] {P : Type} (I : prepare.Program P) (s : prepare.Prepare P)
/-- The parts of the task. -/
abbrev partsOf (s : prepare.Prepare P) := s.early.task.parts
theorem draw_keeps : Gives (prepare.Prepare.draw_seeds I s) fun z => partsOf z = partsOf s := by
  unfold prepare.Prepare.draw_seeds
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem land_keeps (y) : Gives (prepare.Prepare.land I s y) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.land
  repeat' first | exact .ret rfl | exact .ret ‹_› | refine (draw_keeps I _).bind fun _ _ => ?_ | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem send_keeps (m) : Gives (prepare.Prepare.send I s m) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.send
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem commit_keeps (o) : Gives (prepare.Prepare.commit I s o) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.commit
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem load_keeps (o) : Gives (prepare.Prepare.load I s o) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.load
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem ready_keeps (o d) : Gives (prepare.Prepare.ready I s o d) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.ready
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem step_keeps (y) : Gives (prepare.Prepare.step I s y) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.step
  simp only [core.mem.replace, Std.uncurry_apply_pair]
  split
  · refine (land_keeps I _ _).with fun _ s1 h1 => .any fun _ => ?_
    split
    · refine .pair fun _ _ => .any fun _ => ?_
      split
      · split
        · exact .any fun _ => (commit_keeps I _ _).with fun _ _ h2 => .ret (h2.trans h1)
        · exact (send_keeps I _ _).with fun _ _ h2 => .ret (h2.trans h1)
      · exact .any fun _ => .ret h1
    · exact .any fun _ => .ret h1
  · refine .pair fun _ _ => .any fun _ => ?_
    split
    · exact (load_keeps I _ _).with fun _ _ h2 => .ret h2
    · exact .any fun _ => .ret rfl
  · repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
  · refine .pair fun _ _ => .any fun _ => ?_
    split
    · refine (ready_keeps I _ _ _).with fun _ _ h2 => .any fun _ => ?_
      split
      exacts [.ret h2, .any fun _ => .ret h2]
    · exact .any fun _ => .ret rfl
  · exact .ret rfl
theorem round_keeps (y) : Gives (prepare.Prepare.round I s y) fun z => partsOf z.2 = partsOf s := by
  unfold prepare.Prepare.round
  refine (step_keeps I _ _).with fun _ _ h => ?_
  repeat' first | exact .ret h | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem new_keeps (c ch k n sd) : Gives (prepare.Prepare.new I c ch k n sd) fun z => partsOf z.1 = c.parts := by
  unfold prepare.Prepare.new
  repeat' first | exact .ret rfl | refine .pair fun _ _ => ?_ | refine .any fun _ => ?_ | refine .un fun _ _ => ?_ | split | dsimp only
theorem start_keeps (own c draw) : Gives (prepare.Prepare.start_sealed I own c draw) fun z => ∀ s v, z = .Ok (s, v) → partsOf s = c.parts := by
  unfold prepare.Prepare.start_sealed
  iterate 5 refine .any fun _ => ?_
  split
  · iterate 7 refine .any fun _ => ?_
    refine (new_keeps I _ _ _ _ _).with fun _ _ h => ?_
    iterate 9 refine .any fun _ => ?_
    exact .ret fun _ _ e => by cases e; exact h
  · next r =>
    intro a e _ _ u
    subst u
    cases r with
    | Ok x => exact nomatch x
    | Err x => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at e
end Refine.Helped.Shut

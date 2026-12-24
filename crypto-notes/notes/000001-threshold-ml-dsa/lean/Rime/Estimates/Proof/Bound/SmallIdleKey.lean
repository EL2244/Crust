import Rime.Estimates.Proof.Bound.SmallIdleBase
import Rime.Estimates.Proof.Statement.Small
noncomputable section
namespace Rime.Estimates.Bound.Idle
open Classical Function Shared.Games Common
abbrev None {Q : Type} : Q → Prop := fun _ => False
theorem only_ret {I Q α : Type} {R : Q → Type} (a : α) (_ : I) : Only (R := R) None (· = a) (.ret a) := rfl
theorem hardBox (F : Rest.Core.Frame) (weak : Bool) {E : Rest.Core.Reader F.t} (h : ∀ i, Only None Any (E i)) : HardBox F weak E 0 := by
  refine ⟨(gm_zero fun x => run_quiet (Rest.Core.toGrid F _) (fun s : Rest.Core.State => s.dealt = none) x
      ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => rfl) h fun a s _ k => ?_).le,
    (selfTarget_zero fun x => run_quiet (Rest.Core.toSis F) (fun s : Rest.Core.State => s.dealt = none) x
      ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => rfl) h fun a s _ k => ?_).le⟩
  · show Only _ _ (Hop.lower (Rest.Core.ending _ a s))
    unfold Rest.Core.ending; rw [k]; exact rfl
  · simp only [Rest.Core.toSis, k]; exact rfl
end Rime.Estimates.Bound.Idle

import Gyre.Engine.Refused.Statement
import Gyre.Engine.Main
import Common.Threshold.Refused.Proof.Swapped
/-! # Gyre's engine does not read the old committee of a command to reshare -/
noncomputable section
namespace Gyre.Engine.Scheme.Refused.Proof
open Common Common.Threshold Common.Threshold.Refused
theorem deaf (p : Setup) (E) : (model p E).Deaf := static_deaf fun _ _ x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem bounded {p : Setup} {E} {A : Forger p E} {qG a} (u : Bounded E A qG a) : Bounded E (swapped E A) qG a :=
  fun i => ⟨swap_prog (fun _ _ _ => rfl) (u i).1, swap_prog (fun _ _ _ => rfl) (u i).2⟩
theorem meets : Meets := fun p E => ⟨deaf p E, fun _ _ _ => bounded⟩
open Common.Threshold.Refused.Proof in
theorem stricter : Stricter := fun p E NG N A V => by
  refine Prog.Le.pr V (Prog.Le.bind fun r => ?_)
  simp only [Goal.voided, Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨a, b⟩, c⟩, d⟩ =>
    ⟨⟨⟨a, protects_voided b⟩, by rw [approved_voided]; exact new_voided c⟩, d⟩
theorem atEachHash : AtEachHash := fun p E H A NG N qG a L ok u l => by
  have e : strict E NG N A = capped E NG N (swapped E A) := swap_game (deaf p E) ..
  rw [e]
  exact Main.atEachHash p E H _ NG N qG a L ok (bounded u) l
theorem atRandomHash : AtRandomHash := fun p E A qG a L ok u l => by
  rw [swap_exact _ _ _ _ _ _ (deaf p E)]
  exact Main.atRandomHash p E _ qG a L ok (bounded u) l
end Gyre.Engine.Scheme.Refused.Proof

import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Identity.Game.ShakeGround
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Reasons.Proof.Shake.Identity.Plan
import Rime.Witness.Live.KeyEval
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing Rime.Shake.Grounding
open Rime.Identity (toFresh slot)
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type}
section
variable {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (use : Bool)
namespace Shown
abbrev chainF := (Reasons.down ρ W (bytes C true).Rep).comp (restF C use)
end Shown
variable (g : (c : Shell.Sg (setting ρ W) ⊕ (Shown.chainF C use).Z) → Prog Z V (Two (Signing W.identity (HonestParty (setting ρ W))) (Shown.chainF C use).V c))
namespace Shown
theorem idle_relay {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (a : ∀ j, y ≠ .start j) (b : ∀ m r, y ≠ .deliver m r) (s) :
    Grounding.Each Idle (Reasons.relay (Rep := Rep) y s) := by
  cases y
  case deliver => exact (b _ _ rfl).elim
  case recover => exact ⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩
  all_goals exact (Identity.idle_relay _ a b s).bind fun _ => trivial
theorem chainF_by (y : Model.Move ρ W) (s : All ρ W) :
    ((chainF C use).host (.inr y) s).via g = flatBy C.L (behind (runAt y s) (shift (shift (shift (shift g))))) y s := by
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans ?_))
  by_cases a : ∃ j, y = .start j
  · obtain ⟨j, rfl⟩ := a
    exact congrArg (Prog.bind · _) (send_by C use g (.start j) s.2)
  by_cases b : ∃ m r, y = .deliver m r
  · obtain ⟨m, r, rfl⟩ := b
    exact congrArg (Prog.bind · _) (send_by C use g (.step m r) s.2)
  have z : runAt y s = 0 := by cases y <;> first | rfl | exact (a ⟨_, rfl⟩).elim | exact (b ⟨_, _, rfl⟩).elim
  rw [z]
  refine Grounding.Each.serve ?_ (idle_relay y (fun j e => a ⟨j, e⟩) (fun m r e => b ⟨m, r, e⟩) s.1) _
  rintro _ t ⟨y', rfl, e⟩
  exact (send_by C use g y' t).trans (by rw [e]; rfl)
end Shown
end
end Rime.Shake.Identity

import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Witness.Bytes.CtlAtBase
import MoulinMajority.Witness.Bytes.PartAlone
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (kit)

def swNonces (q : Option (Question ByteMove.Run.Tri)) : Party ByteMove.Run.Tri → Bytes := fun i => ((q.bind fun q => q.2.said i).getD []).take 64
def swTail (act : Finset (Party ByteMove.Run.Tri) → ByteBlame.CorruptReply ByteMove.Run.Tri) (common : (Party ByteMove.Run.Tri → Bytes) → Bytes) (priv : Bytes) :
    Prog (Play ByteMove.Run.Tri) Play.Reply Aim :=
  .ask (.inr (act ∅)) fun _ => .ask (.inr (act ∅)) fun q =>
    .ask (.inl (.inr (.reply 3 (common (swNonces q)) priv))) fun r =>
      if (r : Option Bytes).isSome then
        .ask (.inl (.inr (.abort 3))) fun _ => .ask (.inl (.inl (.restart caS1))) fun _ => .ask (.inl (.inl (.restart caS2))) fun _ =>
          .ask (.inr (act ∅)) fun _ => .ask (.inr (act ∅)) fun _ => .ret far
      else .ask (.inr (act univ)) fun _ => .ret far

theorem sw_drawless (act : Finset (Party ByteMove.Run.Tri) → ByteBlame.CorruptReply ByteMove.Run.Tri) (common : (Party ByteMove.Run.Tri → Bytes) → Bytes) (priv : Bytes) :
    Drawless (swTail act common priv) := by
  intro _ _ r
  by_cases h : (r : Option Bytes).isSome <;> simp [h, Drawless]

section meets
variable {G : Setup} (k : Kit G) (rule : Bool) {α β : Type}
theorem sw_meet_pass (x : ByteMove G) (g : Reply (.inr x) → Prog (Play G) Play.Reply α)
    (H : CoordinatorProg G (β × List ℕ)) (s : Log G) :
    meetC k rule false (.ask (.inl (.inr x)) g) H s = .ask (.inr x) fun y => meetC k rule false (g y) H (s.after k (.inr x) y) := by
  cases x <;> rfl
theorem sw_meet_refused (c : ℕ) (a b : Bytes) (g : Reply (.inr (.reply c a b) : Call G) → Prog (Play G) Play.Reply α)
    (H : CoordinatorProg G (β × List ℕ)) (s : Log G) (h : c ∈ links H) :
    meetC k rule true (.ask (.inl (.inr (.reply c a b))) g) H s = meetC k rule true (g none) H s := by
  show (if true = true ∧ Holds (links H) (ByteMove.reply c a b) then meetC k rule true (g none) H s else _) = _
  rw [if_pos ⟨rfl, h⟩]
end meets
end MoulinMajority.OnBytes.Witness

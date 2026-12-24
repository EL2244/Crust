import MoulinMajority.Adaptive.Model.LightSimulator
import MoulinMajority.Sealed.Adaptive.Late.Game
/-! # The light simulator for falls, with late names

The simulator of `Adaptive/Model/LightSimulator` first takes the late names, as the game does. At a fall it notes the streams that a run shares with
the fallen party outside its session, and draws them only when a reply shows them. A new name takes the place of such streams, so the simulator drops
the note. It does so at the reply to round 2 of a key generation or resharing alone, and all other moves, oracle calls among them, leave the notes as
they are. Its draws, calls, moves and patch are those of the simulator without late names. `Late/Light` says what the notes cost. -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The streams that get a new name in run a: its session, its party and a fallen party. -/
def renewed (z : Stand G) (a : PrepRun G) (p : Private G) : Owed G :=
  {y | a.transcript.sid = some y.1 ∧ a.party = y.2.1 ∧ y.2.2 ∈ z.fallen ∧ p.named y.2.2 ≠ none}
/-- The state in which an act is answered. Only the reply to round 2 of a key generation or resharing changes it. -/
def Kept.late (k : Kept G) : Act G → Kept G
  | .move (.reply c r p) => k.z.w.runs[c]?.elim k fun a =>
    if a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch .. then
      { k with z := k.z.late (.move (.reply c r p)), owed := k.owed \ renewed k.z a p } else k
  | _ => k
/-- The light simulator with late names. -/
def simulatorLate (G : Setup) : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output :=
  { simulator G with host := fun x k => (simulator G).host x (k.late x) }
end MoulinMajority.Adaptive.Light

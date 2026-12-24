import MoulinMajority.Sealed.OnBytes.Proof.CoreFormed
import MoulinMajority.Sealed.OnBytes.Proof.CoreRel
/-! # One step on bytes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
/-- The parts that each process holds name its task. -/
def Named (S : Seats D) : Prop := ∀ i p a, (S.desk i).procs p = some a → D.wire.task (S.recs.map (·.2.1)) a.parts = some a.t
namespace Both
variable (w : Both D)
/-- The inputs of hashes are apart and were read from their bytes. -/
def Fine : Prop := Apart w.s.seen ∧ Formed D w.g w.K w.S.recs w.s.seen ∧ Named w.S
/-- If no string has collided, the budget holds and each input came as bytes, the books say the same word and the relation holds again. -/
def StepsFed (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V) (m : ℕ) : Prop :=
  RawApart (w.left i x).2.seen → Budget (w.seats i run x).log → Fed (w.seats i run x).log → ∃ B z u fedX opened,
    acts w.g (stepping i x) w.B (w.z, w.u) = .pure (((w.left i x).1.1, B), z, u) ∧
    let w' : Both D := ⟨w.g, w.seats i run x, (w.left i x).2, { B with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, z, u, fedX, opened⟩
    w'.Inv m ∧ w'.Fine
end Both
end MoulinMajority.Sealed.OnBytes.Core

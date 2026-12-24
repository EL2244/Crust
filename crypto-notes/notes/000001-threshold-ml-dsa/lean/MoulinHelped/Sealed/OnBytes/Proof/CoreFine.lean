import MoulinHelped.Sealed.OnBytes.Proof.CoreFormed
import MoulinHelped.Sealed.OnBytes.Proof.CoreRel
/-! # One step on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
/-- The parts that each process holds name its task. -/
def Tasked (S : Seats D) : Prop := ∀ i p a, (S.desk i).procs p = some a → D.wire.task (S.recs.map (·.2.1)) a.parts = some a.t
namespace Both
variable (w : Both D)
/-- The inputs of hashes are apart and were read from their bytes. -/
def Fine : Prop := Apart w.s.seen ∧ Formed D w.g w.K w.S.recs w.s.seen ∧ Tasked w.S
/-- If no string has collided, the budget holds and each input came as bytes, the books say the same word and the relation holds again. -/
def StepsFed (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V) (m : ℕ) : Prop :=
  RawApart (w.left i x).2.seen → Budget (w.seats i run x).log → Fed (w.seats i run x).log →
  ∀ r ∈ (acts w.g (stepping i x) w.B (w.z, w.u)).support, r.1.1 = (w.left i x).1.1 ∧ ∃ fedX opened fedY told,
    let w' : Both D := ⟨w.g, w.seats i run x, (w.left i x).2, { r.1.2 with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, r.2.1, r.2.2, fedX, opened, fedY, told⟩
    w'.Inv m ∧ w'.Fine
end Both
end MoulinHelped.Sealed.OnBytes.Core

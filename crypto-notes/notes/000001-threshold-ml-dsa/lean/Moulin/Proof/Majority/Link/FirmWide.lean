import Moulin.Proof.Chain.PartCalls
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
open Common.Hop Shared.Gauss MoulinUnaided.Box MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Real.Firm.Wide
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Engine (M)
open Moulin.Engine.Maj hiding Claim
open Moulin.Proof.FirmUp (Book Plea)
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends)
open Common.Hop (raise lower)
open Quantum (Yields yields_bind yields_all)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type}
variable (last : α → State G → Book → Box.X Bool)
attribute [local irreducible] MoulinUnaided.Whole.LatticeCommit.comKeys layoutOf placing

abbrev mute {I Q ι Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α ι R' Bool) : Layer I R α ι R' Bool :=
  { L with last := fun _ _ => pure false }
theorem verdict_once (b o) (s : State G) (l) : Law.Calls Chain.Wide.isA (FirmUp.verdict b o s l) 1 := by
  have pt (pk m σ) : Law.Calls Chain.Wide.isA (Firm.point MoulinUnaided.Box.hash pk m σ) 0 :=
    calls_add (n := 0) (m := 0) (Part.none_verify ..) fun _ => calls_add (n := 0) (m := 0) (calls_add (n := 0) (m := 0)
      (Part.none_digest ..) fun _ => calls_add (m := 0) (Part.none_hash _) fun _ => trivial) fun _ => trivial
  have each (l : Book) : Law.Calls Chain.Wide.isA (l.mapM fun e =>
      Option.map (Firm.picked e.A e.mu e.wt) <$> pickOffset e.row MoulinUnaided.Box.hash e.A e.mu e.wt) 0 := by
    induction l with
    | nil => trivial
    | cons e l ih =>
      rw [List.mapM_cons]
      exact calls_add (n := 0) (m := 0) (Core.calls_map _ (Part.none_steer ..)) fun _ => calls_add (m := 0) ih fun _ => trivial
  rcases o with ⟨no, _⟩ | ⟨no, _⟩ <;> simp only [FirmUp.verdict] <;> cases s.stored[no]?
  · trivial
  · exact calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_add (n := 0) (m := 0) (calls_add (n := 0) (m := 0) (pt ..)
      fun _ => calls_add (m := 0) (pt ..) fun _ => trivial) fun _ => calls_add (m := 0) (Core.calls_map _ (each _)) fun _ => trivial
  · trivial
  · exact Core.calls_map _ (calls_one _)

end Moulin.Proof.Real.Firm.Wide

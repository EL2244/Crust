import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeAdds
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Spec.Rows
import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Channels.LateSpec
noncomputable section
namespace Moulin.Proof.Late
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (tools lasts)
open Common.Hop (Solver)
open Shared.Gauss.Top (Asks Owed Credit)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (rules tally)
variable {G : MoulinUnaided.Box.Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

theorem Owed.profile {I Q β I' Q' β' D : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {o o'} {data : L.σ → D} {fits c w e}
    (h : Owed L o o' data fits c w e) : L.Profile o o' c := let ⟨_, _, _, r, _⟩ := h; (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
variable {k last}

variable (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
omit hl in
theorem asks {I Q β I' Q' β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {o c m Inv}
    (p : L.Profile o (fun _ => false) c) (s : L.Steps o (onBelow fun _ => true) Inv m) : Asks L.run o fun N => m * (N + 2) :=
  fun A N h => (tools.passes _ _ _ _ _ _ _ _ L _ _ c p).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ L _ _ A N h).1 _ _ s)
end Moulin.Proof.Late

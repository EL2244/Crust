import Moulin.Proof.Majority.Sure.LastSplit
import MoulinUnaided.Proof.Shared.FirmStringAfter
import MoulinUnaided.Whole.Lines
import MoulinUnaided.Whole.StrongWin
open Moulin.Engine MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.StrongWin
noncomputable section
namespace MoulinUnaided.Whole.Lines.Listed
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Marking (Whole)
open MoulinUnaided.Whole.StrongWin.Flat (onPlea)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (nb : ℕ) (last : α → State G → Moulin.Proof.FirmUp.Book → X Bool)

abbrev flat (strict : Bool) := CrsLayer.Any.entire strict sidOf (fun no => (recOf no).run) Marking.Whole (Early l G)
  (Firm.booked true last) (rules G nb)
abbrev line (x : Fin 128) := CrsLayer.entire (but x) sidOf (fun no => (recOf no).run)
  (Firm.booked true last) (rules G nb)
abbrev apart (idle : Box.Party G × Moulin.Engine.Task (eng G)) (x : Fin 128) (name : (ℕ → ℕ) → α → α) :=
  Lines.apart l nb (fun (_ : α) (_ : State G) => pure false) idle x name
def Splits : Prop := ∀ (G : Box.Setup) l nb (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)), G.Ok → (∀ x ∈ lines l, Idle x (idle x)) → ∀ byMsg B,
  (flat l nb (StrongWin.verdict (G := G) byMsg) true).chance B ≤
    ∑ x ∈ lines l, (line nb (StrongWin.verdict byMsg) x).chance ((apart l nb (idle x) x onPlea).run B)
end MoulinUnaided.Whole.Lines.Listed

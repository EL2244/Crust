import Refine.Seed.Proof.BatchTop.Base
import Refine.Seed.Proof.SessionTop.CarriesTools
import Seed.Proof.PhaseLift

/-! # What the wrapper keeps of the machine's state -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)

variable {st : setup.Setup} {G : Given st} (T : Posts) (Nm : Names st) (vk : Holder → Vk) (y : Y G)

/-- The call hands in a signature under the unread key of a party on a message that its holder did not sign. -/
def Forged (g : Ghost G) (a : Holder) (c : CCall G) : Prop := a.1 ∈ committee st ∧ ¬ Read g.σ a ∧
  ∃ o ∈ offered T Nm vk y g c, o.1 = a ∧ (sig G a.2).verify (vk a) o.2.1 o.2.2 ∧ (a, o.2.1) ∉ g.signed

/-- The game of Seed.Statement.PhaseDigests as a pure host. -/
def dS (c : DCall (frame G).toCore Dig) (σ : Scene F (τ G)) : c.Reply Wide Key × Scene F (τ G) :=
  serveD (kem G) y.1 y.2.1 y.2.2 c σ

/-- Two states differ in their points alone. -/
def Near {τ : _root_.Seed.Phase.Types} (m m' : Member F τ) : Prop := ∃ a b, m' = lift a b m
/-- Held dealings and joins are those of parties, and went (T go signatures came) holds exactly from the step digits on. -/
structure Tidy {τ : _root_.Seed.Phase.Types} (C : Finset F) (m : Member F τ) : Prop where
  held : ∀ i, (m.held i).isSome → i ∈ C
  joins : ∀ J ∈ m.joins, ∀ i, (J i).isSome → i ∈ C
  went : m.went ↔ m.last = some .digits ∨ m.last = some .spreadKeys ∨ m.last = some .gatherKeys ∨ m.last = some .show

/-- The wrapper's shadow follows the machine's state. -/
structure Follows (s : ShadowOf (Y G) (τ G)) (g : Ghost G) : Prop where
  corrupt : s.σ.corrupt = g.σ.corrupt
  wiped : s.σ.wiped = g.σ.wiped
  exposed : s.σ.exposed = g.σ.exposed
  trail : s.trail = g.trail
  known : s.known = g.known
  near : ∀ j, Near (g.σ.mem j) (s.σ.mem j)
  tidy : ∀ j, Tidy (committee st) (g.σ.mem j)
  own : ∀ j, (g.σ.mem j).last = some .join → let q := (host y).plan; let m := g.σ.mem j
    s.own j = (keyPair q ((host y).tables (nameOf q m) fun _ => none) (nameOf q m) j (seedOf q ((host y).env j) m)).1

end Refine.Seed.BatchTop.Proof.Wrap

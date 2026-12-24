import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeCalls
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Committees.Firm.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open _root_.Common (Layer Nothing)
open Common.Hop (raise)
open MoulinUnaided.Whole.Parts.Layouts (via_calls)
open Moulin.Proof.Box (X)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem via_once {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x, Law.Calls c' (h x) (1 * (c x).toNat)) {p : Prog Q R β} {n : ℕ} (hp : Law.Calls c p n) : Law.Calls c' (p.via h) n :=
  one_mul n ▸ via_calls hh hp
end MoulinUnaided.Whole.Committees.Firm.Wide

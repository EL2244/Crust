import Moulin.Proof.Chain.Unroll
import MoulinUnaided.Proof.Shared.RowCells
import MoulinUnaided.Proof.Whole.Channels.LateWholeRows
import MoulinUnaided.Whole.Parts.Rules
open Moulin.Proof Moulin.Proof.Box Moulin.Proof.Unroll MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply naming)
open MoulinUnaided.Whole.Parts.Solvers
open _root_.Common (Layer Gains Nothing Sends onBelow)
open Common.Hop (tools lasts lower)
open Common.Hop (Solver)
open Shared.Gauss.Top (Owed)
open Moulin.Proof.Late.Wide (fits_of none_expand)
open Moulin.Proof.Chain (toOne toCore toKey toSis)
open Moulin.Proof.Box (X)
open Moulin.Proof.Unroll (Small Kept Unrolls small_all small_zero small_none kept_of)
variable {G : Box.Setup} {k : Kit G}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem small_planted {I Q β : Type} {R : Q → Type} {C} {U : Layer I R β Unit Moulin.Proof.Box.Call.Reply Output} {o ok}
    (h : Moulin.Proof.Unroll.Small (U.comp (toCore C)) o Chain.Ask.isOra (Room G)) :
    Moulin.Proof.Unroll.Small (Chain.Wide.planted C U ok) (ExpandA.Ask.isOra o) Chain.Ask.isOra (Room G) := by
  have full (q) : Nonempty (Moulin.Proof.Unroll.Kept (Chain.Wide.planted C U ok) (.inr (.inl q)) ↪ Room G) := kept_of inFull
  rintro (q | ⟨c, hc⟩) s hx
  · by_cases e : q.1 = rhoOf s.1.2.2.1
    · exact (show (Chain.Wide.planted C U ok).host (.x q) s = _ from if_pos e) ▸ trivial
    · exact (show (Chain.Wide.planted C U ok).host (.x q) s = _ from if_neg e) ▸ ⟨fits_of (full q), fun _ => trivial⟩
  · refine Law.calls_map.2 (Hop.calls_via (k := 1) (h c s.1 hx) ?_)
    rintro (y | z | _ | rho | _)
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · by_cases e : rho = rhoOf s.1.2.2.1
      · exact (show Chain.Wide.streamed U _ (.inr (.inr (.a rho))) = _ from if_pos e) ▸ ⟨(one_mul _).ge, fun _ => trivial⟩
      · refine (show Chain.Wide.streamed U _ (.inr (.inr (.a rho))) = _ from if_neg e) ▸ none_expand (fun q => ?_) _ _
        exact ⟨fits_of (full q), fun _ => trivial⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
end MoulinUnaided.Whole.Parts.Wide

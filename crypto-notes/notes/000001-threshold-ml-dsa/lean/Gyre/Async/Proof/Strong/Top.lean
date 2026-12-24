import Gyre.Async.Proof.Ordinary.All
import Gyre.Async.Proof.Strong.Carry
import Gyre.Async.Proof.Strong.IdealTop
open Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
attribute [local irreducible] Coin.unif Arith.box prepare Setup.sim marker routed world Gyre.Online.toStock
  Gyre.Online.toMlwe Gyre.Online.game keyed toOnline

theorem marked_terms {p : Game.Setup L} {H Ex} {𝒜 : Adv L} {q a passes : ℕ} (hb : Bounded 𝒜 q a) (hL : 6 ≤ passes) (S) :
    PrH H (do world (fun _ => none) Ex (marker p H S 𝒜) marked (← Coin.unif Com)) ≤ terms p H Ex (p.sim H S 𝒜) passes := by
  refine (marked_le p H Ex S 𝒜).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [route_view H Ex (marker p H S 𝒜) (fun g => decide (g.ct.length = i + 1)) i]
  exact (mark_le p H Ex S 𝒜 i).trans (((online_holds H Ex _).2.1.le).trans
    (Gyre.Online.unforgeable H Ex p.N passes _ ((online_holds H Ex _).2.2 _ (Ordinary.gives hb S i)) hL).2)

theorem unforgeable : Unforgeable L := by
  intro p H Ex 𝒜 q a passes hp hB h𝒜 hL
  have hw := (carries p 𝒜 hp hB).1 q a h𝒜
  filter_upwards [Coupling.Strong.engine p H Ex (wrap p 𝒜) q a hp hw, carried p H Ex 𝒜 hp hB] with S e1 e2
  have e3 := hide_chain H Ex (marker p H S (wrap p 𝒜)) marked p.NC (marker_commits H p S (wrap p 𝒜))
  have e4 := marked_terms (p := p) (H := H) (Ex := Ex) hw hL S
  unfold cost
  linarith
end Gyre.Async.Strong

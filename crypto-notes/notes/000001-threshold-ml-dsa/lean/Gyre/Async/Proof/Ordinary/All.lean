import Gyre.Async.Proof.Binding.Sum
import Gyre.Async.Proof.Digests.All
import Gyre.Async.Proof.Online.Base
import Gyre.Async.Statement.Game.Ordinary
open Gyre.Async.Circuit Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Ordinary
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

attribute [local irreducible] Gyre.Online.toStock Gyre.Online.toMlwe Gyre.Online.game keyed toOnline
omit [Fintype L] in
theorem keyed_le {p : Game.Setup L} {H Ex} {𝒮 : User} {passes : ℕ} (h : ∀ i, Gives (routed Ex 𝒮 i) p.N) (hL : 6 ≤ passes) :
    ∑ i ∈ Finset.range p.NG, PrH H (keyed wins Ex (routed Ex 𝒮 i)) ≤ terms p H Ex 𝒮 passes :=
  Finset.sum_le_sum fun i _ => ((online_holds H Ex _).1.le).trans
    (Gyre.Online.unforgeable H Ex p.N passes _ ((online_holds H Ex _).2.2 _ (h i)) hL).1
theorem asks_le {H Ex} {𝒮 : User} {N i : ℕ} (h : Gives (routed Ex 𝒮 i) N) (passes pk) :
    (Gyre.Online.toStock _ passes (forger H Ex 𝒮 i) pk).Calls Sum.isRight N :=
  Gyre.Online.asksOnce' _ passes N _ ((online_holds H Ex _).2.2 _ h) pk
theorem gives {p : Game.Setup L} {H Ex} {𝒜 : Adv L} {q a : ℕ} (hb : Bounded 𝒜 q a) (S i) :
    Gives (routed Ex (p.sim H S 𝒜) i) p.N := fun rho A t v => (routed_counts p H Ex S 𝒜 hb i rho A t v).2.1
theorem unforgeable : Unforgeable L := ⟨Bind.unbound_le, fun p H Ex 𝒜 q a passes hp hB hb hL => by
  have hw := (carries p 𝒜 hp hB).1 q a hb
  refine ⟨?_, fun S i => asks_le (gives hw S i) passes⟩
  filter_upwards [all_hold.2.2.2 p H Ex 𝒜 q a hp hB hb] with S e
  have := keyed_le (H := H) (gives (p := p) (H := H) (Ex := Ex) hw S) hL
  unfold Setup.bound at e
  linarith⟩
end Gyre.Async.Ordinary

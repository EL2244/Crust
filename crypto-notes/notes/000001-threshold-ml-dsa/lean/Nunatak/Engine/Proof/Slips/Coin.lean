import Nunatak.Engine.Proof.Slips.CoinBound
import Nunatak.Engine.Proof.Hosts.Settles
/-! # The first slip is a false coin

The structural invariant of live states gives what the bound on false coins needs of the engine. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol

/-- The structural invariant gives the facts that the steps need. -/
theorem facts_of_good {F : Field₂} {M : EtaMac} {c : Corruption} {z : RState F M} (h : z.Good c) : Facts c z where
  one := h.names.one
  runs := h.names.runs
  honest r hr := (h.honest r hr).2
  bare r hr e := (h.noPart r hr (h.noName r hr (h.otherName r hr e)).1).1
  bodies := h.bodies
  old x hx ok o ho := (h.names.old x hx ok o ho).1

theorem structure_holds : Structure := fun W _ _ Fpr c a s piece keys =>
  ⟨engine_slips _ a.2 c piece, fun z => z.Good c, RState.good_init c, fun _ => facts_of_good,
    fun x z st hz _ => engine_good _ a.2 c piece (settles_random W c a s piece Fpr keys) x z st hz⟩

/-- **The first slip is a false coin** with chance at most the count of bodies from a corrupt signer over the size of the field
of the check. -/
theorem firstCoin : FirstSlip .coin := firstSlip_of structure_holds
end Nunatak.Engine.Coin

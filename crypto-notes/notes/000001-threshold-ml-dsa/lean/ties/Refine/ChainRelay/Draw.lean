import Refine.ChainRelay.Main
import Refine.ChainRelay.Proof.Drawn
/-! # What peers draw from a translated relay -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std chain_relay

/-- **The draw**, for each run of the code. By Queues the Fills that it sends are those of the turns. -/
def Draws : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (calls : List Call) s out,
    (∀ c ∈ calls, c.event.Small) → Plays LI HI C calls s out → Spec.Drawn C (calls.map (·.event)) out

theorem draws : Draws := fun w _ _ _ _ _ _ _ _ small h => by
  obtain ⟨-, -, -, -, -, -, priced, floored, ordered⟩ := h.holds w small
  exact Spec.drawn priced floored ordered

/-- **The draw in any run of the code.** -/
def Mixes : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (calls : List Call) s out,
    (∀ c ∈ calls, c.event.Small) → Plays LI HI C calls s out → Spec.Mixed C (calls.map (·.event)) out

theorem mixes : Mixes := fun w _ _ _ _ _ _ _ _ small h => by
  obtain ⟨-, -, -, -, -, -, priced, floored, ordered⟩ := h.holds w small
  exact Spec.mixed priced floored ordered

end Refine.ChainRelay

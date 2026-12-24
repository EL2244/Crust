import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.Link.All
import Aggregate.Inner.Proof.Machine.Top
import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Inner.Proof.Verifier.Top

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Fields (K E4)
open Aggregate.Iop.Inner.Top Top

theorem base_count (S : Statement) (f₁ : Tab K) (h : S.Fits) (hc : ¬ S.Counted) :
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ c ∈ out, c.Holds S.data)
      (S.parts.tree f₁) := by
  have hx : S.parts.XLinkOk (1 / 2 ^ 218) (XLink.xlink S.pins.n S.pins.g₁) :=
    XLink.xlink_sound K E4 S.parts _ (sizes h) (by rw [Top.card_E4]; norm_num)
  have hm := machine_sound K E4 S.parts S.M _ S.pins.width _ h.2.1 (fits h) (by
    obtain ⟨hp, -, -, hn, -, -, -, h1, h2, h3, h4, h5, -⟩ := h
    rw [Top.card_E4]; exact machine_ok hp S.M hn h1 h2 h3 h4 h5) hx
  change Doomed _ S.parts.Out _
  rw [Parts.tree_eq]
  exact all_draw fun _ _ => Parts.wait_machine fun _ _ _ t => refuse_bind _ (hm.2 hc t)

end Aggregate.Iop.Inner

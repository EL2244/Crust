import Refine.GlazeLasting.Statement.SetupCalls
import Refine.GlazeLasting.Proof.Setup.Share.Hand
import Refine.GlazeLasting.Proof.Setup.Share.Deal
/-! # Steps 1 to 3 of the set-up -/
namespace Refine.GlazeLasting.Setup

theorem Shares.claim : Shares.Claim := fun w64 =>
  ⟨fun dg x hs hp hd hx lv => Share.hand_over_spec w64 hs hp.1 hp.2 hd dg x hx lv,
    fun own j x hs hd _ hj hx lv => Share.of_pair_spec hd hs.2.2.2.2.2.2 own j hj x hx lv,
    fun dg x hs hp hd hx lv => Share.raise_spec w64 hs hp.1 hd dg x hx lv,
    fun dg o w hs hp ho lv lw => Share.deal_spec w64 hs hp.1 hp.2 dg o w ho lv lw⟩

end Refine.GlazeLasting.Setup

import Refine.GlazeLasting.Proof.Wide.Chain
import Refine.GlazeLasting.Proof.Wide.Pads
/-! # Pads modulo Q and chains -/
namespace Refine.GlazeLasting

theorem Streams.wideClaim : Streams.WideClaim := fun _ _ _ =>
  ⟨fun _ values hp hs hx hv hn => Pads.add_zero_q_runs hp hs hx values hv hn, fun k count hd hs hc hn => Draws.chain_spec hd hs k count hc hn⟩

end Refine.GlazeLasting

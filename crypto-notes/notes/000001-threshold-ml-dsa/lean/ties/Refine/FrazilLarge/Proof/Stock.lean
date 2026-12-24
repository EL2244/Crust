import Refine.FrazilLarge.Proof.Stock.Calls
import Refine.FrazilLarge.Proof.Stock.Attempts
/-! # The claims on stock.rs -/
namespace Refine.FrazilLarge
open Aeneas.Std.WP Stock

theorem items_holds : Items := fun W =>
  have : Fact Refine.SeedEngine.Words64 := ⟨W⟩
  ⟨fun _ p o hk hp ho sets i hs hi => ⟨fun x _ hx => spec_mono (attempt_spec p x sets i o hx (hp.seated hk) ho hs hi) fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.u, h.2.2.2.mu, hp.same.1 ▸ h.2.2.2.blinds, h.2.2.2.w⟩,
    fun x hx => kit_spec p x sets i o hx (hp.seated hk) ho hs hi⟩,
   fun _ _ _ _ _ _ => attempt_unique, fun _ _ _ _ _ _ => kit_unique, bit_spec, load_spec⟩
theorem stocks_holds : Stocks := by
  refine ⟨default_spec, begins_spec, fun s => ⟨batch_spec s, fun b h hh => ?_, sweep_spec s⟩⟩
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  exact count_spec s b hb

end Refine.FrazilLarge

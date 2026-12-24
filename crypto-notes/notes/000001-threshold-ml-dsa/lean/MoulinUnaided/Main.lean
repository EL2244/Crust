import MoulinUnaided.Proof.Second.Top
/-! # The theorems on unaided Moulin over ideal preprocessing and ideal channels -/
namespace MoulinUnaided

theorem core_simulated : Core.Simulated := Core.simulated
theorem to_core : ToCore := toCore_holds
theorem online : Online := online_of toCore_holds Core.simulated
theorem reduction_counts : Counted := counted
theorem composes : Composes := secure_of_toCore toCore_holds
theorem added_terms : Small := small

end MoulinUnaided

import Refine.FrazilLarge.Proof.Dealer.Deal
/-! # Keys from a dealer -/
namespace Refine.FrazilLarge
open Refine.SeedEngine Proof.Dealer

theorem deals_holds : Deals := fun W => have : Fact Words64 := ⟨W⟩; deal_spec
theorem receives_holds : Receives := fun W => have : Fact Words64 := ⟨W⟩; take_spec

end Refine.FrazilLarge

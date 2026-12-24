import MomentMatching.Near.Proof
/-! # The floor for every rule: the theorems -/
namespace MomentMatching

theorem nearFloor : NearFloor := Proof.Near.nearFloor_holds

theorem nearSlope : NearSlope := Proof.Near.nearSlope_holds

end MomentMatching

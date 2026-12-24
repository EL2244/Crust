import SeedEngine.OnFamily.Proof

/-! # The engine on a covering: the theorems -/
namespace SeedEngine.OnFamily

theorem membersOnly : MembersOnly := Proof.membersOnly
theorem realizes : RealizesCovered := Proof.realizesCovered
theorem atSize : CoveredAtSize := Proof.coveredAtSize
theorem hides : HidesCovered := Proof.hidesCovered
theorem passes : PassesCovered := Proof.passesCovered

end SeedEngine.OnFamily

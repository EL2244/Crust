import MoulinTracked.Proof.Profile18
import MoulinTracked.Proof.Profile35
import MoulinTracked.Proof.Table
import MoulinTracked.Proof.Moments
/-! # The rejection theorems for tracked Moulin's nonces -/
namespace MoulinTracked
open Rejection

theorem rejection18 : Claim18 := Proof.Profile18.claim
theorem rejection35 : Claim35 := Proof.Profile35.claim
theorem rejectionTable : Table.Claim := Proof.Game.Tab.claim
theorem moments18 : Moments source18 := Proof.Game.moments18
theorem moments35 : Moments source35 := Proof.Game.moments35
theorem momentsTable : Moments Table.source := Proof.Game.momentsTable

end MoulinTracked

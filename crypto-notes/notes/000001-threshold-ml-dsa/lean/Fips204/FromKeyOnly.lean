import Fips204.Proof.FromKeyOnly
/-! # From key-only forgery to Algorithms 2 and 3 -/
namespace Fips204.Main
theorem emptyContext : EmptyContext := Fips204.emptyContext_holds
theorem fromKeyOnly : FromKeyOnly := Fips204.fromKeyOnly
theorem keyOnlySize : KeyOnlySize := Fips204.keyOnlySize
theorem targetExists : TargetExists := Fips204.targetExists
end Fips204.Main

import Ogive.Proof.Terms.Stored
import Ogive.Proof.Terms.Until
import Ogive.Proof.Terms.Risk
/-! # The claims on terms -/
namespace Ogive
theorem hidesTerms : HidesTerms := hidesTerms_of termsPlain termsStored termsUntil termsRisk
theorem watchesTerms : WatchesTerms := watchesTerms_of termsPlain termsStored termsUntil termsRisk
theorem entersTerms : EntersTerms := entersTerms_of watchesTerms
end Ogive

import Pingo.Folding.Proof.Field
import Pingo.Folding.Proof.Digests
import Pingo.Folding.Proof.Design
/-! # Pingo, the folding: the theorems -/
namespace Pingo.Folding

theorem isPrime' : IsPrime := prime_prime
theorem complete' : Complete := complete
theorem weights' : Weights := weights
theorem level' : Level := level
theorem last' : Last := last
theorem affine' : Affine := affine
theorem affineTotal' : AffineTotal := affineTotal
theorem hides' : Hides := hides
theorem hidesNear' : HidesNear := hidesNear
theorem fiatShamir' : FiatShamir := fiatShamir
theorem fiatShamirRead' : FiatShamirRead := fiatShamirRead
theorem clashes' : Clashes := clashes
theorem digests' : Digests := digests
theorem logs' : Logs := logsClaim
theorem completeHashed' : CompleteHashed := completeHashed
theorem joined' : Joined := joined
theorem hidesHashed' : HidesHashed := hidesHashed
theorem hidesMany' : HidesMany := hidesMany
theorem fromRelation' : FromRelation := fromRelation
theorem mass' : Mass := mass
theorem soundAtDesign' : SoundAtDesign := soundAtDesign
theorem hidesAtDesign' : HidesAtDesign := hidesAtDesign

end Pingo.Folding

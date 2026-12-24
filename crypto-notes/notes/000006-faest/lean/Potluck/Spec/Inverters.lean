import Potluck.Spec.Levels
/-! # The inverters only test keys. The proof is in `Potluck/Inverters.lean`. -/
namespace Faest

/-- The probability that one of the keys tested for an honest public key is valid. -/
def Ctx.hits (C : Ctx) (tested : PK C.P → Prog C.O (List C.Key)) : Rat :=
  (C.keyGen (S := Sig.empty)).expect fun kp => probROM ((tested kp.2).bind fun l => .pure (l.any (C.validKey kp.2)))

/-- Each inverter succeeds exactly when one of its tested keys is valid. `Resources` and `PreResources` bound their number. -/
def InvertersTest : Prop := ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
  let C := faest s T skWithX
  (∀ A, C.advOW (C.inverterCapped A) = C.hits (C.testedCapped A) ∧
    C.advOW (C.sufInverterCapped A) = C.hits fun pk => (C.sufTestedCapped A pk).lift C.sprAnswer) ∧
  ∀ strong A, C.advOW (Single.inverter C strong A) = C.hits (Single.tested C strong A)

end Faest

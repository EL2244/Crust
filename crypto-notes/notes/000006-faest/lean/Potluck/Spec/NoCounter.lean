import Potluck.Spec.PreGame
import Faest.Spec.NoCounter
/-! # FAEST′ finds a counter, whatever the forger does (proved in `Potluck/NoCounter.lean`) -/
namespace Faest
open Prog hiding pure bind

/-- In `preGame`, some call that signs or finishes a presignature returns no signature. -/
def Ctx.failsPre (C : Ctx) (k : C.Key) (pk : PK C.P) (A : C.PreForger) : Prog C.O Bool := do
  pure ((← (A pk).simulate (C.preOracles k pk) {}).2.signed.any (·.2.isNone))

/-- For every key pair. The second bound needs no limit on the queries. -/
def PreSomeSignFails : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    let ε := 2 ^ (12 * C.P.lam + 64) * C.epsNone
    ε ≤ 1 / 2 ^ 2600 ∧ ∀ k pk A,
      (∀ q qs qp, C.PreBounded A q qs qp → probROM (C.failsPre k pk A) ≤ (q .H23 + qs + qp : Nat) * C.epsNone) ∧
      probROM (C.failsPre k pk A) ≤ ε

/-- The event occurs exactly when the forger gets no signature for a message, or for a presignature that it may finish. -/
def PreFailuresAreSeen : Prop := ∀ (C : Ctx) k pk A, C.failsPre k pk A = do
  pure (← ((A pk).noticing (S := C.PreSig) fun
    | .sign .., σ => σ.isNone
    | .fin .., r => r.any (·.2.isNone)
    | _, _ => false).simulate (C.preOracles k pk) {}).1

end Faest

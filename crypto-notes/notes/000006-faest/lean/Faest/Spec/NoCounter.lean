import Faest.Spec.Statement
/-! # Signing finds a counter, whatever the forger does (proved in `Faest/Proof/NoCounter.lean` and `Faest/Main.lean`)

The statements hold for every key pair, so the forger may know the key. The event is that at least one signing query
fails, so a failure that repeats counts once. -/
namespace Faest
open Prog hiding pure bind

/-- The probability that `2^32` independent challenges are all rejected. -/
def Ctx.epsNone (C : Ctx) : Rat := (1 - C.pAdm) ^ 2 ^ 32

/-- Some signing query of the game of `advEUFWire` and `advSUFWire` returns no signature. -/
def Ctx.failsWire (C : Ctx) (det : Bool) (k : C.Key) (pk : PK C.P) (A : C.WForger) : Prog C.O Bool := do
  pure ((← (A pk).simulate (C.wireOracles det k pk) []).2.any (·.2.isNone))

/-- The same in the game of `advEUF` and `advSUF`, where the forger chooses `ρ`. -/
def Ctx.failsRho (C : Ctx) (k : C.Key) (pk : PK C.P) (A : C.Forger) : Prog C.O Bool := do
  pure ((← (A pk).simulate (C.realOracles k pk) []).2.any (·.2.isNone))

/-- One chance for each signing query and each query to `H₂³`. -/
def SomeSignFails : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.epsNone ≤ 1 / 2 ^ 5800 ∧ ∀ k pk q qs,
      (∀ det A, C.WBounded A q qs → probROM (C.failsWire det k pk A) ≤ (q .H23 + qs : Nat) * C.epsNone) ∧
      (∀ A, C.Bounded A q qs → probROM (C.failsRho k pk A) ≤ (q .H23 + qs : Nat) * C.epsNone)

/-- With any number of queries: one chance for each string `chall₂ ‖ a`. -/
def SomeSignFailsUnbounded : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    let ε := 2 ^ (10 * C.P.lam + 64) * C.epsNone
    ε ≤ 1 / 2 ^ 3000 ∧ ∀ k pk,
      (∀ det A, probROM (C.failsWire det k pk A) ≤ ε) ∧ (∀ A, probROM (C.failsRho k pk A) ≤ ε)

/-! ## The events are the failures that the forger sees -/

/-- Run a program, and say whether one of the answers that it got was a failure. -/
def Prog.noticing {S : Sig} {α : Type} (failed : (q : S.Q) → S.R q → Bool) : Prog S α → Prog S Bool
  | .pure _ => .pure false
  | .unif n k => .unif n fun i => noticing failed (k i)
  | .query q k => .query q fun r => (noticing failed (k r)).bind fun later => .pure (failed q r || later)

/-- Both events occur exactly when the forger gets no signature for some query. -/
def FailuresAreSeen : Prop := ∀ (C : Ctx) k pk,
  (∀ det A, C.failsWire det k pk A = do
    pure (← ((A pk).noticing (S := C.WSig) fun | .ro _, _ => false | .sign _, σ => σ.isNone).simulate
      (C.wireOracles det k pk) []).1) ∧
  ∀ A, C.failsRho k pk A = do
    pure (← ((A pk).noticing (S := C.AdvSig) fun | .ro _, _ => false | .sign .., σ => σ.isNone).simulate
      (C.realOracles k pk) []).1

/-- For one signing query and no hash query, the bound of `SomeSignFails` is an equality. -/
def OneSignFails : Prop := ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
  let C := faest s T skWithX
  ∀ k pk msg rho out, let A : C.Forger := fun _ => .query (.sign msg rho) fun _ => pure out
    C.Bounded A (fun _ => 0) 1 ∧ probROM (C.failsRho k pk A) = C.epsNone

end Faest

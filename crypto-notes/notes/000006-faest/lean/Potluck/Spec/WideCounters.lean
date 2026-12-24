import Potluck.Spec.BlackBoxV3
import Potluck.Spec.Counters
/-! # The search for a counter in FAEST[32 + e] (proved in `Potluck/BlackBox/V3Counters.lean`) -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind

/-- Some signing query of `wideSufGame` or `wideKeyGame` returns no signature. -/
def wideFails (C : Ctx) (e : Nat) (k : C.Key) (pk : PK C.P) {α : Type} (B : Prog C.WSig α) : Prog C.O Bool := do
  pure ((← B.simulate (wideOracles C e k pk) []).2.any (·.2.isNone))

/-- For every width, key pair and number of queries. The signer tries the counters with `hi = 0`. -/
def WideSignFails : Prop := ForSets fun _ C => ∀ e k pk α (B : Prog C.WSig α) H,
  (C.HasCounters (fun q => H (widen 0#e q)) → probWith H (wideFails C e k pk B) = 0) ∧
  prob5 H (wideFails C e k pk B) ≤ 1 / 2 ^ 3000 ∧ probROM (wideFails C e k pk B) ≤ 1 / 2 ^ 3000

/-- At width 32 it is the event of `SomeSignFails` for randomised signing, and at every width one query fails with probability `epsNone`. -/
def WideFailuresAreSeen : Prop := ∀ (C : Ctx) k pk,
  (∀ A : C.WForger, wideFails C 0 k pk (A pk) = C.failsWire false k pk A) ∧
  ∀ e msg, probROM (wideFails C e k pk (ask (S := C.WSig) (.sign msg))) = C.epsNone

end Faest.BlackBox.V3

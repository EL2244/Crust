import Faest.Spec.NoCounter
import Faest.Spec.QSUF
import Faest.Spec.IdealCipher
/-! # Signing finds a counter, whatever a quantum forger does (proved in `Faest/QProof/NoCounter.lean`)

Since the bound of `SomeSignFailsUnbounded` counts strings `chall₂ ‖ a` and no queries, it also holds for forgers that query
the hash functions in superposition. -/
namespace Faest
open Prog hiding pure bind

/-- Run a program until one of its classical calls fails, and say whether one did. -/
def QProg.untilFailure {S : Sig} {m d : Nat} {α : Type} (failed : (q : S.Q) → S.R q → Bool) : QProg S m d α → QProg S m d Bool
  | .pure _ => .pure false
  | .unif n k => .unif n fun i => untilFailure failed (k i)
  | .query q k => .query q fun r => if failed q r then .pure true else untilFailure failed (k r)
  | .gate U h k => .gate U h (untilFailure failed k)
  | .measure b k => .measure b fun r => untilFailure failed (k r)
  | .qquery x put h k => .qquery x put h (untilFailure failed k)

/-- Some call of `A` to the oracles `h`, which start in the state `s`, fails. -/
def QProg.failsAt {S S' : Sig} {m d : Nat} {α σ : Type} (A : QProg S m d α) (failed : (q : S.Q) → S.R q → Bool)
    (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (s : σ) : QProg S' m d Bool :=
  ((A.untilFailure failed).simulate h (fun _ _ => none) s).bind (.pure ·.1)

def Ctx.noSignature (C : Ctx) : (q : Ctx.WQ) → C.WSig.R q → Bool
  | .ro _, _ => false
  | .sign _, σ => σ.isNone

/-- For every key pair, every way to draw `ρ` and every function `E` in the generator, such as AES or a draw of the ideal
cipher, in the games of existential and of strong forgery. -/
def QSomeSignFails : Prop := ForSets fun _ C₀ => ∀ E,
  let C := { C₀ with E := E }
  ∀ rho k pk (A : C.QForger),
    probQROM ((A.run pk).failsAt C.noSignature (C.qOracles rho k pk) []) ≤ 1 / 2 ^ 3000 ∧
    probQROM ((A.run pk).failsAt C.noSignature (C.qSufOracles rho k pk) []) ≤ 1 / 2 ^ 3000

/-- On classical forgers it is the event of `SomeSignFails`. For quantum forgers it includes every run that ends with a failure
on record. -/
def QFailuresAreSeen : Prop := ∀ (C : Ctx) k pk,
  (∀ det A, let B : QProg C.WSig C.P.M 1 (Bits × Bits) := .ofProg (A pk)
    probQROM (B.failsAt C.noSignature (C.qOracles (C.pickRho det) k pk) []) = probROM (C.failsWire det k pk A) ∧
    probQROM (B.failsAt C.noSignature (C.qSufOracles (C.pickRho det) k pk) []) = probROM (C.failsWire det k pk A)) ∧
  ∀ rho (A : C.QForger),
    probQROM (((A.run pk).simulate (C.qSufOracles rho k pk) (fun _ _ => none) []).bind fun r => .pure (r.2.any (·.2.isNone))) ≤
      probQROM ((A.run pk).failsAt C.noSignature (C.qSufOracles rho k pk) [])

end Faest

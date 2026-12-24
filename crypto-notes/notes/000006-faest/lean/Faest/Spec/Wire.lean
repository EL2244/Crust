import Faest.Spec.SUF
/-!
# The textbook games, on bit strings (spec Figs. 8.2, 8.3, 10.1)

The signing oracle takes a message and chooses `ρ` itself. Signatures are bit strings.
`adapt` turns a forger for these games into one for the games of `Games.lean` and `SUF.lean`.
-/
namespace Faest
open Prog hiding pure bind

/-- `m` consecutive `n`-bit strings from the start of `l`. -/
def chunks (n m : Nat) (l : Bits) : Vector (BitVec n) m := Vector.ofFn fun i => ofBits n (l.drop (i * n))

/-- Signature length in bits. -/
def Params.sigLen (P : Params) : Nat :=
  (P.tau - 1) * P.ell + 10 * P.nmult + 4 * P.lam + P.ell + 6 * P.lam + P.tau * P.ncom
    + P.Topen * P.lam + P.lam + 128 + 32

/-- Read the fields in order, without checking the length. -/
def Signature.read (P : Params) (l0 : Bits) : Signature P :=
  let l1 := l0.drop ((P.tau - 1) * P.ell)
  let l2 := l1.drop (10 * P.nmult)
  let l3 := l2.drop (4 * P.lam)
  let l4 := l3.drop P.ell
  let l5 := l4.drop (6 * P.lam)
  let l6 := l5.drop (P.tau * P.ncom)
  let l7 := l6.drop (P.Topen * P.lam)
  let l8 := l7.drop P.lam
  let l9 := l8.drop 128
  { c := chunks _ _ l0, cmult := chunks _ _ l1, ut := (chunks _ _ l2).map GF.mk, d := ofBits _ l3
    a := (chunks _ _ l4).map GF.mk, coms := chunks _ _ l5, nodes := chunks _ _ l6
    ch3 := ofBits _ l7, ivpre := ofBits _ l8, ctr := ofBits _ l9 }

/-- Parsing fails exactly when the length is wrong. -/
def Signature.parse (P : Params) (l : Bits) : Option (Signature P) :=
  if l.length = P.sigLen then some (Signature.read P l) else none

namespace Ctx
variable (C : Ctx)

def verifyBits (pk : PK C.P) (msg s : Bits) : Prog C.O Bool :=
  match Signature.parse C.P s with
  | none => .pure false
  | some σ => C.verify pk msg σ

/-- `ρ`: zero for deterministic signing, otherwise uniform. -/
def pickRho {S : Sig} (det : Bool) : Prog S C.Key := if det then .pure 0 else bits _

def signBits (det : Bool) (k : C.Key) (pk : PK C.P) (msg : Bits) : Prog C.O (Option Bits) := do
  let rho ← C.pickRho det
  let σ ← C.sign k pk msg rho
  pure (σ.map Signature.toBits)

inductive WQ where
  | ro (q : Query)
  | sign (msg : Bits)

abbrev WSig : Sig := ⟨WQ, fun | .ro _ => C.Ans | .sign _ => Option Bits⟩

abbrev WForger := PK C.P → Prog C.WSig (Bits × Bits)

def WQ.isRO (t : Tag) : WQ → Bool
  | .ro q => q.tag = t
  | .sign _ => false

def WQ.isSign : WQ → Bool
  | .ro _ => false
  | .sign _ => true

def WBounded (A : C.WForger) (q : Tag → Nat) (qs : Nat) : Prop :=
  ∀ pk, (∀ t, (A pk).AtMost (WQ.isRO t) (q t)) ∧ (A pk).AtMost WQ.isSign qs

def wireOracles (det : Bool) (k : C.Key) (pk : PK C.P) :
    (q : WQ) → List (Bits × Option Bits) → Prog C.O (C.WSig.R q × List (Bits × Option Bits))
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s)
  | .sign msg, s => (C.signBits det k pk msg).bind fun σ => .pure (σ, (msg, σ) :: s)

def advEUFWire (det : Bool) (A : C.WForger) : Rat :=
  probROM do
    let (k, pk) ← C.keyGen
    let ((msg, σ), signed) ← (A pk).simulate (C.wireOracles det k pk) []
    let ok ← C.verifyBits pk msg σ
    pure (ok && !(signed.map (·.1)).contains msg)

def advSUFWire (det : Bool) (A : C.WForger) : Rat :=
  probROM do
    let (k, pk) ← C.keyGen
    let ((msg, σ), signed) ← (A pk).simulate (C.wireOracles det k pk) []
    let ok ← C.verifyBits pk msg σ
    pure (ok && !signed.contains (msg, some σ))

/-- Choose `ρ` for the forger and encode the signatures it receives. -/
def adaptQuery (det : Bool) : (q : WQ) → Prog C.AdvSig (C.WSig.R q)
  | .ro q => ask (S := C.AdvSig) (.ro q)
  | .sign msg => (C.pickRho det).bind fun rho =>
    (ask (S := C.AdvSig) (.sign msg rho)).bind fun σ => .pure (σ.map Signature.toBits)

def adapt (det : Bool) (A : C.WForger) : C.Forger := fun pk =>
  ((A pk).lift (C.adaptQuery det)).bind fun r => .pure (r.1, Signature.read C.P r.2)

end Ctx
end Faest

import Test.QTape
import Faest.Spec.QSUF
/-! Forgers that use the signing oracle, in the games of FAEST v3 with EM-128f, SHAKE and a tape for the coins. -/
open Faest Test
open Prog hiding pure bind

namespace Faest.Ctx
variable (C : Ctx)
def eufW (det : Bool) (A : C.WForger) : Prog C.O Bool := do
    let (k, pk) ← C.keyGen
    let ((msg, σ), signed) ← (A pk).simulate (C.wireOracles det k pk) []
    let ok ← C.verifyBits pk msg σ
    pure (ok && !(signed.map (·.1)).contains msg)
def sufW (det : Bool) (A : C.WForger) : Prog C.O Bool := do
    let (k, pk) ← C.keyGen
    let ((msg, σ), signed) ← (A pk).simulate (C.wireOracles det k pk) []
    let ok ← C.verifyBits pk msg σ
    pure (ok && !signed.contains (msg, some σ))
example (det A) : C.advEUFWire det A = probROM (C.eufW det A) := rfl
example (det A) : C.advSUFWire det A = probROM (C.sufW det A) := rfl
end Faest.Ctx

def main : IO Unit := do
  let C := ctx .em128f
  let H := shakeOf C
  let tape := seeded 7
  let (k, pk0) ← exec H tape (C.keyGen)
  let m1 : Bits := unpackBits ⟨#[1]⟩
  let m2 : Bits := unpackBits ⟨#[2]⟩
  let own (pk : PK C.P) (m : Bits) (rho : C.Key) : Prog C.WSig Bits :=
    ((C.sign k pk m rho).lift fun q => ask (S := C.WSig) (.ro q)).bind fun o => .pure ((o.map Signature.toBits).getD [])
  let sg (m : Bits) : Prog C.WSig Bits := (ask (S := C.WSig) (.sign m)).bind fun o => .pure (o.getD [])
  let say (name : String) (want got : Bool) := check s!"{name}: {got}" (want == got)
  say "keyGen gives a valid key" true (C.validKey pk0 k)
  let draws ← (List.range 300).mapM fun i => exec H (seeded (1000 + i)) ({ C with owf := fun _ _ => 0 } : Ctx).keyGen
  say "the two low key bits take three values" true ((draws.map (·.1.toNat % 4)).eraseDups.mergeSort == [0, 1, 2])
  let replay : C.WForger := fun _ => (sg m1).bind fun σ => .pure (m1, σ)
  let other : C.WForger := fun pk => (sg m1).bind fun _ => (own pk m2 5).bind fun σ => .pure (m2, σ)
  let again : C.WForger := fun pk => (sg m1).bind fun _ => (own pk m1 5).bind fun σ => .pure (m1, σ)
  let zero : C.WForger := fun pk => (sg m1).bind fun _ => (own pk m1 0).bind fun σ => .pure (m1, σ)
  let moved : C.WForger := fun _ => (sg m1).bind fun σ => .pure (m2, σ)
  -- the oracle's answer verifies: output an own signature on m2 only if it does
  let checks : C.WForger := fun pk => (sg m1).bind fun σ =>
    ((C.verifyBits pk m1 σ).lift fun q => ask (S := C.WSig) (.ro q)).bind fun ok =>
      if ok then (own pk m2 5).bind fun σ => .pure (m2, σ) else .pure ([], [])
  let twice : C.WForger := fun pk => (sg m1).bind fun a => (sg m1).bind fun b =>
      if a == b then (own pk m2 5).bind fun σ => .pure (m2, σ) else .pure ([], [])
  let q (A : C.WForger) : C.QForger := ⟨1, fun pk => .ofProg (A pk)⟩
  for det in [false, true] do
    let run (g : Prog C.O Bool) := exec H tape g
    let rho : Prog C.O C.Key := if det then .pure 0 else bits _
    let qe (A) := qexec H tape ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qEufWith rho (q A) k pk)
    let qs (A) := qexec H tape ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qSufWith rho (q A) k pk)
    say s!"det={det} EUF replay" false (← run (C.eufW det replay))
    say s!"det={det} SUF replay" false (← run (C.sufW det replay))
    say s!"det={det} EUF key, other message after a query" true (← run (C.eufW det other))
    say s!"det={det} EUF key, same message" false (← run (C.eufW det again))
    say s!"det={det} SUF key, same message, other rho" true (← run (C.sufW det again))
    say s!"det={det} SUF key, same message, rho = 0" (!det) (← run (C.sufW det zero))
    say s!"det={det} SUF moved" false (← run (C.sufW det moved))
    say s!"det={det} oracle's signature verifies" true (← run (C.eufW det checks))
    say s!"det={det} two answers equal" det (← run (C.eufW det twice))
    say s!"det={det} QEUF other" true (← qe other)
    say s!"det={det} QEUF same" false (← qe again)
    say s!"det={det} QSUF same, other rho" true (← qs again)
    say s!"det={det} QSUF replay" false (← qs replay)

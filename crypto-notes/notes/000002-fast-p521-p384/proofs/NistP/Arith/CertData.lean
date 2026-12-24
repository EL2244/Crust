import Lean.Data.Json
import NistP.Arith.Check
import NistP.Arith.SlpEquiv
/-!
# Certificates as text

The theorems hold for every certificate, so nothing here is trusted.
-/
namespace NistP.Arith
open Lean

def Poly.toArr (acc : Array Json) : Poly → Array Json
  | .nil => acc
  | .cons c m r => Poly.toArr ((acc.push (toJson c)).push (toJson m)) r

instance : ToJson Poly := ⟨fun p => .arr (p.toArr #[])⟩
instance : FromJson Poly := ⟨fun j => do
  let a ← j.getArr?
  let mut p := Poly.nil
  for k in [0:a.size / 2] do
    let i := a.size / 2 - 1 - k
    p := .cons (← a[2 * i]!.getInt?) (← a[2 * i + 1]!.getNat?) p
  pure p⟩

instance : ToJson Isa.Atom := ⟨fun a => match a with | .c v => toJson (2 * v.toNat + 1) | .n i => toJson (2 * i)⟩
instance : FromJson Isa.Atom :=
  ⟨fun j => do let n ← j.getNat?; pure (if n % 2 = 1 then .c (BitVec.ofNat 64 (n / 2)) else .n (n / 2))⟩
deriving instance ToJson, FromJson for Piece
deriving instance ToJson, FromJson for Cmd
deriving instance ToJson, FromJson for Final
deriving instance ToJson, FromJson for EquivHint
deriving instance ToJson, FromJson for EquivHints
deriving instance ToJson, FromJson for NistP.Expr
deriving instance ToJson, FromJson for Slp

/-- The program that the code follows, with the hints for `check` and for `slpEquiv`. -/
structure Cert where
  prog : Slp
  cmds : List Cmd
  final : Final
  equiv : EquivHints
  deriving ToJson, FromJson, Inhabited

def Cert.ofText (s : String) : Cert :=
  match Json.parse s >>= fromJson? with
  | .ok c => c
  | .error _ => default

/-- The word function maps the side `i` to the side `o` and acts as the chain `t` modulo `m`. -/
def Cert.check (c : Cert) (m : Nat) (i o : Side) (calls : List (Nat × Spec)) (f : Isa.Fn) (t : Chain) : Bool :=
  Arith.check ⟨m, i, o, c.prog⟩ calls f c.cmds c.final && i.elems.length == c.prog.nIn &&
    slpEquiv m c.prog t c.equiv

/-- The same for the program of the certificate itself. -/
def Cert.checkWords (c : Cert) (m : Nat) (i o : Side) (calls : List (Nat × Spec)) (f : Isa.Fn) : Bool :=
  Arith.check ⟨m, i, o, c.prog⟩ calls f c.cmds c.final

/-- `Cert.check` under assumed ranges of nodes. -/
def Cert.checkIf (c : Cert) (m : Nat) (i o : Side) (A : List (Nat × Rng)) (calls : List (Nat × Spec)) (f : Isa.Fn)
    (t : Chain) : Bool :=
  Arith.checkIf ⟨m, i, o, c.prog⟩ A calls f c.cmds c.final && i.elems.length == c.prog.nIn && slpEquiv m c.prog t c.equiv

end NistP.Arith

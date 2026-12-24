import Potluck.Spec.Scheme
/-! # Unforgeability with presignatures (`def:pre` of the paper) -/
namespace Faest
open Prog hiding pure bind

/-- Probability that a program outputs `true` when the hash is the fixed function `H`, for example SHAKE.
(`probROM` is the same for a random oracle.) -/
def probWith {m : Nat} (H : Query → BitVec m) (p : Prog (RO m) Bool) : Rat :=
  (p.lift (S := RO m) (S' := Sig.empty) fun q => .pure (H q)).prob

namespace Ctx
variable (C : Ctx)

/-- Messages that count as signed, each with its signature (`none` if no counter worked). -/
abbrev Signed := List (Bits × Option (Signature C.P))

/-- A forgery is fresh if its message was not signed or, for strong unforgeability, if it is not one of
the signatures on that message. -/
def isFresh (strong : Bool) (signed : C.Signed) (msg σ : Bits) : Bool :=
  !signed.any fun e => e.1 == msg && (!strong || e.2.map Signature.toBits == some σ)

inductive PreQ (C : Ctx) where
  | ro (q : Query)
  | sign (msg : Bits) (rho : C.Key)
  | pre
  | fin (j : Nat) (msg : Bits)

abbrev PreSig : Sig := ⟨PreQ C, fun
  | .ro _ => C.Ans
  | .sign _ _ => Option (Signature C.P)
  | .pre => Pub C
  | .fin _ _ => Option (Vector C.K 7 × Option (Signature C.P))⟩

/-- A forger outputs a message and a signature, both as bit strings. -/
abbrev PreForger := PK C.P → Prog C.PreSig (Bits × Bits)

structure PreState (C : Ctx) where
  /-- in order of creation -/
  presigs : List (Presig C) := []
  used : List Nat := []
  signed : C.Signed := []

def preOracles (k : C.Key) (pk : PK C.P) : (q : PreQ C) → PreState C → Prog C.O (C.PreSig.R q × PreState C)
  | .ro q, s => do pure (← ask (S := C.O) q, s)
  | .sign msg rho, s => do
    let σ ← C.sign' k pk msg rho
    pure (σ, { s with signed := (msg, σ) :: s.signed })
  | .pre, s => do
    let p ← C.freshPresig k pk
    pure (p.pub, { s with presigs := s.presigs ++ [p] })
  | .fin j msg, s =>
    match s.presigs[j]?, s.used.contains j with
    | some p, false => do
      let σ ← C.finish p (← C.digest pk msg)
      pure (some (p.a, σ), { s with used := j :: s.used, signed := (msg, σ) :: s.signed })
    | _, _ => pure (none, s)

def preGame (strong : Bool) (A : C.PreForger) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let ((msg, σ), s) ← (A pk).simulate (C.preOracles k pk) {}
  let ok ← C.verifyBits' pk msg σ
  pure (ok && C.isFresh strong s.signed msg σ)

def PreQ.isRO {C : Ctx} (t : Tag) : PreQ C → Bool | .ro q => q.tag = t | _ => false
def PreQ.isSign {C : Ctx} : PreQ C → Bool | .sign _ _ => true | _ => false
def PreQ.isPre {C : Ctx} : PreQ C → Bool | .pre => true | _ => false

/-- At most `q t` queries to the hash with tag `t`, `qs` signatures and `qp` presignatures. -/
def PreBounded (A : C.PreForger) (q : Tag → Nat) (qs qp : Nat) : Prop :=
  ∀ pk, (∀ t, (A pk).AtMost (PreQ.isRO t) (q t)) ∧ (A pk).AtMost PreQ.isSign qs ∧ (A pk).AtMost PreQ.isPre qp

end Ctx
end Faest

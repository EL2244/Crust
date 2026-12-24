import Signer.CoreDef
import Quant.Q.Closed
import Orc.OctetsDef
/-! The seeds of a key and the masks of signing calls, as a service. P names the calls. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Classical
open Problems (Y Rho bytesOf unifT)

inductive MQ (P : Type) where
  | xof (p : XQ)
  /-- a call under a new name starts -/
  | begin (p : P)
  /-- the mask of the next attempt -/
  | next
abbrev MA := Y ⊕ (Nat → Int)
/-- The names so far, the seed of the last call, and its counter. -/
structure MSt (P β : Type) where
  used : List P
  cur : Option β
  κ : Nat
variable {P β : Type} {G : Reg XQ Y}
def MQ.isXof : MQ P → Nat | .xof _ => 1 | _ => 0
def MQ.isBegin : MQ P → Nat | .begin _ => 1 | _ => 0
def MQ.isNext : MQ P → Nat | .next => 1 | _ => 0
noncomputable def svc (pre : Nat → P → Orc β) (msk : β → Nat → Orc (Nat → Int)) (t : MSt P β) : MQ P → Orc (MA × MSt P β)
  | .xof p => .ask p fun y => .ret (.inl y, t)
  | .begin p => if p ∈ t.used then Prog.fail else (pre t.used.length p).map fun b => (.inr fun _ => 0, ⟨p :: t.used, some b, 0⟩)
  | .next => match t.cur with
    | some b => if t.κ < 7168 then (msk b t.κ).map fun y => (.inr y, { t with κ := t.κ + 7 }) else Prog.fail
    | none => Prog.fail
noncomputable def served (pre : Nat → P → Orc β) (msk : β → Nat → Orc (Nat → Int)) (B : QP G (MQ P) MA Bool) : QP G XQ Y Bool :=
  (B.via (svc pre msk) (fun _ => []) ⟨[], none, 0⟩).map (·.1)

def cut (y : Nat → Int) (n : Nat) : Int := if n < 1792 then y n else 0
/-- The seed ρ'' of a call and its masks, from the oracle. -/
def preK (enc : P → Bytes) (K : Bytes) (_ : Nat) (p : P) : Orc Y := .ask (hpt (K ++ enc p)) .ret
def mskS (y : Y) (κ : Nat) : Orc (Nat → Int) := (Spec.mask (bytesOf y) κ).map cut
/-- Fresh masks. -/
def preU (_ : Nat) (_ : P) : Orc Unit := .ret ()
def mskU (_ : Unit) (_ : Nat) : Orc (Nat → Int) := .coin maskLaw .ret
def rhoOf (b : Bytes) : Rho := Fin.ofNat _ (b.foldr (fun b a => b + 256 * a) 0)
/-- ρ, K and the streams of ExpandS, from ξ. -/
def seedsOf (ξ : Bytes) : Orc (Rho × Bytes × List Bytes) := do
  let x ← hash .shake256 (ξ ++ [8, 7]) 128
  let ss ← (List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512
  pure (rhoOf (x.take 32), x.drop 96, ss)
/-- B on a key from a fresh ξ, with masks from the oracle. -/
noncomputable def seeded (enc : P → Bytes) (B : Rho → List Bytes → QP G (MQ P) MA Bool) : QP G XQ Y Bool :=
  .coin (unifT Seed) fun ξ => (QP.ofProg (seedsOf (bytesOf ξ))).bind fun x => served (preK enc x.2.1) mskS (B x.1 x.2.2)
end MlDsa.Signer.Sd

import Faest.Spec.QGames
import Faest.Spec.OwPrp
/-!
# A2 and single-key PRP security against quantum adversaries

The challenge oracles are classical. The adversaries keep superposition access to the random oracle.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx) {d : Nat}

/-- A2, as `advMU`. -/
def advQMU (η : Rat) (B : QProg C.MuSig C.P.M d Bool) : Rat :=
  max 0 (probQROM (B.lift (C.muOracle true)) - (1 + η) * probQROM (B.lift (C.muOracle false)))

/-- At most `qs` calls, all of them allowed. -/
def QMuBounded (B : QProg C.MuSig C.P.M d Bool) (qs n : Nat) : Prop :=
  B.AtMost C.isNew (fun _ => false) qs ∧ B.AtMost (C.badNew n) (fun _ => false) 0

def qMuAdv (B : QProg C.TreeSig C.P.M d Bool) (h : Nat) : QProg C.MuSig C.P.M d Bool :=
  B.lift (C.muHandler h)

/-! ## The PRP game -/

inductive QPrpQ where
  | ro (q : Query)
  | prp (x : Block)

abbrev QPrpSig : Sig := ⟨QPrpQ, fun | .ro _ => C.Ans | .prp _ => Block⟩

def QPrpQ.isPrp : QPrpQ → Bool
  | .ro _ => false
  | .prp _ => true

def qPrpRealOracle (k : C.Key) : (q : QPrpQ) → Prog C.O (C.QPrpSig.R q)
  | .ro q => ask (S := C.O) q
  | .prp x => .pure (C.E k x)

def qPrpIdealOracle : (q : QPrpQ) → List (Block × Block) → Prog C.O (C.QPrpSig.R q × List (Block × Block))
  | .ro q, t => (ask (S := C.O) q).bind fun a => .pure (a, t)
  | .prp x, t => (lazyPerm x t).noOracle

def qPrpReal (B : QProg C.QPrpSig C.P.M d Bool) : Rat :=
  probQROM ((QProg.ofProg (bits C.P.lam)).bind fun k => B.lift (C.qPrpRealOracle k))

def qPrpIdeal (B : QProg C.QPrpSig C.P.M d Bool) : Rat :=
  probQROM ((B.simulate C.qPrpIdealOracle (fun _ _ => none) []).bind fun r => .pure r.1)

/-- PRP advantage with classical forward queries, in multiplicative form. -/
def advQPRP (η : Rat) (B : QProg C.QPrpSig C.P.M d Bool) : Rat :=
  max 0 (C.qPrpReal B - (1 + η) * C.qPrpIdeal B)

/-- As `prpHandler`, forwarding the random oracle. The state is the number of calls so far. -/
def qPrpHandler (J : Nat) : (q : MuQ C) → Nat → Prog C.QPrpSig (C.MuSig.R q × Nat)
  | .ro q, n => (ask (S := C.QPrpSig) (.ro q)).bind fun a => .pure (a, n)
  | .new mu sets, n => do
    let ivpre ← bits 128
    let a ← ask (S := C.QPrpSig) (.ro ⟨.H4, C.zH4 ivpre mu⟩)
    let iv : BitVec 128 := a.setWidth 128
    let blocks ← mapList (fun (sc : List (Nat × Nat) × Nat) =>
      if n * C.P.tau + sc.2 < J then unifSet sc.1
      else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then
        mapList (fun tj => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2))) sc.1
      else C.encSet iv sc.1) sets.zipIdx
    pure ((ivpre, blocks), n + 1)

def qPrpAdv (B : QProg C.MuSig C.P.M d Bool) (J : Nat) : QProg C.QPrpSig C.P.M d Bool :=
  (B.simulate (C.qPrpHandler J) (fun _ _ => none) 0).bind fun r => .pure r.1

end Ctx

/-- On classical programs that do not call the oracle, the quantum PRP game is the classical one. -/
def QPrpExtends : Prop := ∀ (C : Ctx) (η : Rat) (B : Prog PrpSig Bool),
  C.advQPRP (d := 1) η (.ofProg (B.lift (S := PrpSig) fun x => ask (S := C.QPrpSig) (.prp x))) = C.advPRP η B

end Faest

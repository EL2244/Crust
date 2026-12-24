import Faest.QProof.IcmMuDefs
/-! The worlds in the proof for A2 against distinct blocks. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx
variable {κ : Nat}

/-- A key, its inputs and its transpositions. -/
abbrev Ch (κ : Nat) := BitVec κ × List Block × List (Triple κ 128)

def drawC (κ : Nat) (xs : List Block) : Prog Sig.empty (Ch κ) :=
  (bits κ).bind fun k => (drawT [] (xs.map fun x => (k, x))).bind fun t => .pure (k, xs, t)

def trs (cs : List (Ch κ)) : List (Triple κ 128) := cs.flatMap (·.2.2)
def outs (cs : List (Ch κ)) (E : Cipher κ 128) : List (List Block) := cs.map fun a => a.2.1.map (E.enc a.1)

/-- Distinct uniform values outside `used`. -/
def pairsP : List Block → List Block → Prog Sig.empty (List (Block × Block))
  | _, [] => .pure []
  | used, x :: xs => (permStep 128 used).bind fun y => (pairsP (y :: used) xs).bind fun l => .pure ((x, y) :: l)

variable (C : Ctx) (H : Fn C.P.M) {d : Nat}

def hRes : Handler C.MuSig Sig.empty C.Ciph
  | .ro q, E => .pure (H q, E)
  | .new mu sets, E => (bits 128).bind fun ivpre => (mapList (fun s => drawC C.P.lam (ins (ivOf C H ivpre mu) s)) sets).bind
      fun cs => .pure ((ivpre, outs cs ((trs cs).foldl Cipher.swapIn E)), (trs cs).foldl Cipher.swapIn E)

def hOut : Handler C.MuSig Sig.empty C.Ciph
  | .ro q, E => .pure (H q, E)
  | .new mu sets, E => (bits 128).bind fun ivpre => (mapList (fun s => (bits C.P.lam).bind fun k =>
      (pairsP [] (ins (ivOf C H ivpre mu) s)).bind fun l => .pure (k, l)) sets).bind fun ks =>
      .pure ((ivpre, ks.map fun a => a.2.map (·.2)), ks.foldl (fun E a => program E a.1 a.2) E)

def hHist : Handler C.MuSig Sig.empty Hist
  | .ro q, s => .pure (H q, s)
  | .new mu sets, s => (bits 128).bind fun ivpre => (mapList (fun t => pairsP [] (ins (ivOf C H ivpre mu) t)) sets).bind
      fun ls => .pure ((ivpre, ls.map fun l => l.map (·.2)), s ++ ls)

structure Hyp (B : C.QAdv C.MuSig d Bool) (p c qs n b K : Nat) : Prop where
  calls : B.Calls p c
  new : B.Asks C.isNew qs
  good : B.Asks (C.badNew n) 0
  short : B.Asks (C.longNew b) 0
  b_le : b ≤ 2 ^ 50
  K_pos : 1 ≤ K
  spread : Spread C K H

end Faest.QI.Perm

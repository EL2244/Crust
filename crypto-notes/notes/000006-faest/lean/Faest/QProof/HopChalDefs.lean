import Faest.QProof.RunA
import Faest.QProof.Games
import Faest.Proof.RealG1Tail
import Faest.Proof.RealG1BodyA
/-! The family of signers between G1 and G2. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- Read a point, or sample a fresh value and record it. -/
def rd (b : Bool) (q : Query) : Prog C.O (C.Ans × Cache C.P.M) :=
  if b then (bits C.P.M).bind fun a => .pure (a, [(q, a)]) else (ask (S := C.O) q).bind fun a => .pure (a, [])

def readUntil (pt : Nat → Query) : (fuel ctr : Nat) → Prog C.O (List C.Ans)
  | 0, _ => .pure []
  | fuel + 1, ctr => (ask (S := C.O) (pt ctr)).bind fun a =>
    if C.admissible (a.setWidth _) then .pure [a]
    else (readUntil pt fuel (ctr + 1)).bind fun l => .pure (a :: l)

def wl (pt : Nat → Query) (ctr : Nat) (l : List C.Ans) : Cache C.P.M := (l.zipIdx ctr).map fun p => (pt p.2, p.1)

def gr (b : Bool) (pt : Nat → Query) (fuel ctr : Nat) : Prog C.O (List C.Ans × Cache C.P.M) :=
  if b then (C.sampleUntil fuel).bind fun l => .pure (l, C.wl pt ctr l)
  else (C.readUntil pt fuel ctr).bind fun l => .pure (l, [])

def aOf (k : C.Key) (pk : PK C.P) (D : PhA C) (ch2 : C.Ch2) : List C.K :=
  (C.owfProve pk (C.ext pk.x k) (C.liftRows D.pre.Y) D.pre.ubar
    (C.maskShares D.pre.Y (C.gateRow (D.hs.map (·.1)))) ch2).toList

def phD (mu : C.Mu) (ivpre : BitVec 128) (r : C.Key) : Prog C.O (PhA C) :=
  (C.ivUh ivpre mu).bind fun p => C.restR ivpre r p.1 p.2

def pA (pk : PK C.P) (msg : Bits) : Prog C.O (C.Mu × PhA C) :=
  (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (bits 128).bind fun ivpre =>
    (bits C.P.lam).bind fun r => (C.phD mu ivpre r).bind fun D => .pure (mu, D)

def pt1 (k : C.Key) (pk : PK C.P) (x : C.Mu × PhA C) : Query := C.q1Of x.1 (C.trOf k pk x.2 0 0 0)
def pt2 (k : C.Key) (pk : PK C.P) (x : C.Mu × PhA C) (a1 : C.Ans) : Query :=
  C.q2Of (a1.setWidth _) (C.trOf k pk x.2 0 (a1.setWidth _) 0)
def pt3 (k : C.Key) (pk : PK C.P) (x : C.Mu × PhA C) (a2 : C.Ans) : Nat → Query :=
  C.gq (a2.setWidth _) (C.aOf k pk x.2 (a2.setWidth _))

def outP (k : C.Key) (pk : PK C.P) (msg : Bits) (s : C.Log) (x : C.Mu × PhA C) (a1 a2 : C.Ans)
    (l : List C.Ans) : Option Bits × C.Log :=
  ((C.outOf (C.trOf k pk x.2 (C.chalOf l) (a1.setWidth _) (a2.setWidth _)) l).map Signature.toBits,
    (msg, x.1, a1.setWidth _, a2.setWidth _,
      (C.outOf (C.trOf k pk x.2 (C.chalOf l) (a1.setWidth _) (a2.setWidth _)) l).map Signature.toBits) :: s)

def sgn (b1 b2 b3 : Bool) (k : C.Key) (pk : PK C.P) (msg : Bits) (s : C.Log) :
    Prog C.O (Option Bits × C.Log × Cache C.P.M) :=
  (C.pA pk msg).bind fun x => (C.rd b1 (C.pt1 k pk x)).bind fun y1 =>
    (C.rd b2 (C.pt2 k pk x y1.1)).bind fun y2 => (C.gr b3 (C.pt3 k pk x y2.1) (2 ^ 32) 0).bind fun y3 =>
      .pure ((C.outP k pk msg s x y1.1 y2.1 y3.1).1, (C.outP k pk msg s x y1.1 y2.1 y3.1).2,
        y1.2 ++ (y2.2 ++ y3.2))

def hW (b1 b2 b3 : Bool) (k : C.Key) (pk : PK C.P) : WH C.WSig C.P.M C.Log
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s, [])
  | .sign msg, s => C.sgn b1 b2 b3 k pk msg s

noncomputable def finK {d : Nat} {α : Type} (fin : α → C.View → Prog C.O Bool) (r : α) (s : C.Log)
    (H : Fn C.P.M) (ψ : QState d) : Rat :=
  (fin r (s.map (·.2))).ev H fun b => b2r b * qnorm ψ

/-- The value of the hybrid game for a fixed oracle. -/
noncomputable def valW {d : Nat} {α : Type} (b1 b2 b3 : Bool) (A : QProg C.WSig C.P.M d α)
    (fin : α → C.View → Prog C.O Bool) (k : C.Key) (pk : PK C.P) (H : Fn C.P.M) : Rat :=
  runA (C.hW b1 b2 b3 k pk) A [] H (qinit d) (C.finK fin)

end Ctx
end Faest

import Faest.QProof.Games
import Faest.QProof.RunA
import Faest.Proof.RealG1Defs
import Faest.Proof.G2SimCore
/-! Handlers with the oracle as state, for the gate hop. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)
namespace HG

abbrev V := C.View × Bool

/-- Coins of the ideal tree. -/
abbrev Om (n : Nat) := BitVec 128 × Vector C.Key n × Vector C.Com C.P.tau ×
  (Vector C.Stream C.P.tau × BitVec (10 * C.P.w))

structure Mid where
  iv : BitVec 128
  com : C.Mu
  R : List (List C.Stream)

def stageA (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key) (coms : Vector C.Com C.P.tau) :
    Prog C.O (Mid C) :=
  (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
    (C.hashComs (C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ nodes)))).bind fun com =>
      .pure ⟨iv, com, C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes))⟩

def known (δ : C.Chal) (pre : Pre C) : List C.Key :=
  (C.labels pre.Y).zipIdx.map fun (l, e) => if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l

def gates4 (iv : BitVec 128) (δ : C.Chal) (tail : Vector C.Ans C.P.nmult) (kn : List C.Key) :
    Prog C.O (List (BitVec 10 × BitVec 10)) :=
  mapList (fun (le : C.Key × Nat) => (C.h5 iv le.2 le.1).bind fun h =>
    .pure (if (C.gamma δ).getLsbD le.2 then ((tail.getD le.2 0).setWidth 10, h)
      else (h, (tail.getD le.2 0).setWidth 10))) kn.zipIdx

def hidPt (iv : BitVec 128) (kn : List C.Key) (off : C.Key) (e : Nat) : Query :=
  ⟨.H5, C.h5Input iv e (kn.getD e 0 ^^^ off)⟩

def hidW (iv : BitVec 128) (kn : List C.Key) (off : C.Key) (tail : Vector C.Ans C.P.nmult) : Cache C.P.M :=
  (List.range C.P.nmult).map fun e => (hidPt C iv kn off e, tail.getD e 0)

/-- Everything fixed before the tree. -/
structure Hd where
  mu : C.Mu
  a1 : C.Ans
  a2 : C.Ans
  a3 : List C.Ans

def head (pk : PK C.P) (msg : Bits) : Prog C.O (Hd C) :=
  (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (bits C.P.M).bind fun a1 =>
    (bits C.P.M).bind fun a2 => (C.sampleUntil (2 ^ 32)).bind fun a3 => .pure ⟨mu, a1, a2, a3⟩

def progW (h : Hd C) (t : Transcript C) : Cache C.P.M :=
  (C.q1Of h.mu t, h.a1) :: (C.q2Of (h.a1.setWidth _) t, h.a2) :: C.q3Of (h.a2.setWidth _) t h.a3

def out (h : Hd C) (t : Transcript C) (s : V C) (ws : Cache C.P.M) : Option Bits × V C × Cache C.P.M :=
  ((C.outOf t h.a3).map Signature.toBits, ((h.mu, h.a1.setWidth _, h.a2.setWidth _,
    (C.outOf t h.a3).map Signature.toBits) :: s.1, s.2),
    progW C h t ++ ws)

variable (k : C.Key) (pk : PK C.P)

def preO {n : Nat} (δ : C.Chal) (x : Mid C) (ω : Om C n) : Pre C :=
  C.signerPre (C.setHid x.R δ ω.2.2.2.1) ω.2.2.2.2

def trO {n : Nat} (h : Hd C) (x : Mid C) (ω : Om C n) (hs : List (BitVec 10 × BitVec 10)) : Transcript C :=
  C.treeT k pk (h.a1.setWidth _) (h.a2.setWidth _) ω.1 x.iv x.com ω.2.2.1 ω.2.1.toList
    (preO C (C.chalOf h.a3) x ω) (known C (C.chalOf h.a3) (preO C (C.chalOf h.a3) x ω)) hs

def offO {n : Nat} (h : Hd C) (x : Mid C) (ω : Om C n) : C.Key := (preO C (C.chalOf h.a3) x ω).u.setWidth _

/-- The gate stage; `prog` programs the hidden labels, `ab` aborts when the offset is zero. -/
def back (prog ab : Bool) {n : Nat} (h : Hd C) (x : Mid C) (ω : Om C n) (s : V C) :
    Prog C.O (Option Bits × V C × Cache C.P.M) :=
  let pre := preO C (C.chalOf h.a3) x ω
  if ab && offO C h x ω == 0 then .pure (none, (s.1, true), []) else
  if prog then
    (vec (bits C.P.M) C.P.nmult).bind fun tail =>
      (gates4 C x.iv (C.chalOf h.a3) tail (known C (C.chalOf h.a3) pre)).bind fun hs =>
        .pure (out C h (trO C k pk h x ω hs) s (hidW C x.iv (known C (C.chalOf h.a3) pre) (offO C h x ω) tail))
  else (C.gatesReal x.iv (offO C h x ω) (C.labels pre.Y).zipIdx).bind fun hs =>
    .pure (out C h (trO C k pk h x ω hs) s [])

def coins (n : Nat) : Prog C.O (Om C n) :=
  (bits 128).bind fun ivpre => (vec (bits C.P.lam) n).bind fun nodes => (bits (10 * C.P.w)).bind fun uhi =>
    (vec (bits C.P.ncom) C.P.tau).bind fun coms => (vec (bits C.P.lhat) C.P.tau).bind fun hid =>
      .pure (ivpre, nodes, coms, hid, uhi)

def mid (prog ab : Bool) {n : Nat} (h : Hd C) (ω : Om C n) (s : V C) :
    Prog C.O (Option Bits × V C × Cache C.P.M) :=
  (stageA C h.mu (C.chalOf h.a3) ω.1 ω.2.1.toList ω.2.2.1).bind fun x => back C k pk prog ab h x ω s

def sgn (prog ab : Bool) (msg : Bits) (s : V C) : Prog C.O (Option Bits × V C × Cache C.P.M) :=
  (head C pk msg).bind fun h => (coins C (C.revealed (C.chalOf h.a3)).length).bind fun ω =>
    mid C k pk prog ab h ω s

def hW (prog ab : Bool) : WH C.WSig C.P.M (V C)
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s, [])
  | .sign msg, s => sgn C k pk prog ab msg s

omit k pk in
def finP {α : Type} (fin : α → C.View → Prog C.O Bool) (r : α) (s : V C) : Prog C.O Bool :=
  (fin r s.1).bind fun ok => .pure (!s.2 && ok)

omit k pk in
noncomputable def finK {d : Nat} {α : Type} (fin : α → C.View → Prog C.O Bool) (r : α) (s : V C)
    (H : Fn C.P.M) (ψ : QState d) : Rat :=
  (finP C fin r s).ev H fun b => b2r b * qnorm ψ

noncomputable def val {d : Nat} {α : Type} (prog ab : Bool) (B : QProg C.WSig C.P.M d α)
    (fin : α → C.View → Prog C.O Bool) (H : Fn C.P.M) : Rat :=
  runA (hW C k pk prog ab) B ([], false) H (qinit d) (finK C fin)

end HG
end Ctx
end Faest

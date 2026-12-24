import Aggregate.Circuit.Proof.Slot.DecodeList

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ

structure Piece where
  j : ℕ
  n : ℕ
  rot : ℕ
  a : WordExpr
  b : WordExpr
  r : WordExpr

def Piece.field (p : Piece) : W := low p.n <<< p.rot
def Piece.view (p : Piece) : WordExpr := Slot.view p.j p.field p.rot

def mkP (c : Cx) (n : ℕ) (a b r : WordExpr) : Piece × Cx := (⟨(c.bits n).1.1, n, (c.bits n).1.2.2, a, b, r⟩, (c.bits n).2)

def loH (hf : ℕ) (x : WordExpr) : WordExpr := x.mask (low hf)
def hiH (hf : ℕ) (x : WordExpr) : WordExpr := (x.mask (low hf <<< hf)).rot (-(hf : ℤ))

def carryP (hf : ℕ) (c : Cx) (x : WordExpr) : Option WordExpr → Piece × Cx
  | none => mkP c hf (loH hf x) (hiH hf x) (kc 0)
  | some cc => mkP c hf (loH hf x ^^^ cc) (hiH hf x ^^^ cc) cc
def sumE (hf : ℕ) (x : WordExpr) : Option WordExpr → WordExpr
  | none => loH hf x ^^^ hiH hf x
  | some cc => loH hf x ^^^ hiH hf x ^^^ cc

def ripple (hf : ℕ) : Cx → List WordExpr → Option WordExpr → Cx × List Piece × List WordExpr
  | c, [], cy => (c, [], [cy.getD (kc 0)])
  | c, x :: xs, cy =>
    let p1 := carryP hf c x cy
    let p2 := mkP p1.2 hf (kc 0) (kc 0) (sumE hf x cy)
    let rest := ripple hf p2.2 xs (some p1.1.view)
    (rest.1, p1.1 :: p2.1 :: rest.2.1, p2.1.view :: rest.2.2)

def halve : ℕ → Cx → List WordExpr → Cx × List Piece × List WordExpr
  | 0, c, num => (c, [], num)
  | k + 1, c, num =>
    let r := ripple (2 ^ k) c num none
    let s := halve k r.1 r.2.2
    (s.1, r.2.1 ++ s.2.1, s.2.2)

def borrowOne (c : Cx) (x b : WordExpr) (om : ℕ) : Piece × Cx :=
  if om % 2 = 1 then mkP c 1 x b (kc 0) else mkP c 1 (x ^^^ kc 1) (b ^^^ kc 1) (kc 1)

def borrowP : Cx → List WordExpr → ℕ → Option WordExpr → List Piece × Option WordExpr
  | _, [], _, b => ([], b)
  | c, x :: xs, om, none => borrowP c xs (om / 2) (if om % 2 = 1 then none else some x)
  | c, x :: xs, om, some b =>
    let p := borrowOne c x b om
    let r := borrowP p.2 xs (om / 2) (some p.1.view)
    (p.1 :: r.1, r.2)

abbrev Pend := ℕ × WordExpr × WordExpr × WordExpr × W

def zeroP : Pend := (0, kc 0, kc 0, kc 0, 0)
def addP (q : Pend) (p : Piece) : Pend :=
  (p.j, q.2.1 ^^^ (p.a.mask (low p.n)).rot p.rot, q.2.2.1 ^^^ (p.b.mask (low p.n)).rot p.rot,
    q.2.2.2.1 ^^^ (wd p.j).mask p.field ^^^ (p.r.mask (low p.n)).rot p.rot, q.2.2.2.2 ||| p.field)
def fits (q : Pend) (p : Piece) : Bool :=
  Nat.blt p.rot 64 && Nat.ble (p.rot + p.n) 64 && Nat.beq (q.2.2.2.2 &&& p.field).toNat 0
def badW : AndW := (kc 0, kc 0, kc 1, 1)
def flushP (q : Pend) : AndW := pushW q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

def pack1 : Pend → List Piece → List AndW
  | q, [] => [flushP q]
  | q, p :: ps =>
    if q.1 = p.j then (if fits q p then pack1 (addP q p) ps else [badW])
    else flushP q :: (if fits zeroP p then pack1 (addP zeroP p) ps else [badW])

def pack : List Piece → List AndW
  | [] => []
  | p :: ps => if fits zeroP p then pack1 (addP zeroP p) ps else [badW]

def csaRun : Cx × List (List WordExpr) := csaAll ⟨[], 936, none, none⟩ [hintLanes] 0
def num0 : List WordExpr := csaRun.2.map fun l => l.headD (kc 0)
def halved : Cx × List Piece × List WordExpr := halve 6 csaRun.1 num0
def chain : List Piece × Option WordExpr := borrowP halved.1 halved.2.2 55 none

def countList : List AndW :=
  csaRun.1.ands ++ pack (halved.2.1 ++ chain.1) ++ [pushW (kc 0) (kc 0) (chain.2.getD (kc 0)) 1]

theorem countAnds_eq : countAnds = countList :=
  listEq_eq andEq_eq _ _ (by decide +kernel)

theorem csa_heads : csaRun.2.all (fun l => decide (l.length ≤ 1)) = true := by decide +kernel

theorem halved_len : halved.2.2.length = 11 ∧ num0.length = 5 := by decide +kernel

end Aggregate.Circuit.Rounds.Circ.Slot

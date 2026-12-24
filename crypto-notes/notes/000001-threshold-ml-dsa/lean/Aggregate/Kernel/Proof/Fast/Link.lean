import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Kernel.Proof.Fast.InnerVerifier
import Aggregate.Kernel.Proof.Fast.Trees
open Aggregate.Iop.Fidelity.Fast.Paths Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Tree

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Link

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Tree

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def ladder : Nat → Lc R → M R (List (Lc R))
  | 0, _ => pure []
  | 1, x => pure [x]
  | n + 2, x => do
    let s ← sqrtHint O x
    let l ← ladder (n + 1) s
    pure (x :: l)

def readSlots : T R (List (Lc R)) := do
  let w ← eachT O (List.range 7) fun i => readEs O (min 4 (25 - i * 4))
  pure w.flatten

def slots (v p : List (Lc R)) : M R (Lc R) :=
  foldList O (v ++ List.replicate (32 - v.length) []) p

def sides (side v0 x y v1 want : Lc R) : M R Unit := do
  let b ← prod O [compl O x, compl O y, v1]
  assertMul side (add O v0 b) (add O want v0)

def horner (g h : Lc R) (y : List (Lc R)) : M R (Lc R) := do
  let hh ← turns (fun a _ => sq O a) (List.range 5) h
  let t ← mul O hh (y.getD 24 [])
  let z := Tree.put (ofList y) 5 (add O (y.getD 5 []) t)
  eachFold O (List.range 23) (z 23) fun claim i => do
    let s ← sqrtHint O claim
    mulAdd O g s (z (22 - i))

def running : List (Lc R) → Lc R → M R (List (Lc R))
  | [], w => pure [w]
  | x :: l, w => do
    let t ← mul O w x
    let r ← running l t
    pure (w :: r)

def rung (g : Lc R) (r pt : Pt R) (w : List (Lc R)) : Option Nat → M R (List (Lc R))
  | none => do
    let l ← ladder O 24 g
    let w0 ← mul O (one O) (one O)
    running O (l.take 23) w0
  | some k => do
    let l ← ladder O 24 (compl O (r k))
    seq (fun e => mul O (w.getD e []) (add O (l.getD e []) (pt k))) (List.range 24)

def twist (g h : Lc R) (y0 : List (Lc R)) (fs r pt sp : Pt R) (value claim pv av : Lc R) : M R Unit := do
  let w ← eachFold O (none :: [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12].map some) [] (rung O g r pt)
  let t ← mul O h (w.getD 5 [])
  let two ← each O [(y0, fs), (w ++ [t], sp)] fun x => slots O x.1 (toList 5 x.2)
  assertEq O (two.getD 0 []) (compl O value)
  let u ← mul O (two.getD 1 []) av
  assertMul u (compl O pv) claim

export Aggregate.Iop.Fidelity.Link (botOrder)

export Aggregate.Iop.Fidelity.Link (botBack)

def mergeAt (tp rt : Pt R) (s : Lc R × Pt R) (i : Nat) : M R (Lc R × Pt R) := do
  let m ← mul O (tp i) (rt i)
  let e := eq1 O (tp i) (rt i)
  let o ← hintE O
  assertMul o e m
  let k ← mul O s.1 e
  pure (k, Tree.put s.2 i o)

def merged (n : Nat) (tp rt : Pt R) (dv : Lc R) : M R (Lc R × Pt R) := do
  let s ← eachFold O (List.range (n + 6)) (one O, fun _ => []) (mergeAt O tp rt)
  let _ ← inv O s.1
  let claim ← hintE O
  assertMul claim s.1 dv
  pure (claim, cat n s.2 (frm (n + 4) s.2))

def tableRows (rb : Pt R) (x : List (Lc R)) (claim : Lc R) : M R Unit := do
  let f ← seq (fun b => mulAdd O (rb b) (x.getD b []) (one O)) (List.range 4)
  let a ← mul O (f.getD 0 []) (f.getD 1 [])
  let b ← mul O (f.getD 2 []) (f.getD 3 [])
  assertMul a b claim

def bases (n : Nat) (rb tp rt : Pt R) (dv : Lc R) : T R (Pt R × Lc R × Lc R × Lc R) := do
  let st ← lift (merged O n tp rt dv)
  let s ← Tree.eqRoundsD O 4 (n + 2) st
  let x ← readEs O 4
  lift (tableRows O rb x s.1)
  let nu ← chals O 2
  let gk ← readEs O 2
  let xv ← lift (Tree.mle O x nu)
  lift (sides O (s.2 n) (gk.getD 0 []) (s.2 (4 + (n - 6))) (s.2 (4 + (n - 5))) (gk.getD 1 []) xv)
  pure (cat 2 (ofList nu) s.2, s.2 (n + 1), gk.getD 0 [], gk.getD 1 [])

export Aggregate.Iop.Fidelity.Link (Tail)

def roots (n : Nat) (u pp : Pt R) (y pv : Lc R) : T R (Tail R) := do
  let l ← Tree.dense O 10 6 n (pv, cat 6 u (cat 9 pp fun _ => y))
  let o ← Tree.bot O 10 (n + 2) (l.1, cat 14 l.2 fun i => l.2 (14 + botOrder n i))
  let word : Pt R := fun k => o.word (botBack n k)
  let v ← readEs O 2
  boundary O
  lift (sides O (word n) (v.getD 0 []) (word (n - 6)) (word (n - 5)) (v.getD 1 []) o.value)
  let t ← bases O n o.rb (cat 4 o.tp fun k => o.tp (4 + botBack n k))
    (cat 4 o.rt fun k => o.rt (4 + botBack n k)) o.dv
  pure ⟨cat 10 o.row (frm (n - 4) word), o.bit, word, v.getD 0 [], v.getD 1 [], t.1, t.2.1,
    t.2.2.1, t.2.2.2⟩

def verify (n : Nat) (xi : List (Lc R)) (ll nl : Lc R) : T R (Top.LinkOut R) := do
  lift (need (xi.length == 12 && decide (6 ≤ n)))
  let om ← chal O
  let v ← lift (mulAdd O om (add O ll nl) ll)
  let l ← Tree.dense O 6 7 5 (v, cat 10 (ofList xi) (cat 1 (fun _ => om) (frm 10 (ofList xi))))
  let y0 ← readSlots O
  let g ← chal O
  let h ← chal O
  let claim ← lift (horner O g h y0)
  let s ← Tree.plainRounds O 27 claim
  let d := s.2
  let pt : Pt R := fun k => if k < 6 then d (5 - k) else d k
  let sp : Pt R := fun k => d (17 - k)
  let pp : Pt R := fun k => if k < 4 then d (21 - k) else d (18 + k)
  let pv ← readE O
  let av ← readE O
  boundary O
  lift (twist O g h y0 (frm 6 l.2) (cat 6 l.2 (frm 11 l.2)) pt sp l.1 s.1 pv av)
  let t ← roots O n pt pp (pt 12) pv
  pure {
    l := {
      row := toList n (cat 4 (frm 2 t.bit) t.word)
      word := toList 10 (cat 2 (frm 4 t.row) (cat 2 t.bit (frm 8 t.row)))
      bit := toList 6 (cat 2 (frm 6 t.row) t.row)
      value := t.vL }
    kKey := toList n (cat 6 t.bit t.word), kU := toList 6 t.row, kPi := toList 8 (frm 6 t.row)
    kValue := t.vK
    gPt := toList (n + 2) t.gPt ++ [t.half], gValue := t.gVal
    gkPt := toList n t.gPt ++ [t.half], gkValue := t.gkVal
    kHalf := t.word (n + 1)
    omega := ⟨toList 11 (cat 5 sp (frm 6 pt)), toList 9 pp, av⟩ }

export Aggregate.Iop.Fidelity.Link (Point)

def squares : Nat → Lc R → M R (List (Lc R))
  | 0, u => pure [u]
  | n + 1, u => do
    let x ← sq O u
    let l ← squares n x
    pure (u :: l)

def point (u : Lc R) (n : Nat) : M R (Point R) := do
  let c ← squares O 12 u
  let lo ← eqFirst O (c.take 4) 16
  let blk ← eqFirst O ((c.take 9).drop 4) 25
  pure ⟨toList n (ofList (c.drop 9)), c.take 9, lo, blk⟩

export Aggregate.Iop.Fidelity.Link (cut)

export Aggregate.Iop.Fidelity.Link (pick)

def value (g : List (Lc R)) (p : Point R) : M R (Lc R) := do
  need (len g == 2928)
  let d ← each O (blocks 16 183 g) fun x => dot O x p.lo
  let s ← each O (List.range 11) fun k => dot O (cut d (8 * k) 8 ++ cut d (128 + 5 * k) 5) (pick p.blk)
  let t ← each O (List.range 5) fun k => dot O (cut d (8 * (11 + k)) 8) (cut p.blk 7 8)
  foldList O (s ++ t) (p.pl.take 4)

def pushLinks (n : Nat) (l : Top.BitClaim R) (words : List (Lc R)) :
    T R (Point R × List (Top.Link R)) := do
  let u ← chal O
  let p ← lift (point O u n)
  let v ← lift (value O words p)
  pure (p, [⟨l.row, 7168, 10, l.value⟩, ⟨p.pl, 7168, 9, v⟩])

def weight (p : Point R) (ps pj : List (Lc R)) : M R (Lc R) := do
  need (ps.length == 6 && pj.length == 9)
  let f := (List.range 6).map fun k => add O (one O) (scale O (ps.getD k []) (O.ck (1 ^^^ 2 ^ 2 ^ k)))
  let here ← eqFirst O (pj.drop 4) 25
  let a ← eqEval O (p.cw.take 4) (pj.take 4)
  let b ← dot O (pick p.blk) (pick here)
  prod O (f ++ [a, b])

def linkEval (p : Point R) (here ps pj : List (Lc R)) : M R (Lc R) :=
  if pj.length = 10 then eqEval O here (ps ++ pj) else weight O p ps pj

end Aggregate.Iop.Fidelity.Fast.Link

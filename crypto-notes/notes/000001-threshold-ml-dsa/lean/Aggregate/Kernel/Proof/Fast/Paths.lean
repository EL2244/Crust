import Aggregate.Circuit.Statement.Fidelity.Paths
import Aggregate.Kernel.Proof.Fast.Gadgets
import Aggregate.Kernel.Proof.Fast.Transcript
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Paths

open Aggregate.Iop.Fidelity.Fast.Transcript

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

export Aggregate.Iop.Fidelity.Paths (turnsT)

def eachFoldT {ι α : Type} (l : List ι) (a : α) (f : α → ι → T R α) : T R α := do
  let r ← turnsT (fun a i => do lift (flush O); f a i) l a
  lift (flush O)
  pure r

def readRound : T R (Lc R × Lc R × Lc R) := do
  let c0 ← readE O
  let c2 ← readE O
  let r ← chal O
  pure (c0, c2, r)

def round (t : Lc R) : T R (Lc R × Lc R) := do
  let m ← readRound O
  let c ← lift (nextClaim O t m.1 m.2.1 m.2.2)
  pure (c, m.2.2)

def plainStep (x : Lc R × List (Lc R)) : T R (Lc R × List (Lc R)) := do
  let m ← readRound O
  let a ← lift (mul O m.2.2 m.2.1)
  let b ← lift (mul O m.2.2 (add O (add O a m.2.1) x.1))
  pure (add O b m.1, m.2.2 :: x.2)

def plain (claim : Lc R) (n : Nat) : T R (Lc R × List (Lc R)) :=
  eachFoldT O (List.range n) (claim, []) fun x _ => plainStep O x

def foldFour (a b p : Lc R) (x : Nat → Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [a, b, p]
    [add O (x 0) (x 1), add O (x 0) (x 2), add O (add O (x 0) (x 1)) (add O (x 2) (x 3))]
    (add O o (x 0))
  pure o

def foldQuad (a b p : Lc R) : Lc R × Lc R × Lc R × Lc R → M R (Lc R)
  | (x0, x1, x2, x3) => do
    let o ← hintE O
    group [(a, add O x0 x1), (b, add O x0 x2), (p, add O (add O x0 x1) (add O x2 x3))] (add O (add O o x0) [])
    pure o

def foldDown (r : Nat → Lc R) : Nat → List (Lc R) → M R (Lc R)
  | 0, v => pure (v.getD 0 [])
  | 1, v => mulAdd O (r 0) (add O (v.getD 0 []) (v.getD 1 [])) (v.getD 0 [])
  | k + 2, v => do
    let p ← mul O (r k) (r (k + 1))
    let w ← each O (quads [] (2 ^ k) v (v.drop (2 ^ k)) (v.drop (2 * 2 ^ k)) (v.drop (3 * 2 ^ k)))
      (foldQuad O (r k) (r (k + 1)) p)
    foldDown r k w

def foldListWith (g r lo : List (Lc R)) : M R (Lc R) := do
  let b := min r.length 4
  need (len g == 2 ^ r.length && lo.length == 2 ^ b)
  let v ← each O (blocks (2 ^ b) (2 ^ (r.length - b)) g) fun x => dot O x lo
  foldDown O (fun j => r.getD (b + j) []) (r.length - b) v

def foldList (g r : List (Lc R)) : M R (Lc R) := do
  let lo ← eqFirst O (r.take 4) (min (len g) 16)
  foldListWith O g r lo

variable (salt : Nat → Lc R) (tag : Lc R)

def hashRow (dom n : Nat) : M R (List (Lc R) × List (Lc R)) := do
  let h ← hashWith O salt dom tag (List.replicate n none) (fun _ _ b => pure b) ()
  pure (h.1, h.2.1)

def digestsOf {α : Type} (n : Nat) (w : List α) : List (List α) := blocks 7 n w

def climbSel (dom : Nat) (cur : List (Lc R)) (e : Nat) (given : Option (List (Lc R))) :
    M R (List (Lc R) × List (Lc R) × List (Lc R) × List (Lc R)) := do
  let h ← hashRow O salt tag dom (7 * 2 ^ e)
  match given with
  | some sel => do
    selected O e sel (digestsOf (2 ^ e) h.1) cur
    pure (h.2, [], sel, h.1)
  | none => do
    let s ← selectNew O e (digestsOf (2 ^ e) h.1) cur
    pure (h.2, s.1, s.2, h.1)

export Aggregate.Iop.Fidelity.Paths (Path)

def climbPathSel {β : Type} (dl dn wd : Nat) (steps : List Nat) (given : Option (List (List (Lc R))))
    (f : Nat → List (Lc R) → β → M R β) (b : β) : M R (Path R β) := do
  let h ← scope O (hashWith O salt dl tag (List.replicate wd none) f b)
  eachFold O steps.zipIdx ⟨h.1, [], [], h.2.1, h.2.2, []⟩ fun p e => do
    let c ← climbSel O salt tag dn p.cur e.1 (given.map fun g => g.getD e.2 [])
    pure { p with
      bits := p.bits ++ c.2.1, sels := p.sels ++ [c.2.2.1], cur := c.1, kids := p.kids ++ [c.2.2.2] }

def climbPath (dl dn wd : Nat) (steps : List Nat) : M R (Path R Unit) :=
  climbPathSel O salt tag dl dn wd steps none (fun _ _ b => pure b) ()

def selectCap (group : List (List (Lc R))) (cur : List (Lc R)) : M R (List (Lc R)) := do
  let s ← selectNew O group.length.log2 group cur
  pure s.1

def indexField (b : List (Lc R)) : M R (Lc R) := do
  let s ← combK O b ((List.range 21).map (2 ^ ·))
  let f ← hintK O
  eqK O f s
  pure f

def indexFields (bits : List (Lc R)) : M R (List (Lc R)) :=
  seq (indexField O) (chunks 21 bits.length bits)

export Aggregate.Iop.Fidelity.Paths (served)

export Aggregate.Iop.Fidelity.Paths (spread)

def indexRow (w a k : Nat) (fields : List (List (Lc R))) (start : Lc R) : Lc R :=
  ((served w fields.length a).filter fun q => k < (fields.getD q []).length).foldl
    (fun s q => add O s (scale O ((fields.getD q []).getD k []) (O.ck (2 ^ (21 * (q / w)))))) start

def bindIndex (words : List (Lc R)) (fields : List (List (Lc R))) (widths fixed : List Nat) :
    M R Unit := do
  let w := words.length
  let t := fields.length
  need (0 < t && t == widths.length && t == fixed.length && w == (t + 2) / 3)
  need (fields.all fun f => !f.isEmpty)
  need ((List.range t).all fun q => widths.getD q 0 ≤ 21 && fixed.getD q 0 % 2 ^ widths.getD q 0 == 0 &&
    fixed.getD q 0 < 2 ^ (21 * (fields.getD q []).length))
  let most := (fields.map List.length).foldl max 0
  let known := fun a k => const O (spread w t a fun q => fixed.getD q 0 / 2 ^ (21 * k) % 2 ^ 21)
  let cut ← each O (List.range w) fun a =>
    and O (words.getD a []) (const O (spread w t a fun q => 2 ^ widths.getD q 0 - 1))
  let _ ← each O (List.range w) fun a => seq (fun k => zeroK O (indexRow O w a k fields
    (if k = 0 then add O (cut.getD a []) (known a 0) else known a k))) (List.range most)

export Aggregate.Iop.Fidelity.Paths (rev)

export Aggregate.Iop.Fidelity.Paths (capOrder)

export Aggregate.Iop.Fidelity.Paths (Opened)

export Aggregate.Iop.Fidelity.Paths (QuerySet)

export Aggregate.Iop.Fidelity.Paths (strata)

export Aggregate.Iop.Fidelity.Paths (freeBits)

export Aggregate.Iop.Fidelity.Paths (fixedBits)

export Aggregate.Iop.Fidelity.Paths (pow2)

export Aggregate.Iop.Fidelity.Paths (Qv)

export Aggregate.Iop.Fidelity.Paths (Opn)

def part (lo : List (Lc R)) (p i : Nat) (w : List (Lc R)) : M R (Nat × Lc R) := do
  let d ← dot O w ((lo.drop (p % pow2 lo.length)).take w.length)
  pure (p / pow2 lo.length + i, d)

def atCall (words : Bool) (t : Opened R) (lo : List (Lc R)) (k : Nat) (w : List (Lc R))
    (parts : List (Nat × Lc R)) : M R (List (Nat × Lc R)) :=
  if words then
    match t.weights with
    | some v => do
      let d ← dot O w ((v.drop (16 * k)).take w.length)
      pure (parts ++ [(0, d)])
    | none => do
      let x ← part O lo (t.col0 + 16 * k) 0 w
      pure (parts ++ [x])
  else pure parts

def topBits (depth : Nat) (v : Qv R) (p : Path R (List (Nat × Lc R))) : M R (Qv R) :=
  if v.sels.isSome then pure v else do
    let top ← seq (fun _ => hintK O) (List.range (depth - p.bits.length))
    allBits O top
    pure { v with bits := p.bits ++ top, sels := some p.sels }

def elemParts (t : Opened R) (lo row : List (Lc R)) : M R (List (Nat × Lc R)) := do
  let e ← seq (join O) (chunks 4 row.length row)
  let l := pow2 lo.length
  each O (List.range ((e.length + l - 1) / l)) fun a => part O lo t.col0 a ((e.drop (a * l)).take l)

def moreParts (words : Bool) (t : Opened R) (lo row : List (Lc R)) : M R (List (Nat × Lc R)) :=
  if words then pure [] else elemParts O t lo row

def openTree (s : QuerySet R) (lo : List (Lc R)) (v : Qv R) (t : Opened R) : M R (Qv R) := do
  let p ← climbPathSel O salt s.tag s.dl s.dn t.wd s.steps v.sels (atCall O s.words t lo) v.parts
  let v ← topBits O s.depth v p
  let more ← moreParts O s.words t lo p.row
  pure { v with
    cur := v.cur ++ [p.cur], parts := p.out ++ more, rows := v.rows ++ [p.row]
    kids := v.kids ++ [p.kids] }

def capEntry (s : QuerySet R) (x : Nat × Nat) (v : Qv R) : M R Unit := do
  let k := s.capb - x.1
  let sel ← selectors O ((v.bits.drop (s.depth - s.capb)).take k)
  let _ ← seq (fun y : Opened R × List (Lc R) =>
    selected O k sel ((y.1.cap.drop (x.2 * 2 ^ k)).take (2 ^ k)) y.2) (s.trees.zip v.cur)

def caps (s : QuerySet R) (qs : List (Qv R)) : M R Nat :=
  eachFold O s.fam 0 fun q0 f => do
    let _ ← each O (List.range (2 ^ f)) fun j => capEntry O s (f, rev j f) (qs.getD (q0 + j) {})
    pure (q0 + 2 ^ f)

def factor (basis : List Nat) (q bits : List (Lc R)) (b : Nat) : M R (Lc R) := do
  let c ← combK O (bits.drop b) basis
  pure (add O (q.getD b []) c)

def batch (basis : List Nat) (n : Nat) (hi q : List (Lc R)) (gamma : Lc R)
    (x : Lc R × List (List (Lc R))) (v : Qv R) : M R (Lc R × List (List (Lc R))) := do
  let field ← indexFields O v.bits
  let y ← seq (factor O basis q v.bits) (List.range (n - 1))
  let pr ← prod O y
  let top ← factor O basis q v.bits (n - 1)
  let u ← dot O (gamma :: pr :: v.parts.map fun p => hi.getD p.1 []) (x.1 :: top :: v.parts.map (·.2))
  pure (u, x.2 ++ [field])

export Aggregate.Iop.Fidelity.Paths (shapeOk)

def checkQueries (basis : List Nat) (s : QuerySet R) (lo hi q : List (Lc R)) (gamma u : Lc R) :
    M R (Lc R × List (List (Lc R)) × List (Qv R)) := do
  need (shapeOk s lo hi q)
  let qs ← each O (strata s.fam) fun _ => turns (openTree O salt s lo) s.trees {}
  let _ ← caps O s qs
  let r ← eachFold O qs (u, []) (batch O basis s.n hi q gamma)
  pure (r.1, r.2, qs)

end Aggregate.Iop.Fidelity.Fast.Paths

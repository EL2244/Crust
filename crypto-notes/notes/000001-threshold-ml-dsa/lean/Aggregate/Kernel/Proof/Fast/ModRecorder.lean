import Aggregate.Circuit.Statement.Fidelity.ModRecorder
import Aggregate.Kernel.Proof.Fast.Whole
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

open Aggregate.Iop.Fidelity.Fast

namespace Aggregate.Iop.Fidelity.Fast.Mod

namespace Link

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Tree

open Aggregate.Iop.Fidelity.Link (Point cut)
open Aggregate.Iop.Fidelity.Fast.Link (squares)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def point (u : Lc R) (n : Nat) : M R (Point R) := do
  let c ← squares O 14 u
  let lo ← eqFirst O (c.take 4) 16
  let blk ← eqFirst O ((c.take 9).drop 4) 25
  pure ⟨toList n (ofList (c.drop 9)), c.take 9, lo, blk⟩

export Aggregate.Iop.Mod.Fidelity.Link (pick)

def value (g : List (Lc R)) (p : Point R) : M R (Lc R) := do
  need (len g == 10272)
  let d ← each O (blocks 16 642 g) fun x => dot O x p.lo
  let s ← each O (List.range 53) fun k => dot O (cut d (12 * k) 6 ++ cut d (12 * k + 6) 6) (pick p.blk)
  let t ← each O (List.range 1) fun k => dot O (cut d (12 * (53 + k)) 6) (cut p.blk 9 6)
  Paths.foldList O (s ++ t ++ List.replicate 10 []) (p.pl.take 6)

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

end Link

namespace Rows

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Top Aggregate.Iop.Fidelity.Fast.Tree

open Aggregate.Iop.Fidelity.Fast.Rows hiding rankStart prefixSum rankEnd r7 rows

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (S : Rows.Shape)

def rankStart (c : Nat) (chi : Lc R) (bits sb : List (Lc R)) : M R (List (Lc R)) := do
  need (len bits == 2 ^ S.n && sb.length == S.n + 1)
  let _ ← seq (fun x => do
    let z ← mul O (ofList sb S.n) x
    assertZero z) (sb.take S.n)
  let p ← turns (fun x _ => sq O x) (List.range c) chi
  let r ← eachFold O bits (p, []) fun x b => do
    let f ← mulAdd O b (add O chi (one O)) (one O)
    let q ← mul O x.1 f
    pure (q, add O x.1 q :: x.2)
  let c ← eachFold O sb (chi, one O) fun x s => do
    let f ← mulAdd O s (add O x.1 (one O)) (one O)
    let chs ← mul O x.2 f
    let pw ← sq O x.1
    pure (pw, chs)
  assertEq O r.1 c.2
  pure r.2.reverse

def prefixSum (c : Nat) (p : List (Lc R)) (chi : Lc R) (sb : List (Lc R)) : M R (Lc R) := do
  let f ← eachFold O p (chi, []) (powerPair O)
  let pre ← eachFold O f.2 [one O] fun pre x => do
    let t ← mul O (pre.getLastD []) (add O x.1 x.2)
    pure (pre ++ [t])
  let s ← eachFold O (List.range p.length).reverse ([], one O) fun a j => do
    let x := f.2.getD j ([], [])
    let t ← mul O a.2 x.1
    let t ← mul O t (ofList pre j)
    let acc ← mulAdd O (ofList sb j) t a.1
    let fs ← mulAdd O (ofList sb j) (add O x.1 x.2) x.1
    let hi ← mul O a.2 fs
    pure (acc, hi)
  let all ← mulAdd O (ofList sb p.length) (ofList pre p.length) s.1
  let above ← prod O ((f.2.map Prod.fst).drop c)
  mulAdd O (ofList pre c) above all

def rankEnd (c : Nat) (chi chip : Lc R) (step bits sb : List (Lc R)) (claim : Lc R) (pt : List (Lc R))
    (v : Pt R) : M R Unit := do
  let a ← rankLeft O chi chip step bits pt
  let b ← scope O (prefixSum O c pt chi sb)
  let d ← mul O (one O) (v 1)
  let x ← mul O a (v 0)
  let y ← mulAdd O b d x
  assertEq O y claim

def r7 (c : Nat) (chi chip : Lc R) (bits sb : List (Lc R)) : T R (Pt R × Pt R) := do
  let step ← lift (rankStart O S c chi bits sb)
  let o ← rounds O (polyRound O 2) (List.range S.n) []
  let v ← readEs O 2
  lift (rankEnd O c chi chip step bits sb o.1 (toList S.n o.2) (ofList v))
  pure (o.2, ofList v)

def rows (sp : Nat) (ch : Chal R) (b : B2 R) (g : GClaims R) (clear0 clear1 bits sb : List (Lc R)) :
    T R (RowsOut R) := do
  let x ← r2 O S (ofList b.pt) b.lt
  let c ← r3 O S x.1 x.2.1
  let f ← r45 O S b g c
  let t ← r6 O S ch.eta f.2.1 f.2.2.1
  let r ← r7 O S sp ch.chi ch.chip bits sb
  let l ← lift (lastClaims O S ch clear0 clear1 r.1 r.2)
  pure ⟨[t.1, t.2, f.1, l.2, l.1.1, l.1.2],
    [⟨toList (S.lmc + 5) x.2.2.1, toList S.lc x.1, x.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.xp), toList S.lv1 f.2.1, f.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.pa), toList (S.l3 + 1) c.lp, c.va⟩]⟩

end Rows

namespace All

open Aggregate.Iop.Fidelity.Pins

open Aggregate.Iop.Fidelity.All (Circuit)

export Aggregate.Iop.Mod.Fidelity.All (moved)

export Aggregate.Iop.Mod.Fidelity.All (top)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R)

def parts (c : Cls) : Top.Parts R (Link.Point R) (Opening.Out R) :=
  { Fast.All.parts O lb c true with
    rows := Rows.rows O c.rows 6, pushLinks := Link.pushLinks O c.n, linkEval := Link.linkEval O }

export Aggregate.Iop.Mod.Fidelity.All (circuits)

export Aggregate.Iop.Mod.Fidelity.All (pairs)

def verify (x : Circuit) (_ : Nat) (digest com bits : List (Lc R)) :=
  Top.verify O (salt O) (top x.c x.S) (parts O lb x.c) [] digest com bits

def whole (x : Circuit) := outerRows O x.dims x.S (verify O lb x) (Fold.fold O x.S x.cz)

export Aggregate.Iop.Mod.Fidelity.All (circuitOf)

def recording (byte : Nat) : Sh R :=
  match circuitOf byte with
  | some x => (whole O lb x {}).2
  | none => { bad := true }

end All

end Aggregate.Iop.Fidelity.Fast.Mod

import Aggregate.Circuit.Statement.Fidelity.Rows
import Aggregate.Kernel.Proof.Fast.InnerVerifier
import Aggregate.Kernel.Proof.Fast.Trees
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Rows

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Top Aggregate.Iop.Fidelity.Fast.Tree

export Aggregate.Iop.Fidelity.Rows (Shape)

export Aggregate.Iop.Fidelity.Rows (Cells)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (S : Shape)

def nots (p : List (Lc R)) : List (Lc R) := p.map (compl O)

def notsOn (p : Pt R) (a b : Nat) : List (Lc R) := (List.range' a (b - a)).map fun k => compl O (p k)

def bitsOf (x : Nat) : Pt R := fun j => if x.testBit j then one O else []

export Aggregate.Iop.Fidelity.Rows (without)

def ladder : Nat → Lc R → M R (List (Lc R))
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← sq O x
    let r ← ladder n y
    pure (x :: r)

def rounds (round : Lc R → T R (Lc R × Lc R)) (ks : List Nat) (claim : Lc R) : T R (Lc R × Pt R) :=
  closed O (along O (fun _ c => round c) ks (claim, fun _ => []))

def sameHalf (x a b : Lc R) : M R (Lc R) := mul O x (eq1 O a b)

def draw : T R (Chal R) := do
  let eta ← chals O 9
  let chi ← chal O
  let chip ← chal O
  let etap ← chal O
  let z ← chal O
  let zeta ← lift (ladder O S.lclear z)
  let x ← chal O
  let xi ← lift (ladder O S.lr x)
  let _ ← lift (each O eta (inv O))
  let _ ← lift (inv O (add O chi (one O)))
  pure ⟨eta, chi, chip, etap, zeta, xi⟩

def r1End (ch : Chal R) (claim : Lc R) (pt v : Pt R) : M R Unit := do
  let el ← prod O (notsOn O pt 11 S.lr)
  let ll ← mulAdd O el (v 1) (add O el (one O))
  let nn ← mulAdd O el (v 2) (add O el (one O))
  let e1 ← eqAt O (toList S.lr pt) S.one
  let onef ← mul O e1 (add O (ofList ch.eta 0) (one O))
  let rr ← mul O (v 3) (v 4)
  let rrn ← mul O rr nn
  let e ← eqEval O ch.xi (toList (S.lr + 1) pt)
  assertMul e (sum O [v 0, ll, one O, onef, rrn]) claim

def r1 (ch : Chal R) : T R (B2 R) := do
  let o ← rounds O (polyRound O 4) (List.range (S.lr + 1)) []
  let v ← readEs O 5
  lift (r1End O S ch o.1 o.2 (ofList v))
  pure ⟨toList (S.lr + 1) o.2, ofList v 0, ofList v 1, ofList v 2, ofList v 3, ofList v 4⟩

def blk (x pc : Pt R) (row l cell : Nat) : M R (Lc R) := do
  let a ← eqAt O (toList (S.lr - l) (frm l x)) (row >>> l)
  let b ← eqAt O (toList (S.lc - l) (frm l pc)) (cell >>> l)
  let c ← eqEval O (toList l x) (toList l pc)
  let ab ← mul O a b
  mul O ab c

def closedPart (x pc : Pt R) : M R (Lc R) := do
  let w ← blk O S x pc S.we (S.n + 2) S.wec
  if S.wkOut then do
    let t ← blk O S x pc S.wk S.n S.wkc
    pure (add O w t)
  else pure w

def r2Start (x : Pt R) (lt lm leaf lam : Lc R) : M R (Lc R) := do
  let e ← eqAt O (toList (S.lr - S.lmc) (frm S.lmc x)) (S.mc >>> S.lmc)
  let a ← mulAdd O e (add O lm (one O)) (add O lt (one O))
  mulAdd O lam (add O leaf (one O)) a

def r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) : M R Unit := do
  let w ← closedPart O S x pc
  let w1 ← sameHalf O w (x S.lr) (pc S.lc)
  let wm ← sameHalf O (v 0) half (pc S.lc)
  let s ← mulAdd O lam wm w1
  assertMul s (v 1) claim

def denseChal (nr np h : Nat) (st : Lc R × Pt R) : T R ((Lc R × Pt R) × Lc R) := do
  let l ← dense O nr np h st
  let lam ← chal O
  pure (l, lam)

def r2 (x : Pt R) (lt : Lc R) : T R (Pt R × Lc R × Pt R × Lc R) := do
  let lm ← readE O
  let l ← denseChal O (S.lmc + 1) 0 5 (lm, fun k => if k < S.lmc then x k else x S.lr)
  let claim ← lift (r2Start O S x lt lm l.1.1 l.2)
  let o ← rounds O (plainRound O) (List.range (S.lc + 1)) claim
  let v ← readEs O 2
  lift (r2End O S x (l.1.2 S.lmc) l.2 o.1 o.2 (ofList v))
  pure (o.2, ofList v 1, without S.lmc l.1.2, ofList v 0)

def eqClaim (claim q r : Lc R) (m : List (Lc R)) : M R (Lc R) := do
  let a ← mul O q (sum O m)
  let t ← turns (fun t x => mul O r (add O t x)) m.reverse []
  pure (add O (add O claim a) t)

def eqTurn (deg : Nat) (q claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O deg
  let r ← chal O
  let c ← lift (eqClaim O claim q r m)
  pure (c, r)

def plainTurn (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let r ← chal O
  let a ← lift (mul O r (ofList m 1))
  let b ← lift (mul O r (add O (add O a (ofList m 1)) claim))
  pure (add O b (ofList m 0), r)

def products (claim : Lc R) (la : Nat) (m : List (Lc R)) : M R Unit := do
  let l ← prod O (m.take (2 ^ la / 2))
  let r ← prod O (m.drop (2 ^ la / 2))
  assertMul l r claim

def lerps (m : List (Lc R)) (s : Lc R) : M R (List (Lc R)) :=
  seq (fun x => lerp O (ofList x 0) (ofList x 1) s) (chunks 2 m.length m)

def cellLayer (nr np la : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) := do
  let o ← closed O (along O (eqTurn O (2 ^ la)) (List.range (nr + np)).reverse st)
  let m ← readEs O (2 ^ la)
  lift (products O o.1 la m)
  let s ← chals O la
  let m ← lift (turns (lerps O) s m)
  pure (ofList m 0, cat (nr + np) o.2 (ofList s))

def horner (frob : Bool) (g : Lc R) (x : List (Lc R)) : M R (Lc R) :=
  eachFold O x.dropLast.reverse (x.getLastD []) fun a y => do
    let s ← if frob then sq O a else pure a
    let m ← mul O g s
    pure (add O m y)

def leaves (claim : Lc R) (p : Pt R) (b u : List (Lc R)) : M R Unit := do
  let ek ← eqWires O (toList 5 p)
  let x ← each O (List.range 23) fun k => mul O (ofList ek k) (ofList b k)
  let s ← dot O x u
  assertEq O s claim

def twist (rho q : List (Lc R)) : M R (Lc R) := prod O (List.zipWith (add O) q rho)

def twistEnd (g v claim : Lc R) (rho pt : List (Lc R)) : M R (List (Lc R)) := do
  let z ← eachFold O (List.range 22) v fun z _ => sq O z
  let t ← twist O rho (nots O pt)
  let w ← eachFold O (List.range 22) (nots O pt, [t]) fun x _ => do
    let q ← each O x.1 (sqrtHint O)
    let t ← twist O rho q
    pure (q, x.2 ++ [t])
  let om ← horner O true g w.2
  assertMul om z claim
  pure (nots O w.1)

def limbsEnd (ml va claim h h' p0 : Lc R) (d : List (Lc R)) : M R Unit := do
  let t ← each O (List.range 23) fun k => lerp O (ofList d k) (ofList d (k + 32)) p0
  let f ← horner O false ml t
  let f ← sameHalf O f h h'
  assertMul va f claim

def cellTree (nr : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) := do
  let s ← cellLayer O nr 0 1 st
  let s ← cellLayer O nr 1 2 s
  let s ← cellLayer O nr 3 2 s
  let s ← cellLayer O nr 5 2 s
  cellLayer O nr 7 2 s

def r3 (pc : Pt R) (u : Lc R) : T R (Cells R) := scopeT O do
  let nr := S.lc + 1
  let s ← cellTree O nr (add O u (one O), pc)
  let o ← closed O (along O (eqTurn O 2) (List.range (nr + 4)).reverse (add O s.1 (one O), s.2))
  let b ← readEs O 23
  let us ← readEs O 23
  lift (leaves O o.1 (frm (nr + 4) o.2) b us)
  let g ← chal O
  let c ← lift (horner O true g us.reverse)
  let r ← rounds O (plainTurn O) (List.range (nr + 4)).reverse c
  let v ← readE O
  let xp ← lift (twistEnd O g v r.1 (toList (nr + 4) o.2) (toList (nr + 4) r.2))
  let ml ← chal O
  let c ← lift (horner O false ml b)
  let l ← rounds O (plainTurn O) (List.range (S.l3 + 2)).reverse c
  let va ← readE O
  let d ← readEs O 64
  lift (limbsEnd O ml va l.1 (o.2 S.lc) (l.2 (S.l3 + 1)) (l.2 0) d)
  pure ⟨v, va, ofList xp, o.2, l.2, d⟩

def high (p : Pt R) : M R (List (Lc R)) :=
  seq (eqAt O (toList (S.le - S.hc) (frm S.hc p))) (List.range (2 ^ (S.le - S.hc)))

def weights (g : Nat) (p ww : Pt R) : M R (List (Lc R)) := do
  let hi ← high O S p
  seq (fun x => if x.1 = g then mul O (ww x.2.1) (ofList hi x.2.2) else pure []) S.cols

def atPoint (pt : Pt R) : M R (List (Lc R)) := do
  let ww ← eqWires O (toList 3 pt)
  let hi ← high O S (frm 3 pt)
  let rg ← seq (eqAt O (toList 2 (frm (3 + S.le) pt))) (List.range 4)
  seq (fun x => do
    let a ← mul O (ofList ww x.2.1) (ofList hi x.2.2)
    mul O a (ofList rg x.1)) S.cols

export Aggregate.Iop.Fidelity.Rows (onC3)

def limbClaim (c : Cells R) (pb : List (Lc R)) : M R (C3Claim R) := do
  let wbit ← eqWires O pb
  let lv ← dot O wbit c.d
  let wcol ← scope O (atPoint O S (frm 1 c.lp))
  pure (onC3 S wcol wbit (c.lp (S.l3 + 1)) (frm 4 c.lp) lv)

def power (lam : Lc R) (x : Lc R × Lc R) (e : Lc R) : M R (Lc R × Lc R) := do
  let s ← mulAdd O x.2 e x.1
  let p ← mul O x.2 lam
  pure (s, p)

def extend (p : Pt R) (first l : Nat) : List (Lc R) :=
  toList (S.lv1 + 1) fun k => if k < l then p k else if k < S.lv1 then bitsOf O first k else p l

def basesEnd (x gp gk xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) : M R Unit := do
  let w ← sameHalf O (v 0) (xp S.lc) (px S.lv1)
  let w ← eachFold O [extend O S x 0 S.lr, extend O S x (2 ^ S.lr) S.lr, extend O S gp S.we (S.n + 2),
      extend O S gk S.wk S.n, extend O S pk S.ck S.lck] (w, lam) fun a p => do
    let e ← eqEval O p (toList (S.lv1 + 1) px)
    power O lam a e
  assertMul w.1 (v 1) claim

def r45 (b : B2 R) (g : GClaims R) (c : Cells R) : T R (C3Claim R × Pt R × Lc R × Lc R) := do
  let pb ← chals O 6
  let limb ← lift (limbClaim O S c pb)
  let pk ← chals O (S.lck + 1)
  let lam ← chal O
  let s ← lift (turns (power O lam) (nots O [b.rt, b.rk, g.g.2, g.gk.2] ++ [[]]) (c.v, lam))
  let o ← rounds O (plainRound O) (List.range (S.lv1 + 1)) s.1
  let v ← readEs O 2
  lift (basesEnd O S (ofList b.pt) (ofList g.g.1) (ofList g.gk.1) c.xp (ofList pk) lam o.1 o.2 (ofList v))
  pure (limb, o.2, ofList v 1, ofList v 0)

def primeLadder (e : List (List (Lc R))) (i : Nat) : M R (List (Lc R)) := do
  let l := ofList (e.getD (i % 9) [])
  let top ← mul O (l 23) (l 0)
  let q ← hintE O
  assertMul q (l (if i < 9 then 13 else 17)) top
  ladder O (S.kb - 1) q

def nibble (rb : Pt R) (e0 : Lc R) (bits : Nat) (l : List (Lc R)) (i : Nat) : M R (Lc R) := do
  let f ← each O (List.range 4) fun b =>
    mulAdd O (rb b) (if 4 * i + b < bits then ofList l (4 * i + b) else one O) (one O)
  let p ← prod O f
  pure (add O p e0)

def nibbles (rb : Pt R) (e0 : Lc R) (lads : List (List (Lc R))) (bits : Nat) : M R (List (List (Lc R))) :=
  each O lads fun l => each O (List.range ((bits + 3) / 4)) (nibble O rb e0 bits l)

def eq2 (tp rt : Pt R) : M R (List (Lc R × Lc R) × List (Lc R)) := do
  let pair ← each O (List.range 7) fun j => do
    let o ← mul O (tp j) (rt j)
    pure (sum O [one O, tp j, rt j, o], o)
  let en ← tensor O (pair.take 4)
  let ew ← tensor O (pair.drop 4)
  let e2 ← each O (List.range 128) fun p => mul O (ofList en (p % 16)) (ofList ew (p / 16))
  pure (pair, e2)

def laneSums (eta : List (Lc R)) (rb tp rt : Pt R) :
    M R (List (Lc R × Lc R) × Lc R × List (Lc R) × List (Lc R)) := do
  let e ← each O eta (ladder O 23)
  let q ← each O (List.range 18) (primeLadder O S e)
  let p ← eq2 O tp rt
  let e0 ← prod O (notsOn O rb 0 4)
  let ns ← nibbles O rb e0 (e ++ (e.take 8).map List.tail) 23
  let nk ← nibbles O rb e0 q S.kb
  let lane ← each O (List.range 81) fun i =>
    dot O (toList 6 (frm (8 * (i % 9)) (ofList p.2))) (ns.getD (i % 9 + i / 9) [])
  let kl ← each O (List.range 18) fun i =>
    dot O (toList ((S.kb + 3) / 4) (frm (10 * (i % 9)) (ofList p.2))) (nk.getD i [])
  pure (p.1, e0, (List.range 9).map fun v => sum O (toList 9 (frm (9 * v) (ofList lane))),
    [sum O (kl.take 9), sum O (kl.drop 9)])

def groupSums (tp rt : Pt R) (pair : List (Lc R × Lc R)) (e0 : Lc R) (sb sk : List (Lc R)) :
    M R (Lc R) := do
  let o ← seq (fun j => mul O (tp j) (rt j)) (List.range S.cut)
  let f : Pt R := fun j => sum O [one O, tp j, rt j]
  let z : Pt R := fun j => add O (f j) (ofList o j)
  let total ← prod O ((pair.map fun x => add O x.1 x.2) ++ toList S.cut f)
  let low ← prod O (toList S.hb f)
  let a ← prod O (low :: toList (S.cut - (S.hb + 1)) (frm (S.hb + 1) z))
  let w1 ← mul O a (z S.hb)
  let w2 ← mul O a (ofList o S.hb)
  let w ← seq (fun v => prod O (toList S.cut fun j =>
    if (2 ^ (S.hb + 1) + v).testBit j then ofList o j else z j)) (List.range 8)
  let first ← dot O (total :: w1 :: w2 :: w) (e0 :: ofList sb 0 :: ofList sk 0 :: sb.tail)
  let second ← mul O (tp S.cut) (rt S.cut)
  let x ← mul O w2 second
  dot O [eq1 O (tp S.cut) (rt S.cut), x] [first, add O (ofList sk 0) (ofList sk 1)]

def tableValue (eta : List (Lc R)) (rb tp rt : Pt R) : M R (Lc R) := do
  let l ← laneSums O S eta rb tp rt
  groupSums O S (frm 7 tp) (frm 7 rt) l.1 l.2.1 l.2.2.1 l.2.2.2

def tableCheck (eta : List (Lc R)) (o : BotOut R) : M R Unit := do
  let tv ← scope O (tableValue O S eta o.rb o.tp o.rt)
  assertEq O tv o.dv

def splitCheck (pg v : Pt R) (value : Lc R) : M R Unit := do
  let rt ← prod O (notsOn O pg S.hb S.cut)
  let t ← prod O (notsOn O pg (S.hb + 1) S.cut)
  let rk ← mul O (pg S.hb) t
  let fb ← seq (fun i => eqAt O (toList S.cut pg) (2 ^ (S.hb + 1) + i)) (List.range 8)
  let a ← mul O rt (v 0)
  let b ← mulAdd O rk (v 1) a
  let s ← mulAdd O (sum O fb) (v 2) b
  assertEq O s value

def fixedClaims (o : BotOut R) (v : Pt R) (mu : Lc R) : M R (C3Claim R × C3Claim R) := do
  let pg := frm 3 o.word
  let e1 : Pt R := fun k => if k < S.lm then o.row k else if k < S.lr then pg (k - S.lm) else []
  let e2 : Pt R := fun k => if k < S.lm then o.row k else
    if k < S.lr then bitsOf O (S.mult >>> S.lm) (k - S.lm) else []
  let bitw ← eqWires O (toList 6 o.bit)
  let ww ← eqWires O (toList 3 o.word)
  let wt ← weights O S 0 e1 (ofList ww)
  let wk ← weights O S 1 e1 (ofList ww)
  let wm ← weights O S 0 e2 (ofList ww)
  let wtk ← seq (fun x => mulAdd O mu x.2 x.1) (wt.zip wk)
  let tkv ← mulAdd O mu (v 1) (v 0)
  pure (onC3 S wtk bitw (pg S.cut) e1 tkv, onC3 S wm bitw (pg S.cut) e2 (v 2))

def r6 (eta : List (Lc R)) (px : Pt R) (uv : Lc R) : T R (C3Claim R × C3Claim R) := do
  let o ← scopeT O (tree4 O S.lm (S.cut + 1) (S.cut + 4) (add O uv (one O), px))
  lift (tableCheck O S eta o)
  let v ← readEs O 3
  let mu ← chal O
  lift (splitCheck O S (frm 3 o.word) (ofList v) o.value)
  lift (scope O (fixedClaims O S o (ofList v) mu))

def rankStart (chi : Lc R) (bits sb : List (Lc R)) : M R (List (Lc R)) := do
  need (len bits == 2 ^ S.n && sb.length == S.n + 1)
  let _ ← seq (fun x => do
    let z ← mul O (ofList sb S.n) x
    assertZero z) (sb.take S.n)
  let p ← turns (fun x _ => sq O x) (List.range 4) chi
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

def powerPair (a : Lc R × List (Lc R × Lc R)) (x : Lc R) : M R (Lc R × List (Lc R × Lc R)) := do
  let y ← mul O x a.1
  let w ← sq O a.1
  pure (w, a.2 ++ [(compl O x, y)])

def rankLeft (chi chip : Lc R) (step bits pt : List (Lc R)) : M R (Lc R) := do
  let t ← eqTabs O pt
  let set ← fold16 O step t
  let q ← hintE O
  assertMul q (add O chi (one O)) set
  let f ← turns (powerPair O) pt (chip, [])
  let t ← seq (tensor O) (chunks 4 f.2.length f.2)
  let unset ← fold16 O (nots O bits) t
  mulAdd O chip unset q

def prefixSum (p : List (Lc R)) (chi : Lc R) (sb : List (Lc R)) : M R (Lc R) := do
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
  let above ← prod O ((f.2.map Prod.fst).drop 4)
  mulAdd O (ofList pre 4) above all

def rankEnd (chi chip : Lc R) (step bits sb : List (Lc R)) (claim : Lc R) (pt : List (Lc R))
    (v : Pt R) : M R Unit := do
  let a ← rankLeft O chi chip step bits pt
  let b ← scope O (prefixSum O pt chi sb)
  let d ← mul O (one O) (v 1)
  let x ← mul O a (v 0)
  let y ← mulAdd O b d x
  assertEq O y claim

def k64 : List (Lc R) := (List.range 64).map fun s => const O (2 ^ s)

def rankClaims (etap : Lc R) (pt v : Pt R) : M R (C3Claim R × C3Claim R) := do
  let e1 : Pt R := fun k => if k < S.n then pt k else []
  let e2 : Pt R := fun k => if k < 2 then [] else if k < S.n + 2 then pt (k - 2)
    else bitsOf O (S.we >>> (S.n + 2)) (k - (S.n + 2))
  let e ← turns (fun x _ => do
    let p ← mul O x.1 etap
    pure (p, x.2 ++ [x.1])) (List.range 5) (one O, [])
  let wc ← weights O S 2 e1 (ofList e.2)
  let wd ← weights O S 0 e2 (ofList e.2)
  pure (onC3 S wc (k64 O) e.1 e1 (v 0), onC3 S wd (k64 O) e.1 e2 (v 1))

def copyHalf (zeta lo hi : List (Lc R)) (x : List (Lc R) × List (Nat × Nat)) : M R (Lc R) := do
  need (x.2.all fun k => decide (16 * ((len x.1 + 15) / 16) ≤ k.1 ∧ k.1 / 16 < hi.length))
  let kv := (List.range 16).map fun i =>
    sum O ((x.2.filter fun k => k.1 % 16 = i).map fun k => scale O (ofList hi (k.1 / 16)) (O.ck k.2))
  let sk ← dot O lo kv
  let y ← Paths.foldList O (x.1.take (2 ^ zeta.length) ++ List.replicate (2 ^ zeta.length - len x.1) []) zeta
  pure (add O y sk)

def copyClaim (zeta : Pt R) (clear0 clear1 : List (Lc R)) : M R (C3Claim R) := do
  let z := toList S.lclear zeta
  let e : Pt R := fun k => if 3 + k < S.lclear then zeta (3 + k) else []
  let ez ← eqTabs O z
  let hi ← eqWires O (z.drop 4)
  let v ← each O [(clear0, S.kw0), (clear1, S.kw1)] (copyHalf O z (ez.getD 0 []) hi)
  let cv ← lerp O (ofList v 0) (ofList v 1) (zeta S.lclear)
  let ww ← eqWires O (toList 3 zeta)
  let wc ← weights O S 3 e (ofList ww)
  pure (onC3 S wc (k64 O) (zeta S.lclear) e cv)

def r7 (chi chip : Lc R) (bits sb : List (Lc R)) : T R (Pt R × Pt R) := do
  let step ← lift (rankStart O S chi bits sb)
  let o ← rounds O (polyRound O 2) (List.range S.n) []
  let v ← readEs O 2
  lift (rankEnd O chi chip step bits sb o.1 (toList S.n o.2) (ofList v))
  pure (o.2, ofList v)

def lastClaims (ch : Chal R) (clear0 clear1 : List (Lc R)) (pt v : Pt R) :
    M R ((C3Claim R × C3Claim R) × C3Claim R) := scope O do
  let r ← rankClaims O S ch.etap pt v
  let c ← copyClaim O S (ofList ch.zeta) clear0 clear1
  pure (r, c)

def rows (ch : Chal R) (b : B2 R) (g : GClaims R) (clear0 clear1 bits sb : List (Lc R)) :
    T R (RowsOut R) := do
  let x ← r2 O S (ofList b.pt) b.lt
  let c ← r3 O S x.1 x.2.1
  let f ← r45 O S b g c
  let t ← r6 O S ch.eta f.2.1 f.2.2.1
  let r ← r7 O S ch.chi ch.chip bits sb
  let l ← lift (lastClaims O S ch clear0 clear1 r.1 r.2)
  pure ⟨[t.1, t.2, f.1, l.2, l.1.1, l.1.2],
    [⟨toList (S.lmc + 5) x.2.2.1, toList S.lc x.1, x.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.xp), toList S.lv1 f.2.1, f.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.pa), toList (S.l3 + 1) c.lp, c.va⟩]⟩

end Aggregate.Iop.Fidelity.Fast.Rows

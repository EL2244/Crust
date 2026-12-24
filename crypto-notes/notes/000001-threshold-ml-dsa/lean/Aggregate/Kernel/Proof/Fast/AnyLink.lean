import Aggregate.Kernel.Proof.Fast.AnyInner
import Aggregate.Kernel.Proof.Fast.Link
import Aggregate.Unregistered.Statement.Fidelity.LinkDefs
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Link.Any

export Aggregate.Iop.Fidelity.Link.Any (Tail Links)

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Tree

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def sides (n : Nat) (low : Pt R) (s0 s1 hf v0 v1 v2 want : Lc R) : M R Unit := do
  let a ← prod O [compl O (low (n - 4)), v0]
  let b ← prod O [compl O (low (n - 6)), compl O (low (n - 5)), compl O (low (n - 4)), v1]
  let old ← mulAdd O s0 (add O a b) a
  let new ← mulAdd O hf v2 v2
  assertMul s1 (add O old new) (add O want old)

def twist (g h : Lc R) (y0 : List (Lc R)) (fs r pt sp : Pt R) (value claim pv av : Lc R) : M R Unit := do
  let w ← eachFold O (none :: [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13].map some) [] (rung O g r pt)
  let t ← mul O h (w.getD 5 [])
  let two ← each O [(y0, fs), (w ++ [t], sp)] fun x => slots O x.1 (toList 5 x.2)
  assertEq O (two.getD 0 []) (compl O value)
  let u ← mul O (two.getD 1 []) av
  assertMul u (compl O pv) claim

def merged (n : Nat) (tp rt : Pt R) (dv : Lc R) : M R (Lc R × Pt R) := do
  let s ← eachFold O (List.range (n + 8)) (one O, fun _ => []) (mergeAt O tp rt)
  let _ ← inv O s.1
  let claim ← hintE O
  assertMul claim s.1 dv
  pure (claim, cat (n + 1) s.2 (frm (n + 5) s.2))

def bases (n : Nat) (rb tp rt : Pt R) (dv : Lc R) : T R (Pt R × Lc R × Lc R × Lc R × Lc R) := do
  let st ← lift (merged O n tp rt dv)
  let s ← eqRoundsD O 4 (n + 4) st
  let x ← readEs O 4
  lift (tableRows O rb x s.1)
  let nu ← chals O 2
  let gk ← readEs O 3
  let xv ← lift (mle O x nu)
  lift (sides O n (frm 4 s.2) (s.2 (n + 1)) (s.2 (n + 2)) (s.2 (n + 3)) (gk.getD 0 []) (gk.getD 1 []) (gk.getD 2 []) xv)
  pure (cat 2 (ofList nu) s.2, s.2 (n + 3), gk.getD 0 [], gk.getD 1 [], gk.getD 2 [])

def roots (n : Nat) (u pp : Pt R) (y pv : Lc R) : T R (Tail R) := do
  let l ← dense O 10 7 (n + 1) (pv, cat 6 u (cat 10 pp fun _ => y))
  let o ← bot O 10 (n + 4) l
  let v ← readEs O 3
  boundary O
  lift (sides O n o.word (o.word (n + 1)) (o.word (n + 2)) (o.word (n + 3)) (v.getD 0 []) (v.getD 1 []) (v.getD 2 [])
    o.value)
  let t ← bases O n o.rb o.tp o.rt o.dv
  pure ⟨⟨cat 10 o.row (frm (n - 3) o.word), o.bit, o.word, v.getD 0 [], v.getD 1 [], t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩,
    v.getD 2 [], t.2.2.2.2⟩

def verify (n : Nat) (xi : List (Lc R)) (ll nl : Lc R) : T R (Top.Any.LinkOut R) := do
  lift (need (xi.length == 13 && decide (6 ≤ n)))
  let om ← chal O
  let v ← lift (mulAdd O om (add O ll nl) ll)
  let l ← dense O 6 8 5 (v, cat 10 (ofList xi) (cat 1 (fun _ => om) (frm 10 (ofList xi))))
  let y0 ← readSlots O
  let g ← chal O
  let h ← chal O
  let claim ← lift (horner O g h y0)
  let s ← plainRounds O 29 claim
  let d := s.2
  let pt : Pt R := fun k => if k < 6 then d (5 - k) else d k
  let sp : Pt R := fun k => d (18 - k)
  let pp : Pt R := fun k => if k < 4 then d (22 - k) else d (19 + k)
  let pv ← readE O
  let av ← readE O
  boundary O
  lift (twist O g h y0 (frm 6 l.2) (cat 6 l.2 (frm 11 l.2)) pt sp l.1 s.1 pv av)
  let t ← roots O n pt pp (pt 13) pv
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
    kHalf := t.word (n + 3)
    omega := ⟨toList 12 (cat 5 sp (frm 6 pt)), toList 10 pp, av⟩
    a := {
      row := toList n (cat 3 (frm 3 t.bit) t.word)
      word := toList 12 (cat 7 (frm 6 t.row) (cat 3 t.bit (frm 13 t.row)))
      bit := toList 6 t.row
      value := t.vA }
    gaPt := toList (n + 3) t.gPt ++ [[]], gaValue := t.gaVal }

def pushLinks (n : Nat) (l a : Top.BitClaim R) (words : List (Lc R)) :
    T R (Links R × List (Top.Link R) × Top.MessageClaim R) := do
  let u ← chal O
  let p ← lift (point O u n)
  let v ← lift (value O words p)
  let u' ← chal O
  let c ← lift (scope O (squares O (12 + n) u'))
  let pv ← lift (hintE O)
  pure (⟨l.bit ++ (l.word.take 8 ++ List.replicate 4 (one O) ++ l.word.drop 8), p, a.bit ++ a.word, c.take 13⟩,
    [⟨l.row, 114688, 14, l.value⟩, ⟨p.pl, 114688, 13, v⟩, ⟨a.row, 126976, 12, a.value⟩, ⟨c.drop 13, 122880, 13, pv⟩],
    ⟨c.drop 13, c.take 13, pv⟩)

def clearWeight (p : Point R) (ps pj : List (Lc R)) : M R (Lc R) := do
  let w ← Link.weight O p ps (pj.take 8 ++ pj.drop 12)
  prod O (cut pj 8 4 ++ [w])

def ones (n : Nat) (a b : Pt R) : M R (Pt R) := do
  let o ← each O (List.range n) fun i => mul O (a i) (b i)
  pure (ofList o)

def zero (a b ab : Lc R) : Lc R := sum O [one O, a, b, ab]

def eqOn (n : Nat) (a b : Pt R) : M R (Lc R) := eqEval O (toList n a) (toList n b)

def six (a b : Pt R) (o0 o1 : Lc R) : M R (Lc R) := do
  let all ← eqOn O 2 (frm 1 a) (frm 1 b)
  let top ← mul O o0 o1
  mul O (eq1 O (a 0) (b 0)) (add O all top)

def onRho (cw pj o : Pt R) (e3 top o46 : Lc R) : M R (Lc R) := do
  let all ← eqOn O 4 (frm 8 cw) (frm 8 pj)
  let blocks ← mul O (eq1 O (cw 7) (pj 7)) (add O all top)
  prod O [e3, o 3, o46, blocks, zero O (cw 12) (pj 12) (o 12)]

def onOwn (cw pj o : Pt R) (e2 e3 : Lc R) : M R (Lc R) := do
  let e5 ← prod O [e3, eq1 O (cw 3) (pj 3), eq1 O (cw 4) (pj 4), o 5]
  let low ← prod O [e2, o 2, o 3, o 4, zero O (cw 5) (pj 5) (o 5)]
  let k ← six O (frm 7 cw) (frm 7 pj) (o 8) (o 9)
  let y ← eqOn O 2 (frm 10 cw) (frm 10 pj)
  prod O [add O e5 low, o 6, k, y]

def onSource (cw pj : Pt R) : M R (Lc R) := do
  let b := frm 2 pj
  let o ← ones O 5 cw b
  let l3 ← eqOn O 3 cw b
  let h2 ← eqOn O 2 (frm 3 cw) (frm 3 b)
  let from24 ← mul O (o 3) (o 4)
  let most ← mul O l3 (add O h2 from24)
  let at23 ← prod O [o 0, o 1, o 2, zero O (cw 3) (b 3) (o 3), o 4]
  let kb := cat 1 (frm 7 pj) (frm 10 pj)
  let ko ← ones O 2 (frm 8 cw) (frm 1 kb)
  let k ← six O (frm 7 cw) kb (ko 0) (ko 1)
  let y ← eqOn O 2 (frm 10 cw) pj
  prod O [cw 5, cw 6, pj 8, pj 9, add O most at23, k, y]

def byAddress (cw pj : Pt R) : M R (Lc R) := do
  let o ← ones O 13 cw pj
  let e2 ← eqOn O 2 cw pj
  let e3 ← mul O e2 (eq1 O (cw 2) (pj 2))
  let o78 ← prod O [o 8, o 9]
  let o11 ← prod O [o 10, o 11]
  let top ← mul O o78 o11
  let o46 ← prod O [o 4, o 5, o 6]
  let rho ← onRho O cw pj o e3 top o46
  let own ← onOwn O cw pj o e2 e3
  let src ← onSource O cw pj
  let mu ← prod O [e3, zero O (cw 3) (pj 3) (o 3), o46, o 7, top]
  let lane31 ← mul O (o 12) (sum O [own, src, mu])
  pure (add O rho lane31)

def weight (cw ps pj : List (Lc R)) : M R (Lc R) := do
  need (ps.length == 6 && pj.length == 13 && cw.length == 13)
  let w ← byAddress O (ofList cw) (ofList pj)
  prod O ((List.range 6).map (fun k => add O (one O) (scale O (ps.getD k []) (O.ck (1 ^^^ 2 ^ 2 ^ k)))) ++ [w])

def linkEval (p : Links R) (q : Nat) (ps pj : List (Lc R)) : M R (Lc R) :=
  match q with
  | 0 => eqEval O p.blockL (ps ++ pj)
  | 1 => clearWeight O p.clear ps pj
  | 2 => eqEval O p.planes (ps ++ pj)
  | _ => weight O p.cw ps pj

end Aggregate.Iop.Fidelity.Fast.Link.Any

import Aggregate.Kernel.Proof.Fast.AnyInner
import Aggregate.Kernel.Proof.Fast.BoolTop
import Aggregate.Unregistered.Statement.Fidelity.BoolTop
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.BoolHalf.Any

export Aggregate.Iop.Fidelity.BoolHalf.Any (ownPoint inBlock Blocks noShift noRound Start Closed)

open Aggregate.Iop.Fidelity.Fast.Transcript

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

def blockSide (f : Lc R) (pj r : List (Lc R)) : M R (Lc R × Lc R × Lc R) := do
  let pi ← prod O ((r.drop 8).take 4)
  let low := eq1 O (nth r 7) (nth pj 7)
  let high ← eqEval O ((r.drop 8).take 4) ((pj.drop 8).take 4)
  let eh ← mul O low high
  let sig ← prod O [pi, f, low]
  pure (pi, eh, add O eh sig)

def blocks (rw : Rows R) (pj : List (Lc R)) : M R (Blocks R) := do
  let f ← prod O ((pj.drop 8).take 4)
  let s ← each O [rw.rt, rw.zt] (blockSide O f pj)
  pure ⟨s.map (·.1), s.map (·.2.1), s.map (·.2.2), f⟩

def shifts (r tk pj et : List (Lc R)) : M R (Lc R) := do
  let full ← shiftedPairs O r pj
  let out ← dot O (noShift.map (nth tk)) (noShift.map fun t => nth et (t - 1))
  pure (add O full out)

def closed (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (ps pj eh : List (Lc R)) : M R (Lc R × Lc R) := do
  let et ← eqWires O (pj.take 7)
  let el ← eqWires O (pj.drop 7)
  let el := el.take 25
  let r ← correlate O ps rw.lag
  let u ← pulled O r el
  let rv ← bySide O C rw u
  let sh0 ← shifts O rw.rt tk.1 (pj.take 7) et
  let sh1 ← shifts O rw.zt tk.2 (pj.take 7) et
  let full ← prodLoop O (List.zipWith (eq1 O) rw.rt (pj.take 7))
  let off ← dot O (noRound.map (nth tk.1)) (noRound.map (nth et))
  let sh0 ← mul O sh0 (nth eh 0)
  let sh1 ← mul O sh1 (nth eh 1)
  let sm ← mul O (add O full off) (nth eh 0)
  let out ← prod O [scaled O el 25 (wo O C), nth r 0, sm]
  let s0 ← mul O rv.1 sh0
  let s0 ← mul O (nth rw.al 4) (add O s0 out)
  let s1 ← mul O rv.2 sh1
  let a ← each O (List.range 24) fun j =>
    fix O (sum O ((List.range 5).map fun u => nth tk.1 (24 * u + j)))
  let v ← dot O a (rc.map fun m =>
    lincombK O rw.lag ((List.range 64).map fun s => if m.testBit s then 1 else 0))
  let crr ← mul O (nth rw.al 4) (scale O v (wo O C 0))
  pure (add O s0 s1, crr)

def generic (rw : Rows R) (zc : List (Lc R)) : M R (Lc R × Lc R × List (Lc R)) := do
  let idx := zc.drop 7
  let e8 ← eqWires O (idx.take 3)
  let w0 ← mul O (nth rw.al 4) (add O (nth e8 2) (scale O (nth e8 5) (g O C 1)))
  let w1 ← dot O [nth rw.al 0, nth rw.al 1, scale O (nth rw.al 2) (g O C 1), nth rw.al 3]
    [nth e8 0, nth e8 1, nth e8 3, nth e8 4]
  let yb := (idx.drop 3).take 4
  let y4 ← eqWires O yb
  let ysum1 ← prodLoop O (List.zipWith (eq1 O) yb rw.zy ++ [nth rw.zy 4])
  let t0 ← tsum O (idx.drop 7) rw.rt
  let t1 ← tsum O (idx.drop 7) rw.zt
  let corr ← correlate O (zc.take 6) rw.lag
  let g0 ← prod O [w0, scaled O y4 16 fun b => zk O C (16 + b), t0]
  let g1 ← prod O [w1, ysum1, t1]
  pure (g0, g1, corr)

def wideSide (eu : List (Lc R)) (onGen onUnit : Lc R) (tk : List (Lc R)) (a gen r7 : Lc R) : M R (Lc R × Lc R) := do
  let starts := (List.range 5).map fun i => nth tk (24 * i)
  let first ← dot O (eu.take 5) starts
  let second ← dot O ((eu.drop 5).take 5) starts
  let lane ← mul O onUnit a
  let rows ← mul O onGen gen
  let u0 ← mul O lane first
  let u1 ← mul O lane second
  let ws ← lerp O (add O rows u0) u1 r7
  pure (add O rows u0, ws)

def wRowWide (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (zc : List (Lc R)) :
    M R (List (Lc R) × List (Lc R)) := do
  let idx := zc.drop 7
  let cb := nth zc 6
  let gen ← generic O C (inBlock rw) zc
  let elo ← eqWires O (idx.take 5)
  let eu ← eqWires O ((idx.drop 5).take 4)
  let u ← pulled O gen.2.2 (elo.take 25)
  let a ← bySide O C rw u
  let a0 ← mul O (nth rw.al 4) a.1
  let onGen ← mul O (add O cb (one O)) (nth gen.2.2 0)
  let onUnit ← prod O ((idx.drop 9).map (fun x => add O x (one O)) ++ [cb])
  let s ← each O [(tk.1, a0, gen.1, nth rw.rt 7), (tk.2, a.2, gen.2.1, nth rw.zt 7)] fun x =>
    wideSide O eu onGen onUnit x.1 x.2.1 x.2.2.1 x.2.2.2
  pure (s.map (·.1), s.map (·.2))

def zerocheck (n : Nat) (l0 l1 l2 l3 : Link R) (tau : List (Lc R)) (value : Lc R) : T R (Zerocheck R) := do
  let ro ← chals O n
  let rt ← chals O 11
  let rt := cst O C.r0 :: rt
  let gs ← readList O 63
  let z ← chal O
  let what ← lift (whatAt O C z)
  let claim ← lift (skipEval O C gs what)
  let ub ← chals O 5
  let h ← lift (dot O ub [l0.value, l1.value, l2.value, l3.value, value])
  let s1 ← rounds O 4 (fun k (c : Lc R × Lc R) m x => do
      let a ← gruen O c.1 (nth ro k) (nth m 0) (nth m 1) x
      let b ← interp O c.2 (nth m 2) (nth m 3) x
      pure (a, b)) (List.range n).reverse (claim, h)
  let zo := s1.2.reverse
  let cb ← readE O
  let moved ← readEs O 5
  lift do
    let t ← each O (List.range 5) fun j => do
      let q ← eqEval O ([l0.tau, l1.tau, l2.tau, l3.tau, tau].getD j []) zo
      mul O q (nth ub j)
    let t ← dot O t moved
    assertEq O s1.1.2 t
  let s2 ← rounds O 2 (fun k c m x => gruen O c (nth rt k) (nth m 0) (nth m 1) x)
    (List.range 12).reverse (add O s1.1.1 cb)
  let s3 ← rounds O 3 (fun _ c m x => cubic O c (nth m 0) (nth m 1) (nth m 2) x)
    (List.range 5).reverse s2.1
  let f ← readEs O 4
  lift do
    let k ← zkAt O C s3.2.reverse
    let a ← mul O (nth f 0) (nth f 1)
    let b ← mul O (nth f 2) (nth f 3)
    assertMul k (add O a b) s3.1
  pure ⟨what, rt, zo, s2.2.reverse, s3.2.reverse, f, moved, cb⟩

def linkWeight (eval : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Link R) (lw : Lc R)
    (ps pj : List (Lc R)) : M R (Lc R) := do
  let e ← eval ps (pj.take l.logLen)
  prod O (((List.range' l.logLen (17 - l.logLen)).map fun k =>
    if l.base.testBit k then nth pj k else add O (nth pj k) (one O)) ++ [lw, e])

def closingStart (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 l2 l3 : Link R)
    (p1w lw : List (Lc R)) (count : Lc R) (rw : Rows R) (zo pt : List (Lc R)) (claim v : Lc R) :
    M R (Start R) := do
  let w0 ← linkWeight O (eval 0) l0 (nth lw 0) (pt.drop 17) (pt.take 17)
  let w1 ← linkWeight O (eval 1) l1 (nth lw 1) (pt.drop 17) (pt.take 17)
  let w2 ← linkWeight O (eval 2) l2 (nth lw 2) (pt.drop 17) (pt.take 17)
  let w3 ← linkWeight O (eval 3) l3 (nth lw 3) (pt.drop 17) (pt.take 17)
  let w4 ← bindWeight O p1w (nth rw.al 5) (pt.drop 17) (pt.take 17)
  flush O
  let sel ← signerSelector O zo count
  let b ← blocks O rw (pt.take 17)
  let tk ← slotTables O (inBlock rw)
  let k ← closed O C (inBlock rw) tk (pt.drop 17) (ownPoint (pt.take 17) 7) b.eh
  let e0 ← prodLoop O (pt.map fun x => add O x (one O))
  let se ← mul O sel e0
  let a ← mul O (add O k.1 (sum O [w0, w1, w2, w3, w4])) v
  let c ← mul O se k.2
  pure ⟨tk, b, se, sum O [claim, a, c]⟩

def lastTest (rw : Rows R) (S : Start R) (zc : List (Lc R)) (claim v tb kb ts ks : Lc R) : M R Unit := do
  let w ← wRowWide O C rw S.tk zc
  let onTb ← dot O w.1 S.b.sigma
  let onKb ← dot O w.1 [add O (nth S.b.pi 0) (one O), add O (nth S.b.pi 1) (one O)]
  let onSig ← dot O w.2 S.b.pi
  let vtb ← mul O v tb
  let ekb ← mul O S.se kb
  let eks ← mul O S.se ks
  let vts ← prod O [v, S.b.f, ts]
  let block ← dot O [onTb, onKb] [vtb, ekb]
  assertMul onSig (add O vts eks) (add O claim block)

def values (pt : List (Lc R)) (lam tb kb ts ks : Lc R) : M R (Lc R × Lc R) := do
  let eb ← prodLoop O ((ownPoint (pt.take 17) 7 ++ pt.drop 17).map fun x => add O x (one O))
  let es ← mul O eb (add O (nth pt 7) (one O))
  let v ← each O [(ts, ks, es), (tb, kb, eb)] fun x => do
    let ek ← mul O x.2.2 x.2.1
    lerp O x.1 ek lam
  pure (nth v 0, nth v 1)

def closing (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 l2 l3 : Link R)
    (p1w : List (Lc R)) (count : Lc R) (Z : Zerocheck R) : T R (Closed R) := do
  let lag ← lift (lagFixed O C Z.what)
  let al ← chals O 6
  let lw ← chals O 4
  let rw ← lift (rowsNew O C lag al Z.rt Z.zt Z.zy)
  let x ← lift (dot O al (Z.f ++ [Z.cb, nth Z.moved 4]))
  let y ← lift (dot O lw (Z.moved.take 4))
  let s ← plain O (sum O [x, y]) 23
  let v ← readE O
  let S ← lift (closingStart O C eval l0 l1 l2 l3 p1w lw count rw Z.zo s.2 s.1 v)
  let t ← plain O S.claim 20
  let m ← readEs O 4
  lift (lastTest O C rw S t.2 t.1 v (nth m 0) (nth m 1) (nth m 2) (nth m 3))
  let lam ← chal O
  let w ← lift (values O s.2 lam (nth m 0) (nth m 1) (nth m 2) (nth m 3))
  pure ⟨Z.zo, s.2, t.2, v, lam, w.1, w.2⟩

def finish (n : Nat) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 l2 l3 : Link R)
    (tau p1w : List (Lc R)) (value count : Lc R) : T R (Closed R) := do
  let _ ← eachT O [l0, l1, l2, l3] (absorbLink O lb)
  let Z ← zerocheck O C n l0 l1 l2 l3 tau value
  closing O C eval l0 l1 l2 l3 p1w count Z

def boolean (n lr0 : Nat) (S : Top.Session R) (links : List (Top.Link R))
    (count : Lc R) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) : T R (Top.Any.Closed R) :=
  match links with
  | [a, b, c, d] => do
    lift (need (a.tau.length == n && b.tau.length == n && c.tau.length == n && d.tau.length == n &&
      S.bind.tau.length == n && S.bind.pJ.length == 17))
    let x ← finish O lb C n eval (ofTop a) (ofTop b) (ofTop c) (ofTop d) S.bind.tau S.bind.pJ S.bind.value count
    pure ⟨⟨.eq ((x.pt.take 17).drop lr0), .eq (x.pt.drop 17), x.zo ++ x.pt.take lr0, x.v⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 8 ++ [[]] ++ x.pt.drop 17, x.lam, x.sig⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 7 ++ [[], one O] ++ x.pt.drop 17, x.lam, x.block⟩⟩
  | _ => do
    lift (need false)
    pure ⟨⟨.eq [], .eq [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩

end Aggregate.Iop.Fidelity.Fast.BoolHalf.Any

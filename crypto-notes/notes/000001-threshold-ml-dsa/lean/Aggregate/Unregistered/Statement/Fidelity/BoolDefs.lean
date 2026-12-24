import Aggregate.Circuit.Statement.Fidelity.BoolHalf
/-! # The circuit's Boolean half and closing rounds for unregistered keys

This module records the rows by which the outer circuit runs the Boolean half of the inner verifier for unregistered
keys, from the absorption of the four links up to the opening. It follows the paragraphs on the Boolean half and on
the claims that leave in section 5 of specs/unregistered-keys.md, which amend section 8 of specs/aggregate-inner-proof.md. A slot has 12 step
coordinates and 17 word coordinates. A block has 7 step coordinates and
holds five calls of the permutation, of 24 rounds each. -/

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

/-- The word point as one of the two circuits of a slot reads it: the first `tl` coordinates of `pj` (the steps), then the
coordinates from 12 on (the lanes). -/
def ownPoint (pj : List (Lc R)) (tl : Nat) : List (Lc R) := pj.take tl ++ pj.drop 12

/-- The row data `rw` with the step points `rt` and `zt` cut to their first seven coordinates, which are the steps of one
block. All other fields stay. -/
def inBlock (rw : Rows R) : Rows R := { rw with rt := rw.rt.take 7, zt := rw.zt.take 7 }

/-- The block factors of the closing rounds. The lists `pi`, `eh` and `sigma` hold pi_x, eh_x and bs_x of the
specification for the sides x = 0 and 1. The field `f` holds F = pj_8 pj_9 pj_10 pj_11. -/
structure Blocks (R : Type) where
  (pi eh sigma : List (Lc R))
  f : Lc R

/-- The block factors of the side whose step point is `r`, with `f` for F. It returns pi = r_8 r_9 r_10 r_11, eh =
eq(r[7..12], pj[7..12]) and bs = eh + pi F eq(r_7, pj_7). -/
def blockSide (f : Lc R) (pj r : List (Lc R)) : M R (Lc R × Lc R × Lc R) := do
  let pi ← prod O ((r.drop 8).take 4)
  let low := eq1 O (nth r 7) (nth pj 7)
  let high ← eqEval O ((r.drop 8).take 4) ((pj.drop 8).take 4)
  let eh ← mul O low high
  let sig ← prod O [pi, f, low]
  pure (pi, eh, add O eh sig)

/-- Computes F from coordinates 8 to 11 of `pj`, then the block factors of side 0 at `rw.rt` and of side 1 at `rw.zt`. -/
def blocks (rw : Rows R) (pj : List (Lc R)) : M R (Blocks R) := do
  let f ← prod O ((pj.drop 8).take 4)
  let s ← each O [rw.rt, rw.zt] (blockSide O f pj)
  pure ⟨s.map (·.1), s.map (·.2.1), s.map (·.2.2), f⟩

/-- The steps t from 1 to 127 that are at least 120 or a multiple of 24. They are the steps from 1 on that lie outside the
set SH of a block with five calls of the permutation. -/
def noShift : List Nat := (List.range 128).filter fun t => 1 ≤ t && (120 ≤ t || t % 24 == 0)
/-- The steps 120 to 127 of a block, which hold no round of the permutation. They are the steps outside the set SM. -/
def noRound : List Nat := (List.range 128).filter fun t => 120 ≤ t

/-- The sum of `tk` at t times `et` at t - 1 over the steps t = 24 u + j with u < 5 and 1 <= j < 24, which form the set SH
of a block. This holds when `r` and `pj` have seven coordinates and `tk` and `et` are their eq tables. The code takes
`shiftedPairs` at `r` and `pj` and adds the terms of the steps in `noShift`, which cancels them in characteristic 2. -/
def shifts (r tk pj et : List (Lc R)) : M R (Lc R) := do
  let full ← shiftedPairs O r pj
  let out ← dot O (noShift.map (nth tk)) (noShift.map fun t => nth et (t - 1))
  pure (add O full out)

/-- Returns the pair (RR, Kr) for five calls of the permutation at steps 24 i. Here `rw` holds the step points cut to a
block, `tk` holds their tables q0 and q1, and `pj` holds seven step coordinates and then the lane coordinates. Side x
of RR takes the factor at place x of `eh`, and Kr takes no such factor. -/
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

/-- The weights of the generic rows at the row point `zc` = (b': 6, c, idx: 13), on the step points that `rw` holds. It
returns side 0 and side 1 of gen, each without the factor Cr_b'(0), and the list of correlations Cr_b'(d). -/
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

/-- One side of the row weights wb and ws, with `tk` the side's table and `r7` coordinate 7 of its step point. The weight
wb is `onGen` `gen` + `onUnit` `a` s0, and ws is (1 + `r7`) wb + `r7` `onUnit` `a` s1. Here s0 and s1 sum `tk` at 24 i
times `eu` at i and at 5 + i, over i < 5. -/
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

/-- The row weights at the point `zc` = (b': 6, c, idx: 13), with `tk` the tables q0 and q1 on seven step coordinates. It
returns wb, the weights for the block circuit, and ws, the weights for the signature circuit, each as a list over the
sides 0 and 1. Generic rows take the factor (1 + c) Cr_b'(0), and inputs of the permutation take c times the product
of 1 + idx_i over i from 9 on. -/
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

/-- The zerocheck of the Boolean half, from the draw of ro to the test zk~(zy) (p_0 p_1 + p_2 p_3) = claim, with `n` slot
rounds, 12 step rounds and 5 cubic rounds. The slot rounds carry five claims, the four links and the sample with slot
point `tau` and value `value`, and one test ties them to the five values mv. It returns the data that `whatAt` gives
at z, the points rt, zo, zt and zy, and the read values p, mv and cb. -/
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

/-- The part of known that link `l` gives. It is `lw` times the link's weight, which `eval` computes at `ps` and the first
`l.logLen` coordinates of `pj`, times eq of the coordinates from `l.logLen` to 16 with the same bits of `l.base`. -/
def linkWeight (eval : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Link R) (lw : Lc R)
    (ps pj : List (Lc R)) : M R (Lc R) := do
  let e ← eval ps (pj.take l.logLen)
  prod O (((List.range' l.logLen (17 - l.logLen)).map fun k =>
    if l.base.testBit k then nth pj k else add O (nth pj k) (one O)) ++ [lw, e])

/-- What the closing rounds start from. The field `tk` holds the tables q0 and q1 on seven step coordinates, and `b` holds
the block factors. The field `se` holds e = sel eq(p, 0), and `claim` holds the claim before the 20 rounds. -/
structure Start (R : Type) where
  tk : List (Lc R) × List (Lc R)
  b : Blocks R
  (se claim : Lc R)

/-- Computes the start of the closing rounds at the point `pt` = (pj: 17, ps) of the linear check. It sums known from the
four link weights and the weight of the sample at `p1w`, and takes sel from `zo` and `count`. The new claim is `claim`
+ (RR + known) `v` + e Kr, with e = sel eq(`pt`, 0). -/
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

/-- The last test of the closing rounds at the row point `zc`. It requires claim = sum_x [ wb_x (v bs_x Tb + e (1 + pi_x)
Kb) + ws_x pi_x (v F Ts + e Ks) ] over the sides x = 0, 1. The code states it as one product row, with the terms in wb
moved to the side of `claim`. -/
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

/-- The values of the first two claims that leave, with `lam` for the challenge lb. It returns (1 + lb) Ts + lb eq(qs, 0)
Ks for the signature circuit, then (1 + lb) Tb + lb eq(qb, 0) Kb for the block circuit. It computes eq(qs, 0) as
eq(qb, 0) (1 + pj_7). -/
def values (pt : List (Lc R)) (lam tb kb ts ks : Lc R) : M R (Lc R × Lc R) := do
  let eb ← prodLoop O ((ownPoint (pt.take 17) 7 ++ pt.drop 17).map fun x => add O x (one O))
  let es ← mul O eb (add O (nth pt 7) (one O))
  let v ← each O [(ts, ks, es), (tb, kb, eb)] fun x => do
    let ek ← mul O x.2.2 x.2.1
    lerp O x.1 ek lam
  pure (nth v 0, nth v 1)

/-- What the Boolean half hands to the opening and to the fold. The fields `zo`, `pt` and `zc` hold the slot point, the
point (pj, ps) of the linear check and the row point, and `v` holds the claimed value of the slot oracle's bits at
(zo, pj, ps). The field `lam` holds the challenge lb, and `sig` and `block` hold the values of the claims on the
tables of the signature circuit and the block circuit. -/
structure Closed (R : Type) where
  (zo pt zc : List (Lc R))
  (v lam sig block : Lc R)

/-- The linear check and the closing rounds, on the output `Z` of the zerocheck. It draws a (6) and lw (4), runs 23 plain
rounds from sum_(i<4) a_i p_i + a_4 cb + a_5 mv_4 + sum_(q<4) lw_q mv_q, reads v, and runs 20 plain rounds from the
claim of `closingStart`. It then reads Tb, Kb, Ts and Ks, makes `lastTest`, draws lb and computes the values of the
two claims. -/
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

/-- The whole Boolean half up to the opening, for four links and `n` slot coordinates. It absorbs the links in order, then
runs `zerocheck` and `closing`. The sample of the slot oracle has slot point `tau`, word point `p1w` and value
`value`. -/
def finish (n : Nat) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 l2 l3 : Link R)
    (tau p1w : List (Lc R)) (value count : Lc R) : T R (Closed R) := do
  let _ ← eachT O [l0, l1, l2, l3] (absorbLink O lb)
  let Z ← zerocheck O C n l0 l1 l2 l3 tau value
  closing O C eval l0 l1 l2 l3 p1w count Z

end Aggregate.Iop.Fidelity.BoolHalf.Any

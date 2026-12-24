import Aggregate.Circuit.Statement.Fidelity.BoolHalf
import Aggregate.Kernel.Proof.Fast.Gadgets
import Aggregate.Kernel.Proof.Fast.Transcript

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.BoolHalf

open Aggregate.Iop.Fidelity.Fast.Transcript

export Aggregate.Iop.Fidelity.BoolHalf (Cn)

variable {R : Type} [Add R] [Mul R] [Kernel.Ck R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

export Aggregate.Iop.Fidelity.BoolHalf (words)

export Aggregate.Iop.Fidelity.BoolHalf (pw)

def f8 (v : Nat) : R :=
  (List.range 8).foldl (fun s i => if v.testBit i then s + pw O C.A i else s) (O.ck 0)

def whatC : Nat → Nat → R
  | 0, z => f8 O C z
  | k + 1, z => let w := whatC k z; (w * w + w) * C.step k

def tw (y : Nat) : R := pw O C.t1 (y % 2) * pw O C.t2 (y / 2 % 2)

def zk (y : Nat) : R :=
  if y < 4 then tw O C y else if y = 4 then f8 O C 0x20 + f8 O C 0x08 * C.t1
  else if 16 ≤ y ∧ y < 32 then O.y 1 * tw O C ((y - 16) / 4) * f8 O C (4 ^ (y % 4)) else O.ck 0

def g (k : Nat) : R := pw O C.A k

def wb0 (i : Nat) : R :=
  zk O C (i / 5) * (g O C (i % 5) + g O C ((i % 5 + 3) % 5) + if i % 5 = 1 then C.d 1 * C.d 1 else O.ck 0)

def wo (i : Nat) : R := zk O C (i / 5) * g O C (i % 5)

export Aggregate.Iop.Fidelity.BoolHalf (rho)

export Aggregate.Iop.Fidelity.BoolHalf (dst)

export Aggregate.Iop.Fidelity.BoolHalf (rc)

export Aggregate.Iop.Fidelity.BoolHalf (nth)

def whatFrom (w : Lc R) : List Nat → M R (List (Lc R))
  | [] => pure [w]
  | k :: ks => do
    let s ← sq O w
    let r ← whatFrom (scale O (add O s w) (C.step k)) ks
    pure (w :: r)

def whatAt (z : Lc R) : M R (List (Lc R)) := whatFrom O C z (List.range 6)

def side (w : List (Lc R)) (k z : Nat) : Lc R := add O (nth w k) (cst O (O.ck 1 + whatC O C k z))

def skipEval (gs w : List (Lc R)) : M R (Lc R) := do
  let s ← dot O gs (gs.map fun _ => one O)
  need (gs.length == 63)
  let v ← turns (fun p k => each O (List.range (p.length / 2)) fun h => do
    let t ← mul O (side O C w k (64 + h * 2 ^ (k + 1))) (add O (nth p (2 * h)) (nth p (2 * h + 1)))
    pure (add O (nth p (2 * h + 1)) t)) (List.range 6) (gs ++ [s])
  mul O (nth v 0) (nth w 6)

def lagrangeFrom (w : List (Lc R)) : M R (List (Lc R)) :=
  turns (fun q k => do
    let lo ← each O (List.range q.length) fun h => mul O (nth q h) (side O C w k (h * 2 ^ (k + 1)))
    pure ((List.zipWith (fun l x => [l, add O l x]) lo q).flatten))
    [4, 3, 2, 1, 0] [side O C w 5 0, side O C w 5 32]

def lagFixed (w : List (Lc R)) : M R (List (Lc R)) := do
  let lag ← lagrangeFrom O C w
  let fixed ← each O (List.range (lag.length / 2)) fun h => fix O (nth lag (2 * h + 1))
  pure ((List.range lag.length).map fun i => if i % 2 = 0 then nth lag i else nth fixed (i / 2))

def zkAt (zy : List (Lc R)) : M R (Lc R) := do
  let t ← turns (fun p r => each O (List.range (p.length / 2)) fun h =>
      lerp O (nth p (2 * h)) (nth p (2 * h + 1)) r) zy.tail
    ((List.range 16).map fun h =>
      add O (cst O (zk O C (2 * h))) (scale O (nth zy 0) (zk O C (2 * h) + zk O C (2 * h + 1))))
  pure (nth t 0)

def selector (r bits : List (Lc R)) : M R (Lc R) := do
  let o ← eachFold O (List.range bits.length).reverse (one O, []) fun (a : Lc R × Lc R) k => do
    let t ← mul O (nth bits k) (add O (nth r k) (one O))
    let t ← mul O t a.1
    let p ← mul O a.1 (eq1 O (nth r k) (nth bits k))
    pure (p, add O a.2 t)
  pure o.2

def signerSelector (r : List (Lc R)) (s : Lc R) : M R (Lc R) := do
  let n := r.length
  let _ ← inv O s
  let b ← each O (List.range 64) fun _ => hintK O
  let _ ← each O (List.range 16) fun j => allBits O ((b.drop (4 * j)).take 4)
  let t ← combK O b ((List.range 64).map (2 ^ ·))
  zeroK O (add O s t)
  let _ ← each O (List.range (63 - n)) fun j => zeroK O (nth b (n + 1 + j))
  let _ ← each O (List.range n) fun j => assertMul (nth b n) (nth b j) []
  need (n < 64)
  selector O r (b.take (n + 1))

export Aggregate.Iop.Fidelity.BoolHalf (pos)

def msgAt (words zc : List (Lc R)) : M R (Lc R) := do
  let es ← eqWires O (zc.take 6)
  let t ← each O (List.range words.length) fun i => do
    let b ← bits O (nth words i)
    let d ← dot O b es
    prod O (((zc.drop 7).zipIdx.map fun x => if (pos i).testBit x.2 then x.1 else add O x.1 (one O)) ++
      [if i < 26 then nth zc 6 else add O (nth zc 6) (one O), d])
  pure (sum O t)

def prodLoop : List (Lc R) → M R (Lc R)
  | [] => pure (one O)
  | f :: r => eachFold O r f (mul O)

export Aggregate.Iop.Fidelity.BoolHalf (Rows)

def rowsNew (lag al rt zt zy : List (Lc R)) : M R (Rows R) := do
  let quad := [add O (nth al 1) (nth al 3), add O (nth al 2) (nth al 3), add O (nth al 0) (nth al 2),
    nth al 1, nth al 0]
  let yt ← eqWires O zy
  let wb1 ← each O (List.range 25) fun i =>
    mul O (nth yt (i / 5)) (scale O (nth quad (i % 5)) (C.d (i % 5)))
  pure ⟨lag, al, rt, zt, zy, wb1⟩

def shiftedPairs (a b : List (Lc R)) : M R (Lc R) := do
  need (a.length == b.length && !a.isEmpty)
  let ab ← mul O (nth a 0) (nth b 0)
  let o ← eachFold O (List.range (a.length - 1)) (add O (nth a 0) ab, add O (nth b 0) ab)
    fun (s : Lc R × Lc R) j => do
      let ab ← mul O (nth a (j + 1)) (nth b (j + 1))
      let x ← mul O s.1 (eq1 O (nth a (j + 1)) (nth b (j + 1)))
      let y ← mul O s.2 (add O (nth a (j + 1)) ab)
      let w ← mul O s.2 (add O (nth b (j + 1)) ab)
      pure (add O x y, w)
  pure o.1

def slotTables (rw : Rows R) : M R (List (Lc R) × List (Lc R)) := do
  let a ← scope O (eqWires O rw.rt)
  let b ← scope O (eqWires O rw.zt)
  pure (a, b)

def pulled (r w : List (Lc R)) : M R (List (Lc R)) := do
  let cs ← seq (fun x => fix O (sum O ((List.range 5).map fun y => nth w (x + 5 * y)))) (List.range 5)
  each O (List.range 25) fun m =>
    dot O [nth r ((64 - rho m % 64) % 64), nth r ((64 - (rho m + 1) % 64) % 64)]
      [add O (nth w m) (nth cs ((m % 5 + 4) % 5)), nth cs ((m % 5 + 1) % 5)]

def scaled (x : List (Lc R)) (n : Nat) (e : Nat → R) : Lc R :=
  (List.range n).foldl (fun s i => add O s (scale O (nth x i) (e i))) []

def bySide (rw : Rows R) (u : List (Lc R)) : M R (Lc R × Lc R) := do
  let s1 ← dot O ((List.range 25).map fun m => nth rw.wb1 (dst m)) u
  pure (scaled O u 25 fun m => wb0 O C (dst m), s1)

export Aggregate.Iop.Fidelity.BoolHalf (noShift)

export Aggregate.Iop.Fidelity.BoolHalf (noRound)

def shifts (r tk pj et : List (Lc R)) : M R (Lc R) := do
  let full ← shiftedPairs O r pj
  let out ← dot O (noShift.map (nth tk)) (noShift.map fun t => nth et (t - 1))
  pure (add O full out)

def closed (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (ps pj : List (Lc R)) :
    M R (Lc R × Lc R) := do
  let et ← eqWires O (pj.take 8)
  let el ← eqWires O (pj.drop 8)
  let el := el.take 25
  let r ← correlate O ps rw.lag
  let u ← pulled O r el
  let rv ← bySide O C rw u
  let sh0 ← shifts O rw.rt tk.1 (pj.take 8) et
  let sh1 ← shifts O rw.zt tk.2 (pj.take 8) et
  let full ← prodLoop O (List.zipWith (eq1 O) rw.rt (pj.take 8))
  let off ← dot O (noRound.map (nth tk.1)) (noRound.map (nth et))
  let out ← prod O [scaled O el 25 (wo O C), nth r 0, add O full off]
  let s0 ← mul O rv.1 sh0
  let s0 ← mul O (nth rw.al 4) (add O s0 out)
  let s1 ← mul O rv.2 sh1
  let a ← each O (List.range 24) fun j =>
    fix O (sum O ((List.range 10).map fun u => nth tk.1 (24 * u + j)))
  let v ← dot O a (rc.map fun m =>
    lincombK O rw.lag ((List.range 64).map fun s => if m.testBit s then 1 else 0))
  let crr ← mul O (nth rw.al 4) (scale O v (wo O C 0))
  pure (add O s0 s1, crr)

def tsum (hi r : List (Lc R)) : M R (Lc R) :=
  prodLoop O (List.zipWith (eq1 O) hi r ++ (r.drop hi.length).map fun x => add O x (one O))

def wRow (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (zc : List (Lc R)) : M R (Lc R) := do
  let idx := zc.drop 7
  let cb := nth zc 6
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
  let gen ← mul O (nth corr 0) (add O g0 g1)
  let elo ← eqWires O (idx.take 5)
  let eu ← eqWires O (idx.drop 5)
  let u ← pulled O corr (elo.take 25)
  let a ← bySide O C rw u
  let b0 ← dot O (eu.take 10) ((List.range 10).map fun u => nth tk.1 (24 * u))
  let b1 ← dot O (eu.take 10) ((List.range 10).map fun u => nth tk.2 (24 * u))
  let s0 ← prod O [nth rw.al 4, a.1, b0]
  let unit ← dot O [s0, a.2] [one O, b1]
  let x ← mul O (add O cb (one O)) gen
  let y ← mul O cb unit
  pure (add O x y)

def interp (claim h0 h2 r : Lc R) : M R (Lc R) := do
  let t ← mul O r h2
  let t ← mul O r (sum O [claim, h2, t])
  pure (add O h0 t)

def gruen (claim r d b x : Lc R) : M R (Lc R) := do
  let rd ← mul O r d
  interp O d (add O claim rd) b x

def cubic (claim m0 m1 m2 x : Lc R) : M R (Lc R) := do
  let t ← mul O x m2
  let t ← mul O x (add O m1 t)
  let t ← mul O x (sum O [claim, m1, m2, t])
  pure (add O m0 t)

def plainStep (claim m0 m1 r : Lc R) : M R (Lc R) := do
  let a ← mul O r m1
  let a ← mul O r (add O (add O a m1) claim)
  pure (add O a m0)

def rounds {α : Type} (w : Nat) (f : Nat → α → List (Lc R) → Lc R → M R α) :
    List Nat → α → T R (α × List (Lc R))
  | [], a => do
    lift (flush O)
    pure (a, [])
  | k :: ks, a => do
    lift (flush O)
    let m ← readEs O w
    let x ← chal O
    let b ← lift (f k a m x)
    let r ← rounds w f ks b
    pure (r.1, x :: r.2)

def plain (claim : Lc R) (n : Nat) : T R (Lc R × List (Lc R)) :=
  rounds O 2 (fun _ c m x => plainStep O c (nth m 0) (nth m 1) x) (List.range n) claim

export Aggregate.Iop.Fidelity.BoolHalf (Link)

def absorbE (x : Lc R) : T R Unit := do
  let w ← lift (split O lb x)
  let _ ← seqT (absorb O) w
  pure ()

def absorbLink (l : Link R) : T R Unit := do
  absorb O (const O l.base)
  absorb O (const O l.logLen)
  let _ ← seqT (absorbE O lb) (l.value :: l.tau)
  pure ()

export Aggregate.Iop.Fidelity.BoolHalf (Zerocheck)

def zerocheck (n : Nat) (l0 l1 : Link R) (tau : List (Lc R)) (value : Lc R) : T R (Zerocheck R) := do
  let ro ← chals O n
  let rt ← chals O 7
  let rt := cst O C.r0 :: rt
  let gs ← readList O 63
  let z ← chal O
  let what ← lift (whatAt O C z)
  let claim ← lift (skipEval O C gs what)
  let ub ← chals O 3
  let h ← lift (dot O ub [l0.value, l1.value, value])
  let s1 ← rounds O 4 (fun k (c : Lc R × Lc R) m x => do
      let a ← gruen O c.1 (nth ro k) (nth m 0) (nth m 1) x
      let b ← interp O c.2 (nth m 2) (nth m 3) x
      pure (a, b)) (List.range n).reverse (claim, h)
  let zo := s1.2.reverse
  let cb ← readE O
  let moved ← readEs O 3
  lift do
    let t ← each O (List.range 3) fun j => do
      let q ← eqEval O ([l0.tau, l1.tau, tau].getD j []) zo
      mul O q (nth ub j)
    let t ← dot O t moved
    assertEq O s1.1.2 t
  let s2 ← rounds O 2 (fun k c m x => gruen O c (nth rt k) (nth m 0) (nth m 1) x)
    (List.range 8).reverse (add O s1.1.1 cb)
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
  prod O (((List.range' l.logLen (13 - l.logLen)).map fun k =>
    if l.base.testBit k then nth pj k else add O (nth pj k) (one O)) ++ [lw, e])

def bindWeight (p1w : List (Lc R)) (al5 : Lc R) (ps pj : List (Lc R)) : M R (Lc R) :=
  prodLoop O ((ps.zipIdx.map fun x => add O (one O) (scale O x.1 (O.ck (1 ^^^ 2 ^ 2 ^ x.2)))) ++
    List.zipWith (eq1 O) p1w pj ++ [al5])

export Aggregate.Iop.Fidelity.BoolHalf (Closed)

def lastTest (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (pub : Option (List (Lc R)))
    (zc : List (Lc R)) (claim v tv kv sel e0 se : Lc R) : M R (Option (Lc R)) :=
  match pub with
  | none => do
    let mv ← hintE O
    let wr ← wRow O C rw tk zc
    let k ← mul O sel kv
    let a ← mul O v tv
    let b ← mul O e0 (add O k mv)
    assertMul wr (add O a b) claim
    pure (some mv)
  | some words => do
    let wr ← wRow O C rw tk zc
    let msg ← msgAt O words zc
    let a ← mul O v tv
    let b ← mul O se (add O kv msg)
    assertMul wr (add O a b) claim
    pure none

export Aggregate.Iop.Fidelity.BoolHalf (Start)

def closingStart (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (p1w lw : List (Lc R)) (count : Lc R) (rw : Rows R) (zo pt : List (Lc R)) (claim v : Lc R) :
    M R (Start R) := do
  let w0 ← linkWeight O eval0 l0 (nth lw 0) (pt.drop 13) (pt.take 13)
  let w1 ← linkWeight O eval1 l1 (nth lw 1) (pt.drop 13) (pt.take 13)
  let w2 ← bindWeight O p1w (nth rw.al 5) (pt.drop 13) (pt.take 13)
  flush O
  let sel ← signerSelector O zo count
  let tk ← slotTables O rw
  let k ← closed O C rw tk (pt.drop 13) (pt.take 13)
  let e0 ← prodLoop O (pt.map fun x => add O x (one O))
  let se ← mul O sel e0
  let a ← mul O (add O k.1 (sum O [w0, w1, w2])) v
  let b ← mul O se k.2
  pure ⟨tk, sel, e0, se, sum O [claim, a, b]⟩

def closing (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (p1w : List (Lc R)) (count : Lc R) (pub : Option (List (Lc R))) (Z : Zerocheck R) :
    T R (Closed R) := do
  let lag ← lift (lagFixed O C Z.what)
  let al ← chals O 6
  let lw ← chals O 2
  let rw ← lift (rowsNew O C lag al Z.rt Z.zt Z.zy)
  let x ← lift (dot O al (Z.f ++ [Z.cb, nth Z.moved 2]))
  let y ← lift (dot O lw (Z.moved.take 2))
  let s ← plain O (sum O [x, y]) 19
  let v ← readE O
  let S ← lift (closingStart O C eval0 eval1 l0 l1 p1w lw count rw Z.zo s.2 s.1 v)
  let t ← plain O S.claim 20
  let tv ← readE O
  let kv ← readE O
  let mv ← lift (lastTest O C rw S.tk pub t.2 t.1 v tv kv S.sel S.e0 S.se)
  let lam ← chal O
  let value ← lift do
    let ek ← mul O S.e0 kv
    let a ← mul O (add O lam (one O)) tv
    let b ← mul O lam ek
    flush O
    pure (add O a b)
  pure ⟨Z.zo, s.2, t.2, v, lam, value, mv⟩

def finish (n : Nat) (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (tau p1w : List (Lc R)) (value count : Lc R) (pub : Option (List (Lc R))) : T R (Closed R) := do
  let _ ← eachT O [l0, l1] (absorbLink O lb)
  let Z ← zerocheck O C n l0 l1 tau value
  closing O C eval0 eval1 l0 l1 p1w count pub Z

end Aggregate.Iop.Fidelity.Fast.BoolHalf

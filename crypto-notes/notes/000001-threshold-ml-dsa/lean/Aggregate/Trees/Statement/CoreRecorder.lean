import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Circuit.Statement.Fidelity.Opening
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Opening

/-!
# The verifier of a middle proof and the fold of claims, as programs that record their rows

Each definition makes the rows of the matching part of the circuit, in the same order and with the same numbers. Loops
that follow one another with no row between them are written as one loop. This file imports no library, so that a
driver can run it on machine words.
-/

namespace Aggregate.Tree.Core
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths

/-- A level of the opening: its count of folds, rate, grinding bits, height of the cap and count of queries. -/
structure Level where (k rate grind cap queries : Nat)
/-- The layout of the middle system, the sizes of its stack, the length of a statement, the two levels, and two tables
of words. -/
structure Kind where
  (mu lu nb na lf mi sl cut : Nat)
  (MU M len : Nat)
  (a b : Level)
  basis : List Nat
  unfrob : Nat → List Nat

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Entry `i` of a list of forms, and zero past its end. -/
def nth (l : List (Lc R)) (i : Nat) : Lc R := l.getD i []
/-- `lin` plus a sum of products, as a new element. -/
def dotAdd (a b : List (Lc R)) (lin : Lc R) : M R (Lc R) := do
  let w ← hintE O
  assertDot O a b (add O w lin)
  pure w
/-- `(1 + a) b`. -/
def notMul (a b : Lc R) : M R (Lc R) := mulAdd O a b b
/-- The list `l` and `n` more entries, each made from the last one. -/
def extend (f : Lc R → M R (Lc R)) (l : List (Lc R)) (n : Nat) : M R (List (Lc R)) :=
  turns (fun l _ => do let x ← f (l.getLastD []); pure (l ++ [x])) (List.range n) l

/-! ## The Keccak layers -/

def rho : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def pi (l : Nat) : Nat := l / 5 + 5 * ((2 * (l % 5) + 3 * (l / 5)) % 5)
/-- The round constants of rounds 12 to 23. -/
def rc : List Nat := [0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
  0x8000000000000080, 0x800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]

/-- The three kinds of round. Each gives the new claim and its coin. -/
def cubic (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 3
  let x ← chal O
  lift do
    let t ← mulAdd O x (nth m 2) (add O (nth m 1) (nth m 2))
    let u ← mulAdd O x t (add O claim t)
    let c ← mulAdd O x u (nth m 0)
    pure (c, x)
@[inherit_doc cubic] def eqRound (n : Nat) (e claim : Lc R) : T R (Lc R × Lc R) := do
  let h ← readEs O n
  let x ← chal O
  lift do
    let t ← turns (fun t a => mulAdd O x t a) h.dropLast.reverse (h.getLastD [])
    let c ← dotAdd O [e, x] [sum O h, t] claim
    pure (c, x)
@[inherit_doc cubic] def column (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let x ← chal O
  lift do
    let t ← mulAdd O x (nth m 1) (add O (nth m 1) claim)
    let c ← mulAdd O x t (nth m 0)
    pure (c, x)
/-- `n` rounds. They give the last claim and the coins in order. -/
def rounds (f : Nat → Lc R → T R (Lc R × Lc R)) (claim : Lc R) (n : Nat) : T R (Lc R × List (Lc R)) :=
  eachFoldT O (List.range n) (claim, []) fun s k => do
    let d ← f k s.1
    pure (d.1, s.2 ++ [d.2])

/-- The first `n` entries of the table of eq at the coordinates 6 to 8 of `r`. -/
def planes (r : List (Lc R)) (n : Nat) : M R (List (Lc R)) := do
  let p ← mul O (nth r 6) (nth r 7)
  let q := [sum O [one O, nth r 6, nth r 7, p], add O (nth r 6) p, add O (nth r 7) p, p]
  seq (fun y => if y < 4 then mulAdd O (nth q y) (nth r 8) (nth q y) else mul O (nth q (y - 4)) (nth r 8)) (List.range n)

/-- A form `v`, read as `1 + v` if the flag is set. -/
abbrev Flagged (R : Type) := Bool × Lc R
/-- `lin + a b` in one row. -/
def times (a b : Flagged R) (lin : Lc R) : M R (Flagged R) := do
  let l := if a.1 then add O lin b.2 else lin
  let w ← mulAdd O a.2 b.2 (if b.1 then add O l a.2 else l)
  pure (a.1 && b.1, w)

/-- The product of a Laurent polynomial `p` with `2 s - 1` coefficients and `f 0 X^-s + (1 + f 1) + f 2 X^s`, where `f 1 = f 0 + f 2`. The middle
coefficient of each is held without its 1. -/
def widen (s : Nat) (p : List (Lc R)) (f : List (Lc R)) : M R (List (Lc R)) := do
  let c ← seq (fun d => times O (d == 1, nth f d) (true, nth p (s - 1)) []) [0, 1, 2]
  let x ← seq (fun e => do
    let hi := nth p (e + s - 1); let lo := nth p (e - 1)
    let top ← mul O (nth f 2) hi
    let bot ← mul O (nth f 0) lo
    let u ← mulAdd O (nth f 1) (add O hi lo) (add O hi bot)
    let v ← mulAdd O (nth f 1) (add O hi lo) (add O lo top)
    pure [bot, v, u, top]) (List.range' 1 (s - 1))
  pure ((List.range (4 * s - 1)).map fun j =>
    if (j + 1) % s = 0 then (c.getD ((j + 1) / s - 1) (false, [])).2 else nth (x.getD ((j + 1) % s - 1) []) ((j + 1) / s))

/-- The shifts that the lanes use, in the order of first use. -/
def shifts : List Nat := [0, 1, 36, 37, 3, 4, 41, 42, 18, 19, 2, 44, 45, 10, 11, 46, 62, 63, 6, 7, 43, 15, 16, 61, 28, 29,
  55, 56, 25, 26, 21, 22, 57, 27, 20, 39, 40, 8, 9, 14]

/-- The sums over `z` of `eq(a, z + d) eq(b, z)` at these shifts `d`. The sum at 0 is held without its 1. -/
def correlation (a b : List (Lc R)) : M R (Nat → Flagged R) := do
  let f ← seq (fun k => do
    let up ← mulAdd O (nth a k) (nth b k) (nth a k)
    let dn ← mulAdd O (nth a k) (nth b k) (nth b k)
    pure [dn, add O up dn, up]) (List.range 5)
  let l1 ← widen O 2 (f.getD 0 []) (f.getD 1 [])
  let q ← widen O 2 (f.getD 3 []) (f.getD 4 [])
  let lo ← widen O 4 l1 (f.getD 2 [])
  let s := add O (nth a 5) (nth b 5)
  let hi ← seq (fun i => if i % 4 = 0 then do let x ← times O (i == 0, s) (true, nth q 3) []; pure x.2
    else mulAdd O s (add O (nth q ((i + 3) % 8)) (nth q ((i + 7) % 8))) (nth q ((i + 3) % 8))) (List.range 8)
  let first ← seq (fun d => if d % 8 = 0 then pure [] else do
    let x ← times O (false, nth lo (d % 8 - 1)) ((d / 8 + 1) % 8 == 0, nth hi ((d / 8 + 1) % 8)) []; pure x.2) shifts
  let out ← seq (fun x => times O (x.1 % 8 == 0, nth lo (x.1 % 8 + 7)) (x.1 / 8 == 0, nth hi (x.1 / 8)) x.2)
    (shifts.zip first)
  pure fun d => out.getD (shifts.idxOf d) (false, [])

/-- The weights of a lower layer, from the powers `ep` and planes `ey` of the layer above and its own planes `en`. -/
def lowWeights (ep ey r en : List (Lc R)) (c : Nat → Flagged R) : M R (List (Lc R)) := do
  let k ← seq (fun y => mul O (nth ep y) (nth en y)) (List.range 5)
  let k' ← seq (fun y => times O (false, nth ep y) (true, add O (nth r 8) (nth en 4)) []) (List.range 5)
  let p ← seq (fun i => let l := i / 5 % 5 + 5 * (i % 5)
    times O (false, nth ey (pi l / 5)) (c ((rho.getD l 0 + i / 25) % 64)) []) (List.range 50)
  let at' (d x y : Nat) := (p.getD (25 * d + 5 * x + y) (false, [])).2
  seq (fun x => dot O (k ++ k'.map (·.2)) ((List.range 5).map (at' 0 x) ++
    (List.range 5).map fun y => add O (at' 0 ((x + 1) % 5) y) (at' 1 ((x + 4) % 5) y))) (List.range 5)

/-- A loop over the bits of `n`, lowest first. It starts at the lowest set bit. -/
def byBits (start : Nat → Lc R) (set clear : Nat → Lc R → M R (Lc R)) (n len : Nat) : M R (Option (Lc R)) :=
  turns (fun v k => match v with
    | none => pure (if n.testBit k then some (start k) else none)
    | some p => do
      let x ← (if n.testBit k then set k p else clear k p)
      pure (some x)) (List.range len) none

/-- The coordinates of a layer's point on the half of the permutation, on the bank and on the unit. -/
def onJ (y : Kind) (r : List (Lc R)) : Lc R := nth r (9 + (y.lu - 3))
@[inherit_doc onJ] def onB (y : Kind) (r : List (Lc R)) (i : Nat) : Lc R := nth r (9 + (y.lu - 2 + i))
@[inherit_doc onJ] def onU (y : Kind) (r : List (Lc R)) (i : Nat) : Lc R :=
  nth r (9 + if i < 3 then y.lu - 2 + y.lf + i else i - 3)

/-- The weights of the top layer. -/
def topWeights (y : Kind) (a : Lc R) (r ey : List (Lc R)) : M R (List (Lc R)) := do
  let b := onB y r
  let cls ← byBits (fun k => Iop.Fidelity.compl O (b k)) (fun k p => mulAdd O (b k) p (Iop.Fidelity.compl O (b k)))
    (fun k p => mul O (Iop.Fidelity.compl O (b k)) p) y.nb y.lf
  let m ← seq (fun s => do
    let t ← mulAdd O (cls.getD []) (sum O ((ey.take 5).drop (4 - s))) (sum O ((ey.take 5).drop (2 - s)))
    mul O (onJ y r) t) [0, 1]
  let ap ← extend (fun x => mul O x a) [a] 3
  let w ← seq (fun k => mulAdd O (nth ap k) (nth m (min k 1)) (nth ap k)) (List.range 4)
  pure (Iop.Fidelity.compl O (nth m 0) :: w)

/-- The claim after the five values `b`. -/
def closed (claim : Lc R) (w b ep : List (Lc R)) : M R (Lc R) := do
  let chi ← seq (fun x => mulAdd O (nth b ((x + 1) % 5)) (nth b ((x + 2) % 5)) (add O (nth b x) (nth b ((x + 2) % 5))))
    (List.range 5)
  dotAdd O (w ++ ep) (chi ++ b) claim

/-- What a layer hands on: its claim, the powers of its last coin, its planes and its point. -/
structure Layer (R : Type) where
  claim : Lc R
  (ep ey r : List (Lc R))

/-- The five values, the powers of the coin after them, and the planes. -/
def ending (r : List (Lc R)) (n : Nat) : T R (List (Lc R) × List (Lc R) × List (Lc R)) := do
  let b ← readEs O 5
  let e ← chal O
  lift do
    let ep ← extend (fun x => mul O x e) [e] 4
    let ey ← planes O r n
    pure (b, ep, ey)

/-- The degree of round `k` of the top layer. -/
def degree (lu lf k : Nat) : Nat := if (6 ≤ k ∧ k < 9) ∨ (9 + (lu - 3) ≤ k ∧ k < 9 + (lu - 2 + lf)) then 3 else 2

/-- The coefficients of the words that the top layer carries: 25 for the lanes and 24 for the AND slots. -/
def carried (w ep ey : List (Lc R)) : M R (List (Lc R) × List (Lc R)) := scope O do
  let cc ← seq (fun l => mul O (nth w (l % 5)) (nth ey (l / 5))) (List.range 25)
  let k := [add O (add O (nth w 1) (nth w 4)) (nth ep 1), add O (add O (nth w 0) (nth w 2)) (nth ep 2), nth w 0]
  let t ← seq (fun i => if 16 ≤ i ∧ i % 8 < 5 then pure (nth cc (5 * (i % 8))) else mul O (nth k (i / 8)) (nth ey (i % 8)))
    (List.range 24)
  pure (cc, t)

/-- The rounds of the top layer, at the squares of `e`. -/
def topRounds (y : Kind) (e : Lc R) : T R ((Lc R × List (Lc R)) × Lc R) :=
  eachFoldT O (List.range (9 + (y.lu + 1 + y.lf))) (([], []), e) fun s k => do
    let d ← eqRound O (degree y.lu y.lf k) s.2 s.1.1
    let e ← lift (Iop.Fidelity.sq O s.2)
    pure ((d.1, s.1.2 ++ [d.2]), e)

def top (y : Kind) : T R (Layer R × List (Lc R) × List (Lc R)) := do
  let p ← chals O 2
  let o ← topRounds O y (nth p 1)
  let x ← ending O o.1.2 8
  lift do
    let w ← topWeights O y (nth p 0) o.1.2 x.2.2
    let claim ← closed O o.1.1 w x.1 x.2.1
    let c ← carried O w x.2.1 x.2.2
    pure (⟨claim, x.2.1, x.2.2, o.1.2⟩, c)

/-- A lower layer. It also gives the factor on older words and the coefficient of its own constant. -/
def lower (y : Kind) (s : Layer R) : T R (Layer R × Lc R × Lc R) := do
  let o ← rounds O (fun k => if k < 9 then cubic O else eqRound O 2 (nth s.r k)) s.claim (9 + (y.lu + 1 + y.lf))
  let x ← ending O o.2 5
  lift do
    let c ← correlation O s.r o.2
    let w ← lowWeights O s.ep s.ey o.2 x.2.2 c
    let k ← times O (false, nth x.2.2 0) (c 0) []
    let rw ← mul O (nth x.2.2 0) (nth w 0)
    let claim ← closed O o.1 w x.1 x.2.1
    pure (⟨claim, x.2.1, x.2.2, o.2⟩, k.2, rw)

/-- The form below the layers: the last layer, its 25 weights, the top layer's coefficients, and for each layer from 0
up the coefficient of its constant and the factor on its words. -/
structure Bottom (R : Type) where
  last : Layer R
  (gam cc ands own scale : List (Lc R))

def layers (y : Kind) : T R (Bottom R) := do
  lift (flush O)
  let t ← top O y
  let s ← eachFoldT O (List.range 5) (t.1, ([] : List (Lc R)), [nth t.2.1 0]) fun s _ => do
    let x ← lower O y s.1
    pure (x.1, x.2.1 :: s.2.1, x.2.2 :: s.2.2)
  lift do
    let gam ← seq (fun l => mul O (nth s.1.ep (l % 5)) (nth s.1.ey (l / 5))) (List.range 25)
    let scale ← turns (fun l k => do let x ← mul O (l.getLastD []) k; pure (l ++ [x])) s.2.1.tail [one O, nth s.2.1 0]
    flush O
    pure ⟨s.1, gam, t.2.1, t.2.2, s.2.2, scale⟩

/-! ## The linear check -/

/-- The entries `2^t - 1` of the table of eq at the first six coordinates of `r`, for `t` up to 6. -/
def sparse (r : List (Lc R)) : M R (List (Lc R)) := do
  let x ← turns (fun (x : List (Lc R) × List (Lc R)) k => do
    let p ← mul O (x.1.getLastD []) (nth r k)
    let q ← notMul O (nth r (5 - k)) (x.2.getLastD [])
    pure (x.1 ++ [p], x.2 ++ [q])) [1, 2, 3, 4, 5] ([nth r 0], [Iop.Fidelity.compl O (nth r 5)])
  let mid ← seq (fun t => if t = 5 then notMul O (nth r 5) (nth x.1 4) else mul O (nth x.1 (t - 1)) (nth x.2 (5 - t)))
    [1, 2, 3, 4, 5]
  pure (nth x.2 5 :: mid ++ [nth x.1 5])

/-- The claim with the part that the round constants make. -/
def constants (y : Kind) (f : Bottom R) : M R (Lc R) := do
  let lam ← sparse O f.last.r
  scope O do
    let kap ← seq (fun o => mul O (nth f.own o) (nth f.scale o)) [5, 4, 3, 2, 1, 0]
    let b := onB y f.last.r
    let ge ← byBits b (fun k p => mul O (b k) p) (fun k p => mulAdd O (b k) p (add O (b k) p)) y.nb y.lf
    let s := (ge.map (Iop.Fidelity.compl O)).getD []
    let p ← mul O (onJ y f.last.r) s
    let d ← seq (fun j => dot O kap ([5, 4, 3, 2, 1, 0].map fun o =>
      sum O (((List.range 7).filter fun t => (rc.getD (6 * j + o) 0).testBit (2 ^ t - 1)).map (nth lam)))) [0, 1]
    dotAdd O [add O s p, p] d f.last.claim

/-- For each bit of a bank's number, the three forms from which sums over banks are made. -/
def bankTable (y : Kind) (r c : List (Lc R)) : M R (List (List (Lc R)) × Lc R) :=
  turns (fun (s : List (List (Lc R)) × Lc R) k => do
    let t ← mul O (onB y r k) (nth c (6 + k))
    let n1 := add O (onB y r k) (nth c (6 + k))
    let n0 := add O n1 t
    let g ← (if k = 0 then pure (Iop.Fidelity.compl O n0) else notMul O n0 s.2)
    let full ← (if k = 0 then pure (Iop.Fidelity.compl O n1) else notMul O n1 s.2)
    pure (s.1 ++ [[n0, t, g]], full)) (List.range y.lf) ([], one O)
/-- The sum over the banks below `n`. -/
def banksBelow (t : List (List (Lc R))) (n : Nat) : M R (Lc R) := do
  let e (k i : Nat) := nth (t.getD k []) i
  let v ← byBits (e · 2) (fun k p => mulAdd O (e k 1) p (e k 2)) (fun k p => notMul O (e k 0) p) n t.length
  pure (v.getD [])

/-- The weights of the 25 lanes on the slices, from the shifted sums `c`. -/
def laneSums (order : List Nat) (gam c : List (Lc R)) : M R (List (Lc R)) := do
  let x ← each O order fun i => mul O (nth gam (pi (i / 2))) (nth c ((rho.getD (i / 2) 0 + i % 2) % 64))
  let g (i : Nat) := nth x (order.idxOf i)
  let cx ← seq (fun x => fix O (sum O ((List.range 5).flatMap fun y =>
    [g (2 * ((x + 1) % 5 + 5 * y)), g (2 * ((x + 4) % 5 + 5 * y) + 1)]))) (List.range 5)
  seq (fun l => fix O (add O (g (2 * l)) (nth cx (l % 5)))) (List.range 25)

/-- The products in the order of the table of shifted sums. -/
def order : List Nat := ((List.range 64).flatMap fun e => (List.range 50).filter fun i =>
  (64 - rho.getD (i / 2) 0 - i % 2) % 64 == e)

/-- The last test of the linear check, at the coins `c` of its rounds and the slices `s`. -/
def lastTest (y : Kind) (f : Bottom R) (claim : Lc R) (c s : List (Lc R)) : M R Unit := do
  let col ← eqWires O (c.take 6)
  let t ← bankTable O y f.last.r c
  let r ← correlate O f.last.r s
  let wt ← laneSums O order f.gam r
  let j := onJ y f.last.r
  let lanes (l : List (Nat × Nat)) := dot O (l.map fun x => nth col x.2) (l.map fun x => nth wt x.1)
  let words (cc : List (Lc R)) (l : List (Nat × Nat)) := dot O (l.map fun x => nth cc x.1) (l.map fun x => nth col x.2)
  let s ← banksBelow O t.1 y.nb
  let p ← mul O j s
  let b0 ← lanes ((List.range 16).map (fun l => (l, l)) ++ [(23, 22)])
  let b1 ← lanes ((List.range 25).map fun l => (l, 24 + l))
  let p' ← mul O j s
  let b2 ← lanes ([17, 18, 19, 20, 21, 22, 24].map fun l => (l, l - 1))
  let k0 ← words f.cc ((List.range 25).map fun l => (l, 24 + l))
  let k1 ← words f.cc ((List.range 7).map fun l => (l, 49 + l))
  let k2 ← words f.cc ((List.range' 17 8).map fun l => (l, 39 + l))
  let s' ← banksBelow O t.1 (y.nb + y.na)
  let q ← mul O j (add O s s')
  let k3 ← words f.ands ((List.range 24).map fun i => (i, i))
  let a ← mul O (nth r 0) (nth f.scale 5)
  let b ← dot O [add O s p, p, p', add O (add O s s') q] [k0, k1, k2, k3]
  assertDot O [add O s p, p, add O s p', a] [b0, b1, b2, b] claim
  flush O

/-- The linear check. It gives a point and 64 slices. -/
def lincheck (y : Kind) (f : Bottom R) : T R (List (Lc R) × List (Lc R)) := do
  let claim ← lift (constants O y f)
  let o ← rounds O (fun _ => column O) claim (6 + y.lf)
  let s ← readList O 64
  lift (lastTest O y f o.1 o.2 s)
  pure ((List.range y.lu).map (onU y f.last.r) ++ o.2, s)

/-! ## Rows and statement -/

/-- One coin and its squares, `n` in all. -/
def powerPoint (n : Nat) : T R (List (Lc R)) := do
  let t ← chal O
  lift (extend (Iop.Fidelity.sq O) [t] (n - 1))

/-- One round on the rows, at coordinate `k`. The state holds the claim and the coins, lowest coordinate first. -/
def rowRound (tau : List (Lc R)) (s : Lc R × List (Lc R)) (k : Nat) : T R (Lc R × List (Lc R)) :=
  if 5 ≤ k then do
    let c ← readEs O 2
    let r ← chal O
    lift do
      let x ← mul O (Iop.Fidelity.compl O r) (nth c 1)
      let next ← hintE O
      assertGroup O [r, add O r (nth tau k)] [x, nth c 0] (add O next s.1)
      pure (next, r :: s.2)
  else do
    let c ← readEs O 3
    let r ← chal O
    lift do
      let h ← mul O r (nth c 2)
      let h ← mul O r (add O h (nth c 1))
      let h ← mul O r (sum O [h, s.1, nth c 1, nth c 2])
      pure (add O h (nth c 0), r :: s.2)

/-- The test after the rounds on rows. -/
def rowTest (tau x v : List (Lc R)) (claim : Lc R) : M R Unit := do
  let ab ← mul O (nth v 0) (nth v 1)
  let er ← prod O ((List.range 4).map fun k => eq1 O (nth tau k) (nth x k))
  let a ← mul O (Iop.Fidelity.compl O (nth x 4)) er
  let a ← mul O (Iop.Fidelity.compl O (nth tau 4)) a
  let b ← mul O (nth tau 4) (nth x 4)
  assertMul (add O a b) (add O ab (nth v 2)) claim

/-- The weighted sum of the statement's words. -/
def stmtSum (words tau : List (Lc R)) : M R (Lc R) := do
  let h ← mul O (nth tau 0) (nth tau 2)
  let wt := [Iop.Fidelity.compl O (nth tau 2), add O (nth tau 0) h, nth tau 2, h]
  let v ← each O (chunks 16 words.length words) fun ws => do
    let a ← seq (join O) (chunks 4 ws.length ws)
    dot O a (wt.take a.length)
  let v ← turns (fun v t => each O (List.range ((v.length + 1) / 2)) fun i => lerp O (nth v (2 * i)) (nth v (2 * i + 1)) t)
    (tau.drop 3) v
  need (v.length == 1)
  pure (nth v 0)

/-- The logical point of a physical one. -/
def logical (y : Kind) (p : List (Lc R)) : List (Lc R) := (p.drop y.lu).take 6 ++ p.take y.lu ++ p.drop (y.lu + 6)

/-- The statement's weight at the logical point `p`. -/
def stmtWeight (y : Kind) (tau p : List (Lc R)) : M R (Lc R) := do
  let e ← eqTab O (p.take 3)
  let g ← mul O (joined O (e.drop 4)) (nth tau 0)
  prod O (add O (joined O (e.take 4)) g :: (List.range' 3 (y.sl - 3)).map (fun k => eq1 O (nth tau (k - 1)) (nth p k)) ++
    (List.range' y.sl (y.mu - y.sl)).map fun k =>
      if (2 ^ y.mu - y.cut - 2 ^ y.sl).testBit k then nth p k else Iop.Fidelity.compl O (nth p k))

/-- The weight of the ring switch at the point `p`. -/
def ringWeight (rho ch p : List (Lc R)) : M R (Lc R) := scope O do
  let tab ← each O (p.zip rho) fun x => do
    let f ← fix O (sum O [one O, x.1, x.2])
    let d ← notMul O x.2 x.2
    pure (f, d)
  let split (f : List (Lc R)) : M R (Hx R) := do let p ← prod O f.dropLast; pure (.prod p (f.getLastD []))
  let x0 ← split (tab.map (·.1))
  let all ← eachFold O (List.range 63) (tab.map (·.1), [x0]) fun s _ => do
    let f ← each O (s.1.zip (tab.map (·.2))) fun x => sqrtHint O (add O x.1 x.2)
    let x ← split f
    pure (f, s.2 ++ [x])
  horner O 32 ch fun i => all.2.getD i (.lin [])

/-- What the rounds before the opening leave: the claim, and the points and coins that its weight reads. -/
structure Front (R : Type) where
  claim : Lc R
  (rho ch rx rs tau m : List (Lc R))

def front (y : Kind) (words : List (Lc R)) : T R (Front R) := do
  let f ← layers O y
  let o ← lincheck O y f
  let ch ← chals O 2
  let bits ← lift (scope O (rsTarget O 32 y.unfrob ch o.2))
  let tau ← powerPoint O (y.mi + 5)
  let x ← eachFoldT O (List.range (y.mi + 5)).reverse ([], []) (rowRound O tau)
  let v ← readEs O 3
  lift (rowTest O tau x.2 v x.1)
  let rs ← chals O 2
  let rows ← lift (do
    let lo ← lerp O (nth v 0) (nth v 1) (nth rs 0)
    let hi ← lerp O (nth v 2) [] (nth rs 0)
    lerp O lo hi (nth rs 1))
  let ts ← powerPoint O (y.sl - 1)
  let m ← chals O 2
  lift do
    let sv ← stmtSum O words ts
    let a ← mul O (nth m 0) rows
    let b ← mul O (nth m 1) sv
    pure ⟨sum O [bits, a, b], o.1, ch, x.2, rs, ts, m⟩

/-! ## The opening -/

/-- The queries of a level on `n` variables, with rows of `wd` words under the cap with these words. -/
def querySet (tag : Lc R) (l : Level) (n wd : Nat) (words : Bool) (cap : List (Lc R)) : QuerySet R :=
  ⟨tag, 1, 2, n, n + l.rate, l.cap, List.replicate (n + l.rate - l.cap) 1, families l.queries, words,
    [⟨wd, capOrder (digestsOf (2 ^ l.cap) cap), 0, none⟩]⟩

/-- The checks of one level's queries. They give the last table's value times their sum. -/
def queried (salt : Nat → Lc R) (basis : List Nat) (s : QuerySet R) (c lo q : List (Lc R)) (gv ig : Lc R)
    (d : Drawn R) : M R (Lc R × List (Qv R)) := do
  let u ← oneSet O salt ⟨⟨0, 0, 0, 0, []⟩, ⟨0, 0, 0, 0, []⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0, 0, 0, 0, 0, basis, fun _ => []⟩
    s false ig c lo q d
  let x ← mul O gv u.1
  pure (x, u.2)

/-- The weight of the sample outside the code, times `g`. -/
def sample (z g : Lc R) (p : List (Lc R)) (n : Nat) : M R (Lc R) := do
  let zs ← extend (Iop.Fidelity.sq O) [z] (n - 1)
  turns (fun e k => mul O e (eq1 O (nth zs k) (nth p (n - 1 - k)))) (List.range n) g

/-- What the transcript of the opening holds. -/
structure Tape (R : Type) where
  ms : List (Lc R × Lc R × Lc R)
  cap : List (Lc R)
  (z v : Lc R)
  d0 : Drawn R
  fin : List (Lc R)
  d1 : Drawn R
  value : Lc R
/-- All coins of the opening's rounds, the last one first. -/
def Tape.point (t : Tape R) : List (Lc R) := ((t.ms ++ t.d0.ms ++ t.d1.ms).map (·.2.2)).reverse

def tape (y : Kind) : T R (Tape R) := do
  let ms ← eachT O (List.range y.a.k) fun _ => readRound O
  let cap ← readDigests O (2 ^ y.b.cap)
  let z ← chal O
  let v ← readE O
  let d0 ← drawn O y.a.grind y.a.queries y.b.k
  let fin ← readList O (2 ^ (y.mu - y.a.k - y.b.k))
  let d1 ← drawn O y.b.grind y.b.queries (y.mu - y.a.k - y.b.k)
  let value ← readE O
  pure ⟨ms, cap, z, v, d0, fin, d1, value⟩

/-- The weight of the claim before the opening, with the sent value of the matrices. -/
def weight (y : Kind) (f : Front R) (p : List (Lc R)) (value : Lc R) : M R (Lc R) := do
  let fw ← ringWeight O f.rho f.ch p
  let s ← stmtWeight O y f.tau (logical y p)
  let s ← mul O (nth f.m 1) s
  let v ← mul O (nth f.m 0) value
  pure (sum O [fw, v, s])

/-- All rows after the transcript. It gives what the queries of both levels hand on. -/
def closing (salt : Nat → Lc R) (y : Kind) (tag : Lc R) (cap : List (Lc R)) (f : Front R) (t : Tape R) :
    M R (List (Qv R) × List (Qv R)) := do
  let p := t.point; let n0 := y.mu - y.a.k; let n1 := n0 - y.b.k
  let w ← weight O y f p t.value
  let los ← each O [n0, n1, 0] fun n => eqFirst O ((p.drop n).take 4) 16
  let gv ← scope O (foldListWith O t.fin (p.take n1) (los.getD 2 []))
  let ig ← inv O gv
  let q ← each O (p.take n0) fun x => do let i ← inv O x; pure (Iop.Fidelity.compl O i)
  let u0 ← queried O salt y.basis (querySet tag y.a n0 ((2 ^ y.mu - y.cut) / 2 ^ n0) true cap) (p.drop n0)
    (los.getD 0 []) q gv ig t.d0
  let x ← mul O u0.1 t.d0.gamma
  let e ← sample O t.z t.d0.gamma p n0
  let a0 ← mul O (add O x t.v) t.d0.gamma
  let u1 ← queried O salt y.basis (querySet tag y.b n1 (4 * 2 ^ y.b.k) false t.cap) ((p.take n0).drop n1)
    (los.getD 1 []) q gv ig t.d1
  let a1 ← mul O u1.1 t.d1.gamma
  let h ← Opening.claims O t.ms f.claim []
  let h ← Opening.claims O t.d0.ms h a0
  let h ← Opening.claims O t.d1.ms h a1
  assertMul (add O w e) gv h
  pure (u0.2, u1.2)

/-! ## The verifier -/

/-- The words of the statement from place 2 on. Words 23 to 31 are zero. -/
def statement (len : Nat) : T R (List (Lc R)) := do
  let w ← eachT O (List.range ((len + 15) / 16)) fun n => do
    let x ← seqT (fun i => if 23 ≤ i ∧ i < 32 then do absorb O []; pure [] else readK O)
      (List.range' (max (16 * n) 2) (min len (16 * n + 16) - max (16 * n) 2))
    if 16 * n + 16 ≤ len then boundary O
    pure x
  pure w.flatten

/-- What the verifier leaves: the statement's words and the fresh claim, and what steers no row: the bit of the table
number, the word after the statement, both caps, the opened rows and the transcript's state before the last `squeeze`. -/
structure Out (R : Type) where
  stmt : List (Lc R)
  fresh : Claim R
  (code extra : Lc R)
  (cap cap' : List (Lc R))
  opened : List (Opn R)
  last : Tr R

/-- The verifier on its transcript. -/
def body (salt : Nat → Lc R) (y : Kind) (code level : Lc R) : T R (Out R) := do
  absorb O code
  absorb O level
  let w ← statement O y.len
  let extra ← readK O
  let cap ← readDigests O (2 ^ y.a.cap)
  let f ← front O y (one O :: level :: w)
  let t ← tape O y
  let qs ← lift (closing O salt y level cap f t)
  let last ← fun t => pure (t, t)
  let _ ← squeeze O 7
  pure ⟨one O :: level :: w, (resize (logical y t.point) y.MU ++ resize f.rx y.M ++ f.rs ++ [code, [], [], []], t.value),
    code, extra, cap, t.cap, qs.1.map (·.opn 0 0) ++ qs.2.map (·.opn 0 1), last⟩

/-- The verifier of one middle proof, under the salt of the circuit. -/
def core (salt : Nat → Lc R) (y : Kind) : M R (Out R) := do
  let code ← hintK O
  assertBits O [code]
  let level ← hintK O
  assertMasked O level (2 ^ 64 - 2 ^ 16 + 1) 1
  let r ← body O salt y code level (new O salt level)
  pure r.1

/-! ## The fold with a round for each coordinate -/

/-- The coordinates in the order of their rounds. -/
def foldOrder (S : Stack) : List Nat := Fold.down 0 S.mu ++ Fold.down S.mu (S.mu + S.m) ++ Fold.down (S.mu + S.m) (Fold.vars S)

/-- The fold on its transcript. -/
def foldBody (S : Stack) (key : List (Lc R)) (claims : List (Claim R)) : T R Unit := do
  let a := Fold.vars S
  absorb O (const O claims.length)
  let _ ← seqT (absorb O) key
  boundary O
  let lists ← seqT (fun c => do
    let got ← seqT (fun xs => do lift (flush O); Fold.piece O xs) (chunks 4 (a + 1) (Fold.asList c))
    pure got.flatten) claims
  lift (flush O)
  let g ← chal O
  let t ← lift (Fold.powers O g (lists.map fun l => l.getD a []))
  let x ← Fold.rounds O a t
  let v ← readE O
  boundary O
  lift do
    Fold.tieAcc O ((Fold.down 0 a).map (fun k => (((foldOrder S).zip x.2).lookup k).getD []) ++ [v])
    let ws ← seq (Fold.eqOf O (List.range a)) lists
    flush O
    let w ← Fold.powers O g ws
    assertMul w (Fold.accAt O a) x.1

/-- The fold of claims into the accumulator of the circuit's statement. It gives the transcript's last state. -/
def foldAll (S : Stack) (level : Lc R) (key : List (Lc R)) (claims : List (Claim R)) : M R (Tr R) := do
  need (!claims.isEmpty && claims.all fun c => c.1.length == Fold.vars S)
  need (decide (claims.length < 2 ^ 16))
  needK O [level]
  scope O (do
    let r ← foldBody O S key claims (new O (salt O) (add O level (one O)))
    pure r.2)

end Aggregate.Tree.Core

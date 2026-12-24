import Refine.Aggregate.Statement.Packed.Coder
import Refine.Aggregate.Statement.Packed.Lists

/-! # The decoder of the packed lists -/

namespace Refine.Aggregate.Packed.Dec
open Aggregate.Iop.Fidelity (Q)
open Aggregate.Iop.Fidelity.Tie (Limbs valQ)
def kmulN (x y : Nat) : Nat := (Aggregate.Iop.Fidelity.kmul x.toUInt64 y.toUInt64).toNat
def limbsOf (p : Q) : Limbs := (p.a.toNat, p.b.toNat, p.c.toNat, p.d.toNat)
def mulL (a b : Limbs) : Limbs := limbsOf (valQ a * valQ b)
def mulK (a : Limbs) (k : Nat) : Limbs := limbsOf ((valQ a).k k.toUInt64)
/-- The value with x at limb l and zero elsewhere. -/
def atLimb (l x : Nat) : Limbs :=
  (if l = 0 then x else 0, if l = 1 then x else 0, if l = 2 then x else 0, if l = 3 then x else 0)
def frobInv (x a : Nat) : Nat := iter (fun _ y => kmulN y y) ((64 - a) % 64) 0 x
def eliminate (pivots : Array (Nat × Nat)) (v p : Nat) : Nat × Nat :=
  iter (fun k t => if t.1 / 2 ^ (63 - k) % 2 = 1 then
      (t.1 ^^^ (pivots.getD (63 - k) (0, 0)).1, t.2 ^^^ (pivots.getD (63 - k) (0, 0)).2) else t) 64 0 (v, p)
/-- The place of the top bit of v, from place k down. -/
def topBit (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if v / 2 ^ (k + 1) = 0 then topBit v k else k + 1
def pivotStep (j : Nat) (pivots : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let r := eliminate pivots (kmulN (2 ^ j) (2 ^ j) ^^^ 2 ^ j) (2 ^ j)
  pivots.setIfInBounds (topBit r.1 63) r
def pivots : Array (Nat × Nat) := iter pivotStep 63 1 (Array.replicate 64 (0, 0))
def cantorStep (pv : Array (Nat × Nat)) (i : Nat) (b : Array Nat) : Array Nat :=
  b.setIfInBounds i (eliminate pv (b.getD (i - 1) 0) 0).2
def cantor : Array Nat := iter (cantorStep pivots) 63 1 (Array.replicate 64 1)
def readType (s : Cd) : (Nat × Nat × Nat) × Cd :=
  let a := v 0 s
  let b := v 0 a.2
  let c := v 0 b.2
  ((a.1, b.1, c.1), c.2)
def readK (ct : Array Nat) (s : Cd) : Nat × Cd :=
  let f := v 1 s
  let x := v 2 f.2
  (if f.1 = 0 then x.1 else if f.1 = 1 then 2 ^ x.1 else if f.1 = 2 then ct.getD x.1 0
    else frobInv (2 ^ (x.1 / 64)) (x.1 % 64), x.2)
def readLimb (kv : Array Nat) (s : Cd) : Nat × Cd :=
  let r := v 5 s
  (if r.1 = 0 then 0 else kv.getD (r.1 - 1) 0, r.2)
def readLimbs (kv : Array Nat) (s : Cd) : Limbs × Cd :=
  let a := readLimb kv s
  let b := readLimb kv a.2
  let c := readLimb kv b.2
  let d := readLimb kv c.2
  ((a.1, b.1, c.1, d.1), d.2)
def readCoef (kv : Array Nat) (s : Cd) : Limbs × Cd :=
  let l := v 4 s
  if l.1 < 4 then
    let i := v 5 l.2
    (atLimb l.1 (kv.getD i.1 0), i.2)
  else readLimbs kv l.2
def coefAt (coefs : Array Limbs) (i : Nat) : Limbs :=
  if i = 0 then (1, 0, 0, 0) else coefs.getD (i - 1) (0, 0, 0, 0)
abbrev Pattern := Array (Nat × Limbs)
def spread (items : Pattern) (c : Nat) (k : Limbs) : Pattern :=
  iter (fun l t => t.push (c + l, mulL k (atLimb l 1))) 4 0 items
def generated (items : Pattern) (c l a z n : Nat) : Pattern :=
  iter (fun j t => t.push (c + j, mulK (atLimb l 1) (frobInv (2 ^ (z + j)) a))) n 0 items
def readItem (coefs : Array Limbs) (_ : Nat) (t : Pattern × Cd) : Pattern × Cd :=
  let ⟨items, s⟩ := t
  let r := v 7 s
  let pay := r.1 / 256
  if r.1 / 64 % 4 = 0 then (items.push (r.1 % 64, coefAt coefs pay), r.2)
  else if r.1 / 64 % 4 = 1 then (spread items (r.1 % 64) (coefAt coefs pay), r.2)
  else
    let n := v 8 r.2
    (generated items (r.1 % 64) (pay % 4) (pay / 4 % 64) (pay / 256) n.1, n.2)
def readPattern (coefs : Array Limbs) (s : Cd) : Pattern × Cd :=
  let n := v 6 s
  iter (readItem coefs) n.1 0 (#[], n.2)
/-- Keys of words, in the order of their words from the first on. -/
def sortKeys (a : Array (List Nat)) : Array (List Nat) := (a.toList.mergeSort fun x y => decide (x ≤ y)).toArray
def following (last : Option Nat) (ch : Nat) : Nat :=
  match last with
  | none => ch
  | some k => k + ch
def progStep (pat step : Nat) (sstep : Int) (j : Nat) (t : Array (List Nat) × Nat × Int) :
    Array (List Nat) × Nat × Int :=
  let ⟨rows, k, s⟩ := t
  let k := if 0 < j then k + step else k
  let s := if 0 < j then s + sstep else s
  (rows.push [k, pat, s.toNat], k, s)
/-- One row or one progression. It gives the rows, the last key and the state. -/
def readRow (rows : Array (List Nat)) (key : Option Nat) (s : Cd) : Array (List Nat) × Nat × Cd :=
  let op := v 11 s
  if op.1 % 2 = 0 then
    let k := following key (op.1 / 2)
    let pat := v 12 op.2
    let shift := v 13 pat.2
    (rows.push [k, pat.1, shift.1], k, shift.2)
  else
    let ch := v 11 op.2
    let pat := v 12 ch.2
    let shift := v 13 pat.2
    let step := v 14 shift.2
    let sstep := z 15 step.2
    let r := iter (progStep pat.1 step.1 sstep.1) (op.1 / 2) 0 (rows, following key ch.1, shift.1)
    (r.1, r.2.1, sstep.2)
/-- Rows until there are n. Each step that the code accepts appends a row at least, so n steps serve on the bytes that it decodes. -/
def rowsTo (n : Nat) : Nat → Array (List Nat) → Option Nat → Cd → Array (List Nat) × Cd
  | 0, rows, _, s => (rows, s)
  | f + 1, rows, key, s =>
    if rows.size < n then
      let r := readRow rows key s
      rowsTo n f r.1 (some r.2.1) r.2.2
    else (rows, s)
def readRows (s : Cd) : Array (List Nat) × Cd :=
  let n := v 10 s
  rowsTo n.1 n.1 #[] none n.2
/-- One more number of a rising list, on channel ch. -/
def risingStep (ch : Nat) (_ : Nat) (t : Array Nat × Option Nat × Cd) : Array Nat × Option Nat × Cd :=
  let ⟨a, last, s⟩ := t
  let r := v ch s
  (a.push (following last r.1), some (following last r.1), r.2)
/-- A count on channel c, then that many rising numbers on channel ch. -/
def readRising (c ch : Nat) (s : Cd) : Array Nat × Cd :=
  let n := v c s
  let r := iter (risingStep ch) n.1 0 (#[], none, n.2)
  (r.1, r.2.2)
def keepStep (base : Array (List Nat)) (drop : Array Nat) (i : Nat) (t : Array (List Nat) × Nat) :
    Array (List Nat) × Nat :=
  let ⟨rows, d⟩ := t
  if d < drop.size ∧ drop.getD d 0 = i then (rows, d + 1) else (rows.push (base.getD i []), d)
def keep (rows base : Array (List Nat)) (drop : Array Nat) : Array (List Nat) :=
  (iter (keepStep base drop) base.size 0 (rows, 0)).1
abbrev Rows := Nat × Array (List Nat)
def readTemplate (earlier : Array Rows) (s : Cd) : Rows × Cd :=
  let h := v 9 s
  if h.1 % 2 = 0 then
    let r := readRows h.2
    ((h.1 / 2, r.1), r.2)
  else
    let base := earlier.getD (earlier.size - h.1 / 2) (0, #[])
    let drop := readRising 16 17 h.2
    let r := readRows drop.2
    ((base.1, sortKeys (keep r.1 base.2 drop.1)), r.2)
def templateStep (_ : Nat) (t : Array Rows × Cd) : Array Rows × Cd :=
  let ⟨a, s⟩ := t
  let r := readTemplate a s
  (a.push r.1, r.2)
def readTemplates (s : Cd) : Array Rows × Cd :=
  let n := v 3 s
  iter templateStep n.1 0 (#[], n.2)
def placeRow (out : Array (List Nat)) (pat : Pattern) (pos shift : Nat) : Array (List Nat) :=
  iter (fun i t => let x := pat.getD i (0, (0, 0, 0, 0))
    t.push [pos + shift + x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]) pat.size 0 out
def placeRows (t : Rows) (pats : Array Pattern) : Array (List Nat) :=
  iter (fun i out => let r := t.2.getD i []
    placeRow out (pats.getD (r.getD 1 0) #[]) (4096 * (r.getD 0 0 % 4) + 64 * (r.getD 0 0 / 4)) (r.getD 2 0))
    t.2.size 0 #[]
def entryOf (w : List Nat) : REntry :=
  ⟨w.getD 0 0 / 4096 % 256, w.getD 0 0 / 64 % 64, w.getD 0 0 % 64, (w.getD 1 0, w.getD 2 0, w.getD 3 0, w.getD 4 0)⟩
def built (pats : Array Pattern) (t : Rows) : Nat × List REntry :=
  (t.1, (sortKeys (placeRows t pats)).toList.map entryOf)
abbrev Record := Int × Int × Int
def toFront (l : List Record) (x : Record) (i : Nat) : List Record := x :: (l.eraseIdx i).take 15
def newRecord (ch : Nat) (signed : Bool) (s : Cd) : Record × Cd :=
  let a := z (ch + 1) s
  let b := z (ch + 2) a.2
  if signed then
    let c := z (ch + 3) b.2
    ((a.1, b.1, c.1), c.2)
  else
    let c := v (ch + 3) b.2
    ((a.1, b.1, c.1), c.2)
/-- The record, the list after the move and the state. -/
def mtf (l : List Record) (ch : Nat) (signed : Bool) (s : Cd) : Record × List Record × Cd :=
  let i := v ch s
  let x := if i.1 = 16 then newRecord ch signed i.2 else (l.getD i.1 (0, 0, 0), i.2)
  (x.1, toFront l x.1 i.1, x.2)
/-- What the walk carries from one run to the next, apart from the keys. -/
structure Walk where
  (near far : List Record)
  (r0 off : Int)
def readStart (w : Walk) (before : Array Record) (k : Nat) (s : Cd) : Record × Walk × Cd :=
  if k < before.size then
    let q := before.getD k (0, 0, 0)
    let x := mtf w.near 24 true s
    ((q.1 + x.1.1, q.2.1 + x.1.2.1, q.2.2 + x.1.2.2), { w with near := x.2.1 }, x.2.2)
  else
    let x := mtf w.far 28 false s
    ((w.r0 + x.1.1, w.r0 + x.1.1 + (w.off + x.1.2.1), x.1.2.2), { w with far := x.2.1 }, x.2.2)
def readStrides (kind : Nat) (s : Cd) : (Nat × Nat) × Cd :=
  if kind = 0 then ((0, 0), s) else if kind = 1 then ((1, 1), s) else if kind = 2 then ((1, 0), s)
  else if kind = 3 then ((0, 1), s) else
    let a := v 32 s
    let b := v 32 a.2
    ((a.1, b.1), b.2)
def readRunCoef (coefs : Array Limbs) (given : Bool) (s : Cd) : Limbs × Cd :=
  if given then
    let i := v 33 s
    (coefAt coefs i.1, i.2)
  else ((1, 0, 0, 0), s)
/-- A run as a key of type 0 and template 0, with its start. -/
def readRun (coefs : Array Limbs) (w : Walk) (before : Array Record) (k : Nat) (s : Cd) :
    (List Nat × Record) × Walk × Cd :=
  let h := v 23 s
  let a := readStart w before k h.2
  let b := readStrides (h.1 % 8) a.2.2
  let e := readRunCoef coefs (decide (8 ≤ h.1)) b.2
  (([0, 0, a.1.1.toNat, b.1.1, a.1.2.1.toNat, b.1.2, a.1.2.2.toNat, e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2], a.1),
    { a.2.1 with r0 := a.1.1, off := a.1.2.1 - a.1.1 }, e.2)
def forTypes (keys : Array (List Nat)) (set : Array Nat) (key : List Nat) : Array (List Nat) :=
  iter (fun i t => t.push (key.set 0 (set.getD i 0))) set.size 0 keys
/-- The keys, the walk and the state. -/
abbrev St := Array (List Nat) × Walk × Cd
def runStep (coefs : Array Limbs) (set : Array Nat) (before : Array Record) (tpl k : Nat)
    (t : Array Record × St) : Array Record × St :=
  let ⟨block, keys, w, s⟩ := t
  let r := readRun coefs w before k s
  (block.push r.1.2, forTypes keys set (r.1.1.set 1 tpl), r.2.1, r.2.2)
def readBlock (sets : Array (Array Nat)) (coefs : Array Limbs) (tpl _i : Nat) (t : Array Record × St) :
    Array Record × St :=
  let ⟨before, keys, w, s⟩ := t
  let si := v 21 s
  let n := v 22 si.2
  iter (runStep coefs (sets.getD si.1 #[]) before tpl) n.1 0 (#[], keys, w, n.2)
def readBlocks (sets : Array (Array Nat)) (coefs : Array Limbs) (tpl : Nat) (t : St) : St :=
  let ⟨keys, w, s⟩ := t
  let n := v 20 s
  (iter (readBlock sets coefs tpl) n.1 0 (#[], keys, w, n.2)).2
def readTerms (nt : Nat) (sets : Array (Array Nat)) (coefs : Array Limbs) (s : Cd) : St :=
  iter (fun j t => readBlocks sets coefs (j % 2 ^ 32) t) nt 0 (#[], ⟨[], [], 0, 0⟩, s)
def termOf (w : List Nat) : RTerm :=
  ⟨w.getD 0 0 % 2 ^ 32, w.getD 1 0 % 2 ^ 32, w.getD 2 0, w.getD 3 0, w.getD 4 0, w.getD 5 0, w.getD 6 0,
    (w.getD 7 0, w.getD 8 0, w.getD 9 0, w.getD 10 0)⟩
def decodeFrom (s : Cd) : RList :=
  let mu := v 0 s
  let m := v 0 mu.2
  let lty := v 0 m.2
  let types := counted 0 readType lty.2
  let kv := counted 3 (readK cantor) types.2
  let coefs := counted 3 (readCoef kv.1) kv.2
  let pats := counted 3 (readPattern coefs.1) coefs.2
  let trows := readTemplates pats.2
  let sets := counted 18 (readRising 18 19) trows.2
  let keys := readTerms trows.1.size sets.1 coefs.1 sets.2
  ⟨mu.1, m.1, lty.1, types.1.toList, trows.1.toList.map (built pats.1), (sortKeys keys.1).toList.map termOf⟩
end Refine.Aggregate.Packed.Dec
/-- The list that the packed bytes stand for. -/
def Refine.Aggregate.Packed.dec (b : List UInt8) : RList :=
  Dec.decodeFrom (Dec.coded (b.map UInt8.toNat).toArray)

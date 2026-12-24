import NistP.Vartime.PlanSpec
/-!
# The words of the recoder

The expressions computed in one turn of the loops of the recoder, and the invariants of these loops.
Nothing here is part of a statement on code.
-/
namespace NistP.Vartime.Recode
open Isa

def FAR : W := 0x7fffffffffffffff

/-- A step with its position in the top bits, as the lists hold it. -/
def keyed (s : PosStep) : W :=
  .ofNat 64 (s.pos * 2 ^ 48 + 2 ^ 40 + s.table * 2 ^ 32 + s.neg.toNat * 2 ^ 24 + s.index * 2 ^ 16)

/-- The word of the step again. -/
def unkey (w : W) : W := w >>> 48 ||| w &&& 0x3ffff0000

def Fits (s : PosStep) : Prop := s.pos < 2 ^ 15 ∧ s.table < 4 ∧ s.index < 256

/-- All steps fit their fields, and their words rise. -/
def Ordered (l : List PosStep) : Prop := (∀ s ∈ l, Fits s) ∧ l.Pairwise fun a b => (keyed a).toNat < (keyed b).toNat

/-- The words of `l` from place `o + 1` on, behind a zero. -/
def Begun (m : ℕ → W) (o : ℕ) (l : List PosStep) : Prop := m o = 0 ∧ ∀ i < l.length, m (o + 1 + i) = keyed (l.getD i default)

/-- The same, closed by `FAR`. -/
def Listed (m : ℕ → W) (o : ℕ) (l : List PosStep) : Prop := Begun m o l ∧ m (o + 1 + l.length) = FAR

/-! ## Windows of one row -/

/-- Where the position stops. -/
def stop (c : SlotParams) : ℕ := 64 * c.W + 16

/-- Word `j` of twice the number in row `t`. -/
def doubled (c : SlotParams) (k : ℕ → W) (t j : ℕ) : W :=
  if j = 0 then k (t * c.stride) <<< 1 else if j < c.W + 2 then k (t * c.stride + j - 1) >>> 63 ||| k (t * c.stride + j) <<< 1 else 0

/-- The bits from place `p` on, out of the word that holds this place and the next one. -/
def fetch (lo hi p : W) : W := lo >>> (p.toNat % 64) ||| (hi <<< 1) <<< ((~~~p).toNat % 64)
def changes (v : W) : W := (v ^^^ v >>> 1) &&& 0x7fffffff
def lowest (v : W) : W := Op.tzcnt.eval v 0 0
def maskOf (w : W) : W := (((1 : W) <<< ((w - 2).toNat % 64)) - 1) <<< 16
def tagOf (signs : W) (t : ℕ) : W := ((signs >>> t) &&& 1) <<< 24 ||| .ofNat 64 (t * 2 ^ 32) ||| 0x10000000000
def element (p z v w msk tag : W) : W :=
  let u := v >>> (z.toNat % 64)
  let minus := mask ((u >>> (w.toNat % 64)).getLsbD 0)
  (p + z) <<< 48 ||| (u <<< 14 ^^^ minus) &&& msk ||| (minus &&& 0x1000000 ^^^ tag)
def skip (c : SlotParams) (p : W) : W := if p.toNat < stop c - 31 then p + 31 else .ofNat 64 (stop c)

/-- The steps of row `t`. -/
def rowSteps (c : SlotParams) (k : ℕ → W) (widths signs : W) (t : ℕ) : List PosStep :=
  boothSteps (widthOf widths t).toNat t (signs.getLsbD t) 0 (2 * wordsValue k c.W (t * c.stride))

/-- What `Suits` says of a row that is used. -/
def RowSuits (c : SlotParams) (k : ℕ → W) (widths : W) (t : ℕ) : Prop :=
  t < 4 ∧ wordsValue k (c.W + 2) (t * c.stride) < 2 ^ c.bits ∧ 5 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 10

/-- After `i` turns: the position `p`, the count `n`, and the steps `done` that were written. -/
structure Row (c : SlotParams) (k : ℕ → W) (widths signs : W) (t i : ℕ) (p n : W) (done : List PosStep) : Prop where
  le : p.toNat ≤ stop c
  far : min (5 * i) (stop c) ≤ p.toNat
  count : n.toNat = 1 + done.length
  rest : rowSteps c k widths signs t = done ++
    boothSteps (widthOf widths t).toNat t (signs.getLsbD t) p.toNat (2 * wordsValue k c.W (t * c.stride) / 2 ^ p.toNat)

/-- The bits at the position `p` of row `t`. -/
def bitsAt (c : SlotParams) (k : ℕ → W) (t : ℕ) (p : W) : W := fetch (doubled c k t (p.toNat / 64)) (doubled c k t (p.toNat / 64 + 1)) p

/-! ## Two lists merged from both ends -/

/-- After `n` turns; `S` is the merged list, and the second list begins at `room`. -/
structure Ends (A B S : List PosStep) (room n : ℕ) (i j k l : W) : Prop where
  front : ∃ a b, a + b = n ∧ a ≤ A.length ∧ b ≤ B.length ∧ i.toNat = 1 + a ∧ j.toNat = room + 1 + b ∧
    (A.drop a ++ B.drop b).Perm (S.drop n)
  back : ∃ a b, a + b + n = S.length ∧ a ≤ A.length ∧ b ≤ B.length ∧ k.toNat = a ∧ l.toNat = room + b ∧
    (A.take a ++ B.take b).Perm (S.take (a + b))

/-- The steps in the order of their words. -/
def sorted (l : List PosStep) : List PosStep := l.mergeSort fun a b => (keyed a).toNat ≤ (keyed b).toNat

end NistP.Vartime.Recode

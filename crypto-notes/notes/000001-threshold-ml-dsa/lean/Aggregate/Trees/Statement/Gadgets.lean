import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Circuit.Statement.Fidelity.Outer
open Aggregate.Iop.Fidelity

/-!
# The rules of the tree's circuits, as programs that record their rows

A wrap turns one inner proof into a middle statement, a join adds the tuples of two middle statements, and the outer
circuit unites the signers of one, two or four. The verifiers of the children and the fold of claims are parameters.
This file imports no library, so that a driver can run it on machine words.
-/

namespace Aggregate.Tree.Rec
open Aggregate.Iop.Fidelity

/-! ## Places in a statement -/

/-- A size class has `2^lc` indices in shards of `2^ln`. -/
structure Size where (lc ln : Nat)
/-- The height of the tree over the shards, and the words of a bitmap. -/
def Size.height (c : Size) : Nat := c.lc - c.ln
@[inherit_doc Size.height] def Size.words (c : Size) : Nat := 2 ^ c.lc / 64
/-- The places of the message, and of the bitmap, the two counts and the digest sum of tuple `r`. -/
def Size.message (c : Size) : Nat := 216 + c.words
@[inherit_doc Size.message] def Size.bitmap (c : Size) (r : Bool) : Nat := if r then 216 + c.words + 3989 else 216
@[inherit_doc Size.message] def Size.proofs (c : Size) (r : Bool) : Nat :=
  if r then 216 + 2 * c.words + 3989 else 216 + c.words + 27
@[inherit_doc Size.message] def Size.signers (c : Size) (r : Bool) : Nat := c.proofs r + 1
@[inherit_doc Size.message] def Size.sum (c : Size) (r : Bool) : Nat := c.proofs r + 2
/-- In the outer statement, the places of the middle system's key and of the bound on levels. -/
def Size.lowerKey (c : Size) : Nat := c.message + 27
@[inherit_doc Size.lowerKey] def Size.bound (c : Size) : Nat := c.message + 34

/-- A digest sum has 172 columns: 64 of 18 words, and 64 and 44 of 26 words. Word `e` of a column holds bit `e` of 64 integers. -/
def height (j : Nat) : Nat := if j < 64 then 18 else 26
@[inherit_doc height]
def spot (j e : Nat) : Nat := if j < 64 then 64 * e + j else if j < 128 then 1152 + 64 * e + (j - 64) else 2816 + 44 * e + (j - 128)

variable {R : Type} [Add R] [Mul R] (O : Ops R) {α β : Type}

/-! ## Gadgets -/

/-- Word `i` of the circuit's own statement, and the row that ties it to a form. -/
def mine (i : Nat) : Lc R := var O (stmt i)
@[inherit_doc mine] def claim (i : Nat) (v : Lc R) : M R Unit := eqK O (mine O i) v

/-- Adds 64 pairs of integers at once, one AND for each bit. The last word holds the carries out. -/
def ripple : List (Lc R × Lc R) → Lc R → M R (List (Lc R))
  | [], carry => pure [carry]
  | x :: l, carry => do
    let w ← andWires O (add O x.1 carry) (add O x.2 carry)
    let r ← ripple l (add O (add O w.2.2 w.1) x.1)
    pure (add O w.1 x.2 :: r)

/-- The integers with the bits `low`, plus `weight` times the bit `top`. -/
def weighted (low : List (Lc R)) (top : Lc R) (weight : Nat) : M R (List (Lc R)) :=
  ripple O (low.zipIdx.map fun x => (x.1, if weight.testBit x.2 then top else [])) []

/-- The sum of two words as integers, with no carry out. -/
def plus (x y : Lc R) : M R (Lc R) := do
  let out ← hintK O
  let into := scale O out (O.ck 2)
  assertMasked O out (2 ^ 63) 0
  let both ← Iop.Fidelity.and O (add O x into) (add O y into)
  eqK O both (add O out into)
  pure (add O (add O x y) into)

def atMost (low high : Lc R) : M R Unit := do
  let gap ← hintK O
  let s ← plus O low gap
  eqK O s high

/-- `a < b` for odd numbers below 2^16. -/
def below (a b : Lc R) : M R Unit := do
  let d ← hintK O
  let out ← hintK O
  let into := add O (scale O out (O.ck 2)) (one O)
  assertMasked O a (2 ^ 64 - 2 ^ 16 + 1) 1
  assertMasked O b (2 ^ 64 - 2 ^ 16 + 1) 1
  assertMasked O d (2 ^ 64 - 2 ^ 16) 0
  assertMasked O out (2 ^ 64 - 2 ^ 16) 0
  let maj ← Iop.Fidelity.and O (add O a into) (add O d into)
  eqK O maj (add O out into)
  eqK O (add O (add O a d) into) b

/-- The level is odd and lies from 65 to 127. -/
def middleLevel (a : Lc R) : M R Unit := assertMasked O a (2 ^ 64 - 1 - 0x3e) 65

/-! ## The wrap -/

/-- The word that shifts by `q - p` places: a power of X, or the inverse of one. -/
def shiftBy (q p : Nat) : Nat :=
  if p ≤ q then 2 ^ (q - p) else [1, 0x800000000000000d, 0xc00000000000000b, 0xe000000000000008].getD (p - q) 0

/-- Gathers one plane of 64 coefficients from four words. -/
def plane (clear : List (Lc R)) (start column e : Nat) : M R (Lc R) := do
  let parts ← seq (fun q => do
    let kept ← Iop.Fidelity.and O (clear.getD (start + 16 * (e / 4) + 4 * column + q) []) (const O (0x1111111111111111 * 2 ^ (e % 4)))
    pure (scale O kept (O.ck (shiftBy q (e % 4))))) (List.range 4)
  pure (sum O parts)

/-- The columns of a digest sum from the words of one digest, each with its number. -/
def columns (clear : List (Lc R)) : M R (List (Nat × List (Lc R))) := do
  let a ← each O (List.range 64) fun j => do
    let x ← seq (plane O clear (128 * (j / 4)) (j % 4)) (List.range 32)
    let y₁ ← weighted O (x.take 11) (x.getD 11 []) 2046
    let y₂ ← weighted O ((x.drop 12).take 19) (x.getD 31 []) 523895
    pure [(j, y₁), (64 + j, y₂)]
  let b ← each O (List.range 44) fun j => do
    let x ← seq (plane O clear (2048 + 80 * (j / 4)) (j % 4)) (List.range 20)
    let y ← weighted O (x.take 19) (x.getD 19 []) 523895
    pure (128 + j, y)
  pure (a.flatten ++ b)

/-- What a wrap holds of its inner proof: the descriptor, the digits and nodes of the path, the bitmap, and what the
verifier leaves. -/
structure Wrapped (R β : Type) where
  (hashed digits bits : List (Lc R))
  kids : List (List (Lc R))
  left : Left R β

/-- The rows on tuples, from the digits, the bitmap, the digest words and the inner proof's count. -/
def wrapRules (c : Size) (digits bits clear : List (Lc R)) (count : Lc R) : M R Unit := do
  let _ ← each O (List.range (2 ^ c.height)) fun u => do
    let v ← placed O digits bits u
    seq (fun x => claim O (c.bitmap false + u * bits.length + x.2) x.1) v.zipIdx
  let cols ← columns O clear
  let _ ← each O cols fun x =>
    seq (fun e => claim O (c.sum false + spot x.1 e) (x.2.getD e [])) (List.range (height x.1))
  claim O (c.proofs false) (one O)
  let all ← plus O (mine O (c.signers false)) (const O 16)
  eqK O all count
  atMost O (one O) (mine O (c.signers false))
  let _ ← each O (chunks 4 (c.words + 3962) (List.range' (c.bitmap true) (c.words + 3962))) fun l =>
    seq (fun i => claim O i []) l

/-- The wrap. `pre` and `coms` give the descriptor's constants and its count of free words. -/
def wrapCircuit (c : Size) (pre : List Nat) (coms : Nat) (verify : (lanes com bits : List (Lc R)) → M R (Left R β))
    (clear : Left R β → List (Lc R)) (count : Left R β → Lc R) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (Wrapped R β × α) := do
  claim O 1 (const O 65)
  let h ← hashIn O (salt O) 0x1d (pre.map (fun x => some (const O x)) ++ List.replicate coms none)
  let ds ← seq (fun _ => hintK O) (List.range c.height)
  assertBits O ds
  let t ← climb O (salt O) ds h.2
  let _ ← seq (fun i => claim O (9 + i) (t.2 i)) (List.range 7)
  let bits ← seq (fun _ => hintK O) (List.range (c.words / 2 ^ c.height))
  let o ← verify ((List.range 27).map fun i => mine O (c.message + i)) (h.1.drop pre.length) bits
  wrapRules O c ds bits (clear o) (count o)
  let a ← fold (const O 65) ((List.range 7).map fun i => mine O (2 + i)) o.claims
  flush O
  pure (⟨h.1, ds, bits, t.1, o⟩, a)

/-! ## The join and the outer circuit -/

/-- What the verifier of a middle proof leaves: the words of its statement and its fresh claim. -/
structure Child (R β : Type) where
  stmt : List (Lc R)
  fresh : Claim R
  rest : β

/-- The claims that a parent folds for a child: the accumulated one, then the fresh one. -/
def Child.claims (x : Child R β) : List (Claim R) :=
  let el (i : Nat) := joinAt O O.y (((x.stmt.drop (32 + 4 * i)).take 4).map some) 0 []
  [((List.range 45).reverse.map el, el 45), x.fresh]

/-- The `n` own words from `dst` on are those of each child from `src` on. -/
def copied (src dst n : Nat) (first : List (Lc R)) (others : List (List (Lc R))) : M R Unit := do
  let _ ← each O (List.range n) fun j => do
    claim O (dst + j) (first.getD (src + j) [])
    seq (fun y => eqK O (first.getD (src + j) []) (y.getD (src + j) [])) others
/-- Each child has the own salt. -/
def sameSalt (xs : List (List (Lc R))) : M R Unit := do
  let _ ← each O xs fun x => seq (fun i => eqK O (x.getD (16 + i) []) (mine O (16 + i))) (List.range 7)

/-- Two words, exchanged if `sw` is 1. -/
def ordered (sw y₀ y₁ : Lc R) : M R (Bool → Lc R) := do
  let moved ← mulKK O sw (add O y₀ y₁)
  pure fun r => add O (if r then y₁ else y₀) moved

/-- The sums of one kind of count, with its cap. -/
def counts (sw : Lc R) (x y : List (Lc R)) (place : Bool → Nat) (most : Nat) : M R Unit := do
  let z ← ordered O sw (y.getD (place false) []) (y.getD (place true) [])
  let _ ← seq (fun r => do
    let s ← plus O (x.getD (place r) []) (z r)
    atMost O s (const O most)
    claim O (place r) s) [false, true]

/-- The sum of two columns of `n` words, with no carry out. -/
def exact (n : Nat) (l : List (Lc R × Lc R)) : M R (List (Lc R)) := do
  let t ← ripple O l []
  eqK O (t.getD n []) []
  pure t

/-- Column `j` of both digest sums of a join. -/
def column (c : Size) (sw : Lc R) (x y : List (Lc R)) (j : Nat) : M R (Nat × List (Bool × List (Lc R))) := do
  let z ← seq (fun e => ordered O sw (y.getD (c.sum false + spot j e) []) (y.getD (c.sum true + spot j e) []))
    (List.range (height j))
  let sum (r : Bool) := exact O (height j) (z.zipIdx.map fun w => (x.getD (c.sum r + spot j w.2) [], w.1 r))
  let s₀ ← sum false
  let s₁ ← sum true
  pure (j, [(false, s₀), (true, s₁)])

/-- The rules of a join on its children's statements. It gives the word that orders the second child's tuples. -/
def joinRules (c : Size) (x y : List (Lc R)) : M R (Lc R) := do
  middleLevel O (mine O 1)
  let _ ← seq (fun k => do middleLevel O (k.getD 1 []); below O (k.getD 1 []) (mine O 1)) [x, y]
  copied O 2 2 14 x [y]
  sameSalt O [x, y]
  copied O c.message c.message 27 x [y]
  let sw ← hintK O
  assertBits O [sw]
  let _ ← each O (List.range c.words) fun j => do
    let z ← ordered O sw (y.getD (c.bitmap false + j) []) (y.getD (c.bitmap true + j) [])
    seq (fun r => do
      let both ← Iop.Fidelity.and O (x.getD (c.bitmap r + j) []) (z r)
      eqK O both []
      claim O (c.bitmap r + j) (add O (x.getD (c.bitmap r + j) []) (z r))) [false, true]
  counts O sw x y c.proofs 64
  counts O sw x y c.signers 6048
  let sums ← each O (List.range 172) (column O c sw x y)
  let _ ← each O sums fun s => seq (fun t =>
    seq (fun e => claim O (c.sum t.1 + spot s.1 e) (t.2.getD e [])) (List.range (height s.1))) s.2
  pure sw

/-- The join. -/
def joinCircuit (c : Size) (core : Nat → M R (Child R β)) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (List (Child R β) × Lc R × α) := do
  let kids ← each O [0, 1] core
  let x := (kids.map (·.stmt)).getD 0 []
  let sw ← joinRules O c x ((kids.map (·.stmt)).getD 1 [])
  let a ← fold (mine O 1) ((x.drop 2).take 7) (kids.flatMap (Child.claims O))
  flush O
  pure (kids, sw, a)

/-- The rules of the outer circuit on its children's statements. -/
def outerRules (c : Size) (x : List (Lc R)) (ys : List (List (Lc R))) : M R Unit := do
  let _ ← each O (x :: ys) fun k => do
    middleLevel O (k.getD 1 [])
    below O (k.getD 1 []) (add O (mine O c.bound) (one O))
  copied O 2 c.lowerKey 7 x ys
  copied O 9 9 7 x ys
  sameSalt O (x :: ys)
  copied O c.message c.message 27 x ys
  let _ ← each O (List.range c.words) fun j => do
    let v ← union O (x.getD (c.bitmap true + j) [] ::
      ys.flatMap fun y => [y.getD (c.bitmap false + j) [], y.getD (c.bitmap true + j) []]) (x.getD (c.bitmap false + j) [])
    claim O (216 + j) v

/-- The outer circuit over `k` children. -/
def outerCircuit (c : Size) (k : Nat) (core : Nat → M R (Child R β)) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (List (Child R β) × α) := do
  claim O 1 (const O 65535)
  let kids ← each O (List.range k) core
  let x := (kids.map (·.stmt)).headD []
  outerRules O c x (kids.map (·.stmt)).tail
  let a ← fold (const O 65535) ((List.range 7).map (fun i => mine O (2 + i)) ++ (x.drop 2).take 7)
    (kids.flatMap (Child.claims O))
  flush O
  pure (kids, a)

end Aggregate.Tree.Rec

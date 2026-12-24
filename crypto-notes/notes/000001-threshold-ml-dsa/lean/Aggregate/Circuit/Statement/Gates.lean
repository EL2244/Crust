import Aggregate.Circuit.Proof.Shake.Steps
/-! # The form of the slot circuit and its check

This module defines the form of the slot circuit of section 2 of specs/aggregate-inner-proof.md: terms, word
expressions, units of Keccak rounds and generic rows of two ANDs. It defines the check that the words of one slot
satisfy a circuit of this form, and it does not build the slot circuit itself. A unit's rounds are the round function
`rnd` of FIPS 202. The module also defines the AND words from which generic rows are built, with the packing of a
linear condition e = 0 into the free top bits of AND words. Expressions are not normalised, since only their values
enter the check. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

open Aggregate.Circuit.Rounds.Zerocheck (St lin rnd rcBit)

/-- One term of a word expression. `rot word mask r` stands for the word at index `word` ANDed with `mask`, then rotated
left by `r`. `spread word bit mask` stands for `mask` if bit `bit` of that word is set, and for zero otherwise. -/
inductive Term
  | rot (word : ℕ) (mask : W) (r : ℕ)
  | spread (word : ℕ) (bit : ℕ) (mask : W)

/-- A word expression: an affine function over GF(2) from an instance's words to one word. `terms` holds the terms and
`konst` the constant, and the value is the constant XOR the values of the terms. -/
structure WordExpr where
  terms : List Term
  konst : W

/-- The value of a term on the instance `z`. A `rot` term gives `z j` AND the mask, rotated left by `r`. A `spread` term
gives its mask if the named bit of `z j` is set, and zero otherwise. -/
def Term.eval (z : ℕ → W) : Term → W
  | .rot j m r => (z j &&& m).rotateLeft r
  | .spread j b m => if (z j).getLsbD b then m else 0

/-- The XOR of the values of a list of terms on the instance `z`. The empty list gives zero. -/
def evalTerms (z : ℕ → W) : List Term → W
  | [] => 0
  | t :: l => t.eval z ^^^ evalTerms z l

/-- The value of a word expression on the instance `z`. It is the constant `konst` XOR the values of all terms. -/
def WordExpr.eval (e : WordExpr) (z : ℕ → W) : W := e.konst ^^^ evalTerms z e.terms

/-- The word with all 64 bits set. -/
def ones : W := BitVec.allOnes 64

/-- The word whose `n` lowest bits are set and whose other bits are zero. For `n` at least 64 it is the all-ones word. -/
def low (n : ℕ) : W := if 64 ≤ n then ones else BitVec.ofNat 64 (2 ^ n - 1)

/-- The expression whose value is word `j` of the instance. It is one `rot` term with the full mask and rotation 0. -/
def wd (j : ℕ) : WordExpr := ⟨[.rot j ones 0], 0⟩
/-- The expression with no terms whose value is the constant `c`. -/
def kc (c : W) : WordExpr := ⟨[], c⟩
/-- The expression made of one `spread` term. Its value is the mask `m` if bit `b` of word `j` is set, and zero otherwise. -/
def sp (j b : ℕ) (m : W) : WordExpr := ⟨[.spread j b m], 0⟩

/-- The XOR of two word expressions. It concatenates their terms and XORs their constants, so its value is the XOR of
their values. -/
def WordExpr.xor (a b : WordExpr) : WordExpr := ⟨a.terms ++ b.terms, a.konst ^^^ b.konst⟩

instance : XorOp WordExpr := ⟨WordExpr.xor⟩

instance : Inhabited WordExpr := ⟨kc 0⟩

/-- Restricts a term to the bits of the mask `m`, so that its value becomes the old value AND `m`. A `rot` term ANDs its
mask with `m` rotated right by its rotation, and a `spread` term ANDs its mask with `m`. -/
def Term.mask (m : W) : Term → Term
  | .rot j mk r => .rot j (mk &&& m.rotateRight r) r
  | .spread j b mk => .spread j b (mk &&& m)

/-- Restricts a word expression to the bits of `m`. Each term and the constant are masked, so the value becomes the old
value AND `m`. -/
def WordExpr.mask (e : WordExpr) (m : W) : WordExpr := ⟨e.terms.map (Term.mask m), e.konst &&& m⟩

/-- Rotates the value of a term left by `k`. A `rot` term adds `k` to its rotation modulo 64, and a `spread` term rotates
its mask. -/
def Term.rotl (k : ℕ) : Term → Term
  | .rot j mk r => .rot j mk ((r + k) % 64)
  | .spread j b mk => .spread j b (mk.rotateLeft k)

/-- Rotates the value of a word expression left by `r` mod 64, where the integer `r` may be negative. Each term and the
constant are rotated by the same amount. -/
def WordExpr.rot (e : WordExpr) (r : ℤ) : WordExpr :=
  ⟨e.terms.map (Term.rotl (r % 64).toNat), e.konst.rotateLeft (r % 64).toNat⟩

@[simp] theorem eval_kc (c : W) (z : ℕ → W) : (kc c).eval z = c := by simp [kc, WordExpr.eval, evalTerms]

@[simp] theorem eval_sp (j b : ℕ) (m : W) (z : ℕ → W) :
    (sp j b m).eval z = if (z j).getLsbD b then m else 0 := by simp [sp, WordExpr.eval, evalTerms, Term.eval]

theorem getLsbD_rotl (x : W) (r i : ℕ) (hi : i < 64) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + (64 - r % 64)) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  have := Nat.mod_lt r (show 64 > 0 by norm_num)
  by_cases h : i < r % 64
  · simp only [h, ite_true]; congr 1; omega
  · simp only [h, ite_false, hi, decide_true, Bool.true_and]; congr 1; omega

theorem rotl_and (a b : W) (r : ℕ) : (a &&& b).rotateLeft r = a.rotateLeft r &&& b.rotateLeft r := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [getLsbD_rotl _ _ _ hi, BitVec.getLsbD_and]

theorem rotl_xor (a b : W) (r : ℕ) : (a ^^^ b).rotateLeft r = a.rotateLeft r ^^^ b.rotateLeft r := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [getLsbD_rotl _ _ _ hi, BitVec.getLsbD_xor]

theorem rotl_rotr (m : W) (r : ℕ) : (m.rotateRight r).rotateLeft r = m := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_rotl _ _ _ hi, BitVec.getLsbD_rotateRight]
  have := Nat.mod_lt r (show 64 > 0 by norm_num)
  have h2 : (i + (64 - r % 64)) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  by_cases h : (i + (64 - r % 64)) % 64 < 64 - r % 64
  · simp only [h, ite_true]; congr 1; omega
  · simp only [h, ite_false, h2, decide_true, Bool.true_and]; congr 1; omega

theorem rotl_rotl (x : W) (a b : ℕ) : (x.rotateLeft a).rotateLeft b = x.rotateLeft ((a + b) % 64) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_rotl _ _ _ hi, getLsbD_rotl _ _ _ (Nat.mod_lt _ (by norm_num)), getLsbD_rotl _ _ _ hi]
  congr 1; omega

theorem rotl_zero_bv (r : ℕ) : (0#64).rotateLeft r = 0#64 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp [getLsbD_rotl _ _ _ hi]

theorem xor3 (a b c d : W) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    cases d.getLsbD i <;> rfl

theorem evalTerms_append (z : ℕ → W) : ∀ a b : List Term, evalTerms z (a ++ b) = evalTerms z a ^^^ evalTerms z b
  | [], b => by simp [evalTerms]
  | t :: a, b => by simp only [List.cons_append, evalTerms, evalTerms_append z a b, BitVec.xor_assoc]

@[simp] theorem eval_xor (a b : WordExpr) (z : ℕ → W) : (a ^^^ b).eval z = a.eval z ^^^ b.eval z := by
  show (WordExpr.xor a b).eval z = _
  simp only [WordExpr.xor, WordExpr.eval, evalTerms_append, xor3]

theorem rotl_zero_r (x : W) : x.rotateLeft 0 = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_rotl _ _ _ hi]; congr 1; omega

theorem and_ones (x : W) : x &&& ones = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, ones, BitVec.getLsbD_allOnes]; simp [hi]

@[simp] theorem eval_wd (j : ℕ) (z : ℕ → W) : (wd j).eval z = z j := by
  simp [wd, WordExpr.eval, evalTerms, Term.eval, and_ones, rotl_zero_r]

theorem and_xor_right (a b m : W) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> simp

theorem Term.eval_mask (z : ℕ → W) (m : W) (t : Term) : (t.mask m).eval z = t.eval z &&& m := by
  cases t with
  | rot j mk r => simp only [Term.mask, Term.eval]; rw [← BitVec.and_assoc, rotl_and, rotl_rotr]
  | spread j b mk => simp only [Term.mask, Term.eval]; split_ifs <;> simp

theorem Term.eval_rotl (z : ℕ → W) (k : ℕ) (t : Term) : (t.rotl k).eval z = (t.eval z).rotateLeft k := by
  cases t with
  | rot j mk r =>
    simp only [Term.rotl, Term.eval, rotl_rotl]
  | spread j b mk =>
    simp only [Term.rotl, Term.eval]; split_ifs
    · rfl
    · exact (rotl_zero_bv k).symm

theorem evalTerms_mask (z : ℕ → W) (m : W) : ∀ l : List Term,
    evalTerms z (l.map (Term.mask m)) = evalTerms z l &&& m
  | [] => by simp [evalTerms]
  | t :: l => by simp only [List.map_cons, evalTerms, evalTerms_mask z m l, Term.eval_mask, and_xor_right]

theorem evalTerms_rotl (z : ℕ → W) (k : ℕ) : ∀ l : List Term,
    evalTerms z (l.map (Term.rotl k)) = (evalTerms z l).rotateLeft k
  | [] => (rotl_zero_bv k).symm
  | t :: l => by simp only [List.map_cons, evalTerms, evalTerms_rotl z k l, Term.eval_rotl, rotl_xor]

@[simp] theorem eval_mask (e : WordExpr) (m : W) (z : ℕ → W) : (e.mask m).eval z = e.eval z &&& m := by
  simp only [WordExpr.mask, WordExpr.eval, evalTerms_mask, and_xor_right]

@[simp] theorem eval_rot (e : WordExpr) (r : ℤ) (z : ℕ → W) :
    (e.rot r).eval z = (e.eval z).rotateLeft (r % 64).toNat := by
  simp only [WordExpr.rot, WordExpr.eval, evalTerms_rotl, rotl_xor]

/-- A unit of the slot circuit: a run of Keccak rounds. `t0` is the step that holds the output of round 0, and round r
writes its output state at step `t0` + r. `rc` holds one round constant for each round, and `input` holds the 25 input
expressions, lane x + 5 y at index x + 5 y. -/
structure Call where
  t0 : ℕ
  rc : List W
  input : Fin 25 → WordExpr

/-- A generic row of the slot circuit, with six word expressions. It requires `a1` AND `b1` = `c1` and `a2` AND `b2` =
`c2`. -/
structure GenRow where
  a1 : WordExpr
  b1 : WordExpr
  c1 : WordExpr
  a2 : WordExpr
  b2 : WordExpr
  c2 : WordExpr

instance : Inhabited GenRow := ⟨⟨kc 0, kc 0, kc 0, kc 0, kc 0, kc 0⟩⟩

/-- A circuit of the form of the slot circuit. `tl` is the base 2 logarithm of the stride between the lanes of a state,
`units` holds the units and `genRows` holds the generic rows. It does not list the committed words, which do not enter
the check. -/
structure CCirc where
  tl : ℕ
  units : List Call
  genRows : List GenRow

/-- The Keccak state stored at step `t` of the words `z`. Bit `s` of lane x + 5 y is bit `s` of word (x + 5 y) 2^`tl` +
`t`. -/
def state (tl : ℕ) (z : ℕ → W) (t : ℕ) : St := fun x y s => (z ((x + 5 * y) * 2 ^ tl + t)).getLsbD s

/-- The lane index x + 5 y of the lane at column `x` and row `y`, as an element of `Fin 25`. -/
def lane (x y : Fin 5) : Fin 25 := ⟨x + 5 * y, by omega⟩

/-- The input state of a unit on the instance `z`. Lane x + 5 y holds the value of the unit's input expression for that
lane. -/
def Call.inp (u : Call) (z : ℕ → W) : St := fun x y s => ((u.input (lane x y)).eval z).getLsbD s

/-- The state before round `r` of a unit. It is the input state for `r` = 0. Otherwise it is the state stored at step `t0`
+ `r` - 1. -/
def Call.prev (u : Call) (tl : ℕ) (z : ℕ → W) (r : ℕ) : St :=
  if r = 0 then u.inp z else state tl z (u.t0 + r - 1)

/-- Every round of the unit is right on the words `z`. For each `r` below the length of `rc`, the state at step `t0` + `r`
equals the FIPS 202 round `rnd` of the state before round `r`, with the constant at index `r` of `rc`. -/
def Call.Ok (u : Call) (tl : ℕ) (z : ℕ → W) : Prop :=
  ∀ r (h : r < u.rc.length), state tl z (u.t0 + r) = rnd (u.prev tl z r) u.rc[r]

/-- Both ANDs of the generic row hold on the instance `z`. The value of `a1` AND that of `b1` equals that of `c1`, and
likewise for `a2`, `b2` and `c2`. -/
def GenRow.Ok (g : GenRow) (z : ℕ → W) : Prop :=
  g.a1.eval z &&& g.b1.eval z = g.c1.eval z ∧ g.a2.eval z &&& g.b2.eval z = g.c2.eval z

/-- The words `z` satisfy the circuit `c`. Every unit of `c` is right in the sense of `Call.Ok`, with lanes 2^`tl` words
apart. Every generic row of `c` holds in the sense of `GenRow.Ok`. -/
def CCirc.check (c : CCirc) (z : ℕ → W) : Prop :=
  (∀ u ∈ c.units, u.Ok c.tl z) ∧ ∀ g ∈ c.genRows, g.Ok z

/-- An AND word (a, b, c, m) holds three word expressions and a mask word. Its condition `AndW.Ok` says that the value of
a AND the value of b equals the value of c, on all 64 bits. The mask m records which bits are in use and does not
enter the condition. -/
abbrev AndW := WordExpr × WordExpr × WordExpr × W

/-- An AND word `x` holds on the instance `z` if the value of its first expression AND the value of its second equals the
value of its third. The mask in the fourth field plays no part in the test, since `push` has already applied it to the
three expressions. -/
def AndW.Ok (x : AndW) (z : ℕ → W) : Prop := x.1.eval z &&& x.2.1.eval z = x.2.2.1.eval z

/-- Appends to the list `l` the AND word stating `a` AND `b` = `c` on the bits of `m`. It masks each of the three
expressions by `m` and keeps `m` as the word's mask. -/
def push (l : List AndW) (a b c : WordExpr) (m : W) : List AndW := l ++ [(a.mask m, b.mask m, c.mask m, m)]

/-- The number of leading zero bits of the word `m`, that is 64 minus the bit length of its value. For a mask it counts
the free positions at the top of an AND word. -/
def lz (m : W) : ℕ := 64 - Nat.size m.toNat

/-- This step packs part of the condition that bits `at_` to `n` - 1 of `e` are zero into the first AND word whose mask
has at least 15 leading zeros, or into a new empty word if there is none. With `free` the count of these leading
zeros, it XORs the next `len` = min(`free`, `n` - `at_`) bits of `e` into the word's third expression from position 64
- `free` up. It adds these positions to the mask and returns the new list with `at_` + `len`. -/
def linStep (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) : List AndW × ℕ :=
  let l := if l.any (fun x => decide (15 ≤ lz x.2.2.2)) then l else l ++ [(kc 0, kc 0, kc 0, 0)]
  let slot := l.findIdx (fun x => decide (15 ≤ lz x.2.2.2))
  let x := l.getD slot (kc 0, kc 0, kc 0, 0)
  let free := lz x.2.2.2
  let len := min free (n - at_)
  let dst := 64 - free
  (l.set slot (x.1, x.2.1, x.2.2.1 ^^^ (e.mask (low len <<< at_)).rot ((dst : ℤ) - at_),
    x.2.2.2 ||| low len <<< dst), at_ + len)

/-- A step that starts below `n` places at least one bit. -/
theorem linStep_advances (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) (h : at_ < n) : at_ < (linStep e n l at_).2 := by
  have free : ∀ L : List AndW, L.any (fun x => decide (15 ≤ lz x.2.2.2)) = true →
      15 ≤ lz (L.getD (L.findIdx fun x => decide (15 ≤ lz x.2.2.2)) (kc 0, kc 0, kc 0, 0)).2.2.2 := fun L hL => by
    have hK := List.findIdx_lt_length_of_exists (List.any_eq_true.1 hL)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hK, Option.getD_some]
    simpa using List.findIdx_getElem (w := hK)
  simp only [linStep]
  split_ifs with hl
  · have := free l hl; omega
  · have := free (l ++ [(kc 0, kc 0, kc 0, 0)]) (by simp [lz]); omega

/-- Repeats `linStep` while the bit position is below `n`. It returns the resulting list of AND words. -/
def linearAux (e : WordExpr) (n : ℕ) (l : List AndW) (at_ : ℕ) : List AndW :=
  if at_ < n then linearAux e n (linStep e n l at_).1 (linStep e n l at_).2 else l
termination_by n - at_
decreasing_by have := linStep_advances e n l at_ ‹_›; omega

/-- Packs the condition that the low `n` bits of `e` are zero into the list of AND words `l`, starting at bit 0. -/
def linear (l : List AndW) (e : WordExpr) (n : ℕ) : List AndW := linearAux e n l 0

/-- Turns a list of AND words into generic rows, two words to a row and in order. An odd last word gets a row whose second
AND is made of zero constants. -/
def pairUp : List AndW → List GenRow
  | [] => []
  | [x] => [⟨x.1, x.2.1, x.2.2.1, kc 0, kc 0, kc 0⟩]
  | x :: y :: rest => ⟨x.1, x.2.1, x.2.2.1, y.1, y.2.1, y.2.2.1⟩ :: pairUp rest

theorem pairUp_ok (z : ℕ → W) : ∀ l : List AndW, (∀ g ∈ pairUp l, g.Ok z) ↔ ∀ x ∈ l, x.Ok z
  | [] => by simp [pairUp]
  | [x] => by simp [pairUp, GenRow.Ok, AndW.Ok]
  | x :: y :: rest => by
      have ih := pairUp_ok z rest
      simp only [pairUp, List.mem_cons, forall_eq_or_imp] at ih ⊢
      rw [ih]
      simp only [GenRow.Ok, AndW.Ok, and_assoc]

end Aggregate.Circuit.Rounds.Circ

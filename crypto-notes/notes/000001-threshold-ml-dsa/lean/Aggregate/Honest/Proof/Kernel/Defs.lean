import Aggregate.Kernel.Proof.BytesDefs

/-!
# A table against a list, in the kernel: definitions

A table is held by columns: leaf `64 b + c` holds column c of the 64 instances of bank b, one word each. The tests take the
rows of one block of 32, the 64 calls of one bank at once, and the terms of the list one after another. Elements are packed
into numbers below 2^256. This file imports no library.
-/

namespace Aggregate.Honest.Kernel
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "zero_as " T " case_on " n " if_yes " a " if_no " b => @Nat.rec (fun _ => T) a (fun _ _ => b) n
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:10 "cons_as " T " or_else " z " case_on " l " giving " k => @List.rec Nat (fun _ => T) z (fun x r _ => k x r) l
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a
local notation:10 "num " n " giving " k => @Nat.rec (fun _ => Nat) (nat_lit 0) (fun m _ => k m) (Nat.succ n)
local notation:10 "test " n " giving " k => @Nat.rec (fun _ => Bool) false (fun m _ => k m) (Nat.succ n)

/-- The columns, and their count. -/
structure Tab where
  cols : NT
  n : Nat

noncomputable section

/-- f holds at the k numbers from i on, and the exclusive or of f over the numbers below k. -/
def allK (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true) (fun _ ih i => f i and_then (test Nat.succ i giving ih)) k
@[inherit_doc allK]
def sumK (f : Nat → Nat) (k : Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 0) (fun i ih => Nat.xor (num i giving f) ih) k

/-- The product, and the product with a word. -/
def mulK (a b : Nat) : Nat := num a giving fun a => zero_as Nat case_on a if_yes (nat_lit 0) if_no
  num b giving fun b => zero_as Nat case_on b if_yes (nat_lit 0) if_no nmul a b
@[inherit_doc mulK]
def smulK (a w : Nat) : Nat := num w giving fun w => zero_as Nat case_on w if_yes (nat_lit 0) if_no num a giving fun a =>
  bool_as Nat case_on Nat.beq a (nat_lit 1) if_yes w if_no
  bool_as Nat case_on Nat.beq a (nat_lit 18446744073709551616) if_yes Nat.shiftLeft w (nat_lit 64) if_no
  bool_as Nat case_on Nat.beq a (nat_lit 340282366920938463463374607431768211456) if_yes Nat.shiftLeft w (nat_lit 128) if_no
  bool_as Nat case_on Nat.beq a (nat_lit 6277101735386680763835789423207666416102355444464034512896) if_yes Nat.shiftLeft w (nat_lit 192) if_no nmulG a w

/-! ## Rows -/

variable (D : Dat) (T : Tab)

/-- Leaf i, zero from T.n on, and the word of instance n in column c. -/
def colK (i : Nat) : Nat := bool_as Nat case_on Nat.ble T.n i if_yes (nat_lit 0) if_no getK T.cols i
@[inherit_doc colK]
def wordK (n c : Nat) : Nat := num Nat.add (Nat.mul (nat_lit 64) (Nat.div n (nat_lit 64))) c giving fun i =>
  Nat.mod (Nat.shiftRight (colK T i) (Nat.mul (nat_lit 64) (Nat.mod n (nat_lit 64)))) (nat_lit 18446744073709551616)

/-- The k entries in n, times value number c, on the words of the instance base. -/
def entriesK (c base k : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun _ ih n => num Nat.shiftRight n (nat_lit 20) giving fun m =>
    num Nat.land (Nat.shiftRight n (nat_lit 6)) (nat_lit 16383) giving fun v => num Nat.land n (nat_lit 63) giving fun col =>
    Nat.xor (smulK (prodK D nmul c v) (wordK T base col)) (ih m)) k
def rowNum (id : Nat) : Nat := getK D.rows id
/-- The row with the key sh / 16 of the hits l, times the table. -/
def dotK (sh : Nat) (l : List Hit) : Nat :=
  @List.rec Hit (fun _ => Nat) (nat_lit 0) (fun h _ ih => @Hit.rec (fun _ => Nat) (fun m k c =>
    num Nat.land (Nat.shiftRight m sh) (nat_lit 65535) giving fun id => zero_as Nat case_on id if_yes ih if_no
      num rowNum D id giving fun n => Nat.xor (entriesK D T k c (Nat.land n (nat_lit 255)) (Nat.shiftRight n (nat_lit 8))) ih) h) l
def atK (R g r : Nat) : Nat := num Nat.mul (nat_lit 16) r giving fun sh => dotK D T sh (partK D R g)

/-- The block R of 32 rows: sixteen products, one group, and the linear rows. -/
def blockK (R : Nat) : Bool :=
  allK (fun r => Nat.beq (mulK (atK D T R (nat_lit 0) r) (atK D T R (nat_lit 4) r)) (atK D T R (nat_lit 8) r) and_then
    Nat.beq (atK D T R (nat_lit 12) r) (nat_lit 0) and_then Nat.beq (atK D T R (nat_lit 13) r) (nat_lit 0)) (nat_lit 16) (nat_lit 0) and_then
  Nat.beq (sumK (fun r => mulK (atK D T R (nat_lit 1) r) (atK D T R (nat_lit 5) r)) (nat_lit 16)) (sumK (atK D T R (nat_lit 9)) (nat_lit 16))

/-! ## Calls -/

/-- k copies of the word m. -/
def copies (m k : Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 0) (fun _ ih => Nat.add (Nat.mul (nat_lit 18446744073709551616) ih) m) k
def lowMask (r : Nat) : Nat := copies (Nat.pred (Nat.pow (nat_lit 2) r)) (nat_lit 64)
def allMask : Nat := copies (nat_lit 18446744073709551615) (nat_lit 64)
/-- Each of 64 words, rotated by r. -/
def rotK (x r : Nat) : Nat := num r giving fun r =>
  Nat.xor (Nat.land (Nat.shiftLeft x r) (Nat.xor allMask (lowMask r)))
    (Nat.land (Nat.shiftRight x (Nat.sub (nat_lit 64) r)) (lowMask r))
def nth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l
/-- k at the values of f on the n numbers from i on, each worked out. -/
def keepK {α : Type} (z : α) (f : Nat → Nat) (n : Nat) : Nat → (List Nat → α) → α :=
  @Nat.rec (fun _ => Nat → (List Nat → α) → α) (fun _ k => k []) (fun _ ih i k =>
    force_as α or_else z case_on f i giving fun v => force_as α or_else z case_on Nat.succ i giving fun j =>
      ih j fun l => k (v :: l)) n

def offs : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def sources : List Nat := [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21]
def parity (a : List Nat) (x : Nat) : Nat := Nat.xor (nth a x) (Nat.xor (nth a (Nat.add x (nat_lit 5))) (Nat.xor (nth a (Nat.add x (nat_lit 10)))
  (Nat.xor (nth a (Nat.add x (nat_lit 15))) (nth a (Nat.add x (nat_lit 20))))))
def mixed (c : List Nat) (x : Nat) : Nat := Nat.xor (nth c (Nat.mod (Nat.add x (nat_lit 4)) (nat_lit 5)))
  (rotK (nth c (Nat.mod (Nat.add x (nat_lit 1)) (nat_lit 5))) (nat_lit 1))
def moved (a d : List Nat) (l : Nat) : Nat := num nth sources l giving fun s =>
  rotK (Nat.xor (nth a s) (nth d (Nat.mod s (nat_lit 5)))) (nth offs s)
def next (l k : Nat) : Nat := Nat.add (Nat.sub l (Nat.mod l (nat_lit 5))) (Nat.mod (Nat.add l k) (nat_lit 5))
def closed (rc : Nat) (b : List Nat) (l : Nat) : Nat := num nth b (next l (nat_lit 2)) giving fun y =>
  Nat.xor (Nat.xor (nth b l) (Nat.xor (Nat.land (nth b (next l (nat_lit 1))) y) y))
    (zero_as Nat case_on l if_yes copies rc (nat_lit 64) if_no (nat_lit 0))
/-- One round on 64 states, and the rounds with the constants rcs. -/
def roundK (rc : Nat) (a : List Nat) (k : List Nat → Bool) : Bool :=
  keepK false (parity a) (nat_lit 5) (nat_lit 0) fun c => keepK false (mixed c) (nat_lit 5) (nat_lit 0) fun d =>
    keepK false (moved a d) (nat_lit 25) (nat_lit 0) fun b => keepK false (closed rc b) (nat_lit 25) (nat_lit 0) k
@[inherit_doc roundK]
def roundsK (k : List Nat → Bool) (rcs : List Nat) : List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool) k (fun rc _ ih a => roundK rc a ih) rcs

def first : List Nat := [0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
  0x8000000000000080]
def second : List Nat := [0x800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
def laneK (b c : Nat) : Nat := num Nat.add (Nat.mul (nat_lit 64) b) c giving colK T
/-- The 64 calls of bank b, and the products of bits of a bank that holds such products. -/
def bankK (b : Nat) : Bool :=
  keepK false (fun l => bool_as Nat case_on Nat.ble (nat_lit 16) l if_yes
      (bool_as Nat case_on Nat.ble (nat_lit 17) l if_yes laneK T b (Nat.pred l) if_no (nat_lit 0)) if_no laneK T b l) (nat_lit 25) (nat_lit 0)
    (roundsK (fun a => allK (fun l => Nat.beq (nth a l) (laneK T b (Nat.add (nat_lit 24) l))) (nat_lit 25) (nat_lit 0) and_then
      roundsK (fun o => allK (fun l => Nat.beq (nth o l) (laneK T b (Nat.add (nat_lit 49) l))) (nat_lit 7) (nat_lit 0) and_then
        allK (fun l => Nat.beq (nth o l) (laneK T b (Nat.add (nat_lit 39) l))) (nat_lit 8) (nat_lit 17)) second a) first)
@[inherit_doc bankK]
def andsK (b : Nat) : Bool := allK (fun y => Nat.beq (laneK T b (Nat.add (nat_lit 16) y))
  (Nat.land (laneK T b y) (laneK T b (Nat.add (nat_lit 8) y)))) (nat_lit 8) (nat_lit 0)
/-- The k words from the address y on are those of a list, and zero past its end. The 2^sl words below the top are those of st. -/
def fromK (k : Nat) : List Nat → Nat → Bool :=
  @Nat.rec (fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun _ ih l y =>
    Nat.beq (wordK T (Nat.div y (nat_lit 64)) (Nat.mod y (nat_lit 64))) (nth l (nat_lit 0)) and_then
      (test Nat.succ y giving ih (@List.rec Nat (fun _ => List Nat) [] (fun _ r _ => r) l))) k
@[inherit_doc fromK]
def holdsK (st : List Nat) : Bool := fromK T D.stn st D.st0

/-! ## The accumulated claim -/

variable (A : Aux) (P MU M : Nat)

/-- Coordinate k of the point P, and eq on its n coordinates from o on, at i. -/
def ptK (k : Nat) : Nat := Nat.mod (Nat.shiftRight P (Nat.mul (nat_lit 256) k)) (nat_lit 115792089237316195423570985008687907853269984665640564039457584007913129639936)
@[inherit_doc ptK]
def eqK (o n i : Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 1) (fun b ih => num Nat.add o b giving fun k =>
  mulK ih (bool_as Nat case_on Nat.testBit i b if_yes ptK P k if_no Nat.xor (nat_lit 1) (ptK P k))) n
@[inherit_doc ptK]
def wideK (o n i : Nat) : Nat := num Nat.mod i (nat_lit 128) giving fun l => num Nat.shiftRight i (nat_lit 7) giving fun h =>
  num Nat.add o (nat_lit 7) giving fun o' => num Nat.sub n (nat_lit 7) giving fun n' => mulK (eqK P o (nat_lit 7) l) (eqK P o' n' h)
def keyK (rb q : Nat) : Nat := num Nat.add MU M giving fun o => num Nat.div q (nat_lit 64) giving fun s =>
  num Nat.mod q (nat_lit 64) giving fun r => mulK (eqK P o (nat_lit 2) s) (eqK P MU rb r)
/-- The value of the template tp, and of a run. -/
def templateK (tp : Nat) : Nat := num A.rb tp giving fun rb =>
  @List.rec _ (fun _ => Nat) (nat_lit 0) (fun e _ ih => @Prod.rec _ _ (fun _ => Nat) (fun p v =>
    num Nat.div p (nat_lit 64) giving fun q => num Nat.mod p (nat_lit 64) giving fun c =>
      Nat.xor (mulK (mulK (A.val v) (keyK P MU M rb q)) (eqK P (nat_lit 0) (nat_lit 6) c)) ih) e) (A.ents tp)
@[inherit_doc templateK]
def pairsK (rb r0 sr c0 sc len : Nat) : Nat := num Nat.add MU rb giving fun o => num Nat.sub M rb giving fun n =>
  num Nat.sub MU (nat_lit 6) giving fun m => sumK (fun i => num Nat.add r0 (Nat.mul sr i) giving fun r =>
    num Nat.add c0 (Nat.mul sc i) giving fun c => mulK (wideK P o n r) (wideK P (nat_lit 6) m c)) len
def typeK (ty : Nat) : Nat := num Nat.add (Nat.add MU M) (nat_lit 2) giving fun o => eqK P o (nat_lit 4) ty
/-- Adds the value of a term. -/
def termStep : Step := fun a z l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun ty l => cons_as Option (St × List Nat) or_else none case_on l giving fun tp l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun r0 l => cons_as Option (St × List Nat) or_else none case_on l giving fun sr l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun c0 l => cons_as Option (St × List Nat) or_else none case_on l giving fun sc l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun len l => cons_as Option (St × List Nat) or_else none case_on l giving fun coef l =>
  force_as Option (St × List Nat) or_else none case_on Nat.xor a (num typeK P MU M ty giving fun w =>
    zero_as Nat case_on w if_yes (nat_lit 0) if_no num A.rb tp giving fun rb =>
      mulK (mulK (mulK w (A.val coef)) (templateK A P MU M tp)) (pairsK P MU M rb r0 sr c0 sc len)) giving fun a' =>
    some ((a', z), l)

/-- The weight of bit b of word i of a row of messages, and the value at P of the table of messages of one inner
proof, with n equal rows of the words ws. -/
def bitK (i b : Nat) : Nat := num Nat.add MU M giving fun o => num Nat.div b (nat_lit 16) giving fun s =>
  num b % 16 + 16 * (if i < 26 then 1 else 0) + 32 * (if i < 9 then 8 + i else if i < 26 then 23 + i else 2) giving fun x =>
    mulK (typeK P MU M (nat_lit 14)) (mulK (eqK P o (nat_lit 2) s) (wideK P MU M x))
@[inherit_doc bitK]
def messagesK (n : Nat) (ws : List Nat) : Nat := sumK (fun j => num Nat.mul (nat_lit 4) j giving fun y =>
  sumK (fun i => num nth ws i giving fun w => zero_as Nat case_on w if_yes (nat_lit 0) if_no sumK (fun b =>
    bool_as Nat case_on Nat.testBit w b if_yes mulK (bitK P MU M i b) (wideK P (nat_lit 0) MU y) if_no (nat_lit 0)) (nat_lit 64)) (nat_lit 27)) n

end

end Aggregate.Honest.Kernel

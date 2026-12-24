import Isa.IR
/-!
# Claims on vector arithmetic

A `Claim` relates bit fields of the input and output words to integer variables. The first `free` variables are
arbitrary; each entry of `lines` defines the next one. This file defines the meaning of claims, not how they are checked.
-/
namespace PQ.Lanes
open Isa

/-- Bits `lo .. lo+len-1` of a number, read as signed or unsigned. -/
def bits (x lo len : Nat) (signed : Bool) : Int :=
  let v := (x >>> lo) % 2 ^ len
  if signed && decide (2 ^ len ≤ 2 * v) then (v : Int) - (2 ^ len : Nat) else v

/-- A field of word number `word`. -/
structure Field where
  word : Nat
  lo : Nat
  len : Nat
  signed : Bool
  deriving DecidableEq, Repr, Inhabited

def Field.of (f : Field) (x : List W) : Int := bits (x.getD f.word 0).toNat f.lo f.len f.signed

/-- `c + Σ cᵢ · ν vᵢ`. -/
structure Lin where
  c : Int
  terms : List (Int × Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

def sumTerms (ν : Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | t :: r => t.1 * ν t.2 + sumTerms ν r

def Lin.eval (l : Lin) (ν : Nat → Int) : Int := l.c + sumTerms ν l.terms

/-! ## Small functions on integers -/

/-- One step of a small program; its operands are linear forms in the arguments and the earlier steps. -/
inductive Step where
  | lin (a : Lin)
  | div (a : Lin) (d : Nat)                -- rounds down
  | mod (a : Lin) (d : Nat)                -- from 0 to d - 1
  | lt (a b : Lin)                         -- 1 or 0
  | ite (c a b : Lin)                      -- a if c ≠ 0
  | mul (a b : Lin)
  | bit (imm len : Nat) (a b c : Lin)      -- a ternary bitwise function, on the low len bits
  | pick (a : Lin) (table : List Nat)      -- 0 outside the table
  | shr (a b : Lin)
  deriving DecidableEq, Repr, Inhabited

def Step.eval (ν : Nat → Int) : Step → Int
  | .lin a => a.eval ν
  | .div a d => a.eval ν / d
  | .mod a d => a.eval ν % d
  | .lt a b => if a.eval ν < b.eval ν then 1 else 0
  | .ite c a b => if c.eval ν = 0 then b.eval ν else a.eval ν
  | .mul a b => a.eval ν * b.eval ν
  | .bit imm len a b c =>
    (((Op.tern imm).eval (.ofInt 64 (a.eval ν)) (.ofInt 64 (b.eval ν)) (.ofInt 64 (c.eval ν))).toNat % 2 ^ len : Nat)
  | .pick a t => if a.eval ν < 0 then 0 else (t.getD (a.eval ν).toNat 0 : Nat)
  | .shr a b => a.eval ν / 2 ^ (b.eval ν).toNat

/-- The values of the arguments, followed by those of the steps. -/
def runSteps (vs : List Int) : List Step → List Int
  | [] => vs
  | s :: r => runSteps (vs ++ [s.eval (vs.getD · 0)]) r

/-- The value of the last step. -/
def Small.eval (g : List Step) (args : List Int) : Int := (runSteps args g).getLastD 0

/-! ## Claims -/

/-- The definition of a variable. The flags do not change the meaning: `exact` asks the checker to track the
integer and not only its residue, `cut` to forget the definition once the code's value has been matched with it. -/
inductive Line where
  | lin (a : Lin) (exact cut : Bool)
  | mul (a b : Nat)
  | red (a : Nat)                          -- the residue of a modulo q, from 0 to q - 1
  | fn (g : Nat) (args : List Nat)         -- the small function number g
  | any (vs : List Nat)                    -- 0 if all of these are 0, else 1
  deriving DecidableEq, Repr, Inhabited

/-- The `width`-bit fields of `count` consecutive input words lie in `lo .. hi`. -/
structure Words where
  count : Nat
  width : Nat
  signed : Bool
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

inductive Fact where
  | range (f : Field) (lo hi : Int)
  | is (f : Field) (v : Nat)                          -- the field is the variable
  | cong (f : Field) (a : Lin)                        -- modulo q
  | twist (f : Field) (k : Nat) (c : Int) (g : Field) -- f ≡ c · g modulo 2^k
  | same (fs : List (Int × Field)) (a : Lin)          -- Σ cᵢ · fieldᵢ = a
  | zero (f : Field) (vs : List Nat)                  -- the field is 0 exactly if all these variables are
  | within (f : Field) (vs : List (Nat × Int × Int))  -- the field is 0 exactly if each variable lies in its range
  | wraps (f : Field) (k : Nat) (a : Lin)             -- f ≡ a modulo 2^k
  deriving DecidableEq, Repr, Inhabited

structure Claim where
  q : Nat
  free : Nat
  small : List (List Step)
  lines : List Line
  words : List Words      -- for the input words in order; nothing is assumed of later words
  pre : List Fact         -- on the inputs (is, cong, twist)
  post : List Fact        -- on the outputs
  within : List (List (Int × Field) × Int × Int) := []   -- sums of input fields that lie in a range
  deriving Repr, Inhabited

def Line.eval (q : Nat) (small : List (List Step)) (ν : Nat → Int) : Line → Int
  | .lin a _ _ => a.eval ν
  | .mul a b => ν a * ν b
  | .red a => ν a % q
  | .fn g args => Small.eval (small.getD g []) (args.map ν)
  | .any vs => if vs.all (ν · == 0) then 0 else 1

/-- `ν` gives each defined variable its value. -/
def Claim.Defines (C : Claim) (ν : Nat → Int) : Prop :=
  ∀ i l, C.lines[i]? = some l → ν (C.free + i) = l.eval C.q C.small ν

def sumFields (x : List W) : List (Int × Field) → Int
  | [] => 0
  | t :: r => t.1 * t.2.of x + sumFields x r

def Fact.Holds (q : Nat) (ν : Nat → Int) (x : List W) : Fact → Prop
  | .range f lo hi => lo ≤ f.of x ∧ f.of x ≤ hi
  | .is f v => f.of x = ν v
  | .cong f a => (q : Int) ∣ f.of x - a.eval ν
  | .twist f k c g => (2 : Int) ^ k ∣ f.of x - c * g.of x
  | .same fs a => sumFields x fs = a.eval ν
  | .zero f vs => f.of x = 0 ↔ ∀ v ∈ vs, ν v = 0
  | .within f vs => f.of x = 0 ↔ ∀ v ∈ vs, v.2.1 ≤ ν v.1 ∧ ν v.1 ≤ v.2.2
  | .wraps f k a => (2 : Int) ^ k ∣ f.of x - a.eval ν

def InRange (x : List W) : Nat → List Words → Prop
  | _, [] => True
  | i, w :: r => (∀ j t, j < w.count → (t + 1) * w.width ≤ 64 →
      w.lo ≤ Field.of ⟨i + j, t * w.width, w.width, w.signed⟩ x ∧ Field.of ⟨i + j, t * w.width, w.width, w.signed⟩ x ≤ w.hi) ∧
    InRange x (i + w.count) r

def Claim.Pre (C : Claim) (ν : Nat → Int) (x : List W) : Prop :=
  C.Defines ν ∧ InRange x 0 C.words ∧ (∀ p ∈ C.pre, p.Holds C.q ν x) ∧
    ∀ w ∈ C.within, w.2.1 ≤ sumFields x w.1 ∧ sumFields x w.1 ≤ w.2.2

def Claim.Post (C : Claim) (ν : Nat → Int) (y : List W) : Prop := ∀ p ∈ C.post, p.Holds C.q ν y

/-- What the checker proves of a function. -/
def Claim.Met (C : Claim) (f : Fn) : Prop :=
  ∀ F ν x, C.Pre ν x → f.Pre F x ∧ C.Post ν (f.eval F x)

end PQ.Lanes

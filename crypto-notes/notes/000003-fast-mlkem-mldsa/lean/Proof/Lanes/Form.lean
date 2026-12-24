import Proof.Lanes.Claim
/-!
# Linear forms over anchors

An anchor is a bit field of a node, encoded as one number (`key`). A form is an integer linear combination of anchors, divided by a
power of two; each term carries the range of its anchor.
-/
namespace PQ.Lanes
open Isa

def key (n lo len : Nat) (signed : Bool) : Nat :=
  Nat.add (Nat.mul n 16384) (Nat.add (Nat.mul lo 256) (Nat.add (Nat.mul len 2) (bif signed then 1 else 0)))

/-- The value of an anchor, from the values of the nodes. -/
def anchor (σ : Nat → W) (k : Nat) : Int := bits (σ (k / 16384)).toNat (k / 256 % 64) (k / 2 % 128) (k % 2 == 1)

def p2 (s : Nat) : Int := Int.ofNat (Nat.pow 2 s)

def ile : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.ble b a

def ieq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def izero : Int → Bool
  | .ofNat a => Nat.beq a 0
  | _ => false

def ineg : Int → Bool
  | .ofNat _ => false
  | _ => true

def imin (a b : Int) : Int := bif ile a b then a else b
def imax (a b : Int) : Int := bif ile a b then b else a

/-- `2^s` divides the number. -/
def even (a : Int) (s : Nat) : Bool := Nat.beq (Nat.mod a.natAbs (Nat.pow 2 s)) 0

inductive Ts where
  | nil
  | cons (c : Int) (k : Nat) (lo hi : Int) (r : Ts)
  deriving DecidableEq, Repr, Inhabited

def Ts.sum (α : Nat → Int) : Ts → Int
  | .nil => 0
  | .cons c k _ _ r => c * α k + r.sum α

def Ts.Ok (α : Nat → Int) : Ts → Prop
  | .nil => True
  | .cons _ k lo hi r => (lo ≤ α k ∧ α k ≤ hi) ∧ r.Ok α

/-- Merges the list that begins with the given term into another; `ih` does so for its tail `r`. -/
def Ts.merge (c : Int) (k : Nat) (lo hi : Int) (r : Ts) (ih : Ts → Ts) : Ts → Ts
  | .nil => .cons c k lo hi r
  | .cons c' k' lo' hi' r' =>
    bif Nat.beq k k' then (bif izero (c + c') then ih r' else .cons (c + c') k lo hi (ih r'))
    else bif Nat.ble k k' then .cons c k lo hi (ih (.cons c' k' lo' hi' r')) else .cons c' k' lo' hi' (Ts.merge c k lo hi r ih r')

/-- Merges lists in the order of the keys. -/
def Ts.add : Ts → Ts → Ts
  | .nil => fun b => b
  | .cons c k lo hi r => Ts.merge c k lo hi r r.add

def Ts.scale (m : Int) : Ts → Ts
  | .nil => .nil
  | .cons c k lo hi r => .cons (m * c) k lo hi (r.scale m)

def Ts.least : Ts → Int
  | .nil => 0
  | .cons c _ lo hi r => c * (bif ineg c then hi else lo) + r.least

def Ts.most : Ts → Int
  | .nil => 0
  | .cons c _ lo hi r => c * (bif ineg c then lo else hi) + r.most

/-- The terms whose coefficients `2^s` divides, divided by it. -/
def Ts.high (s : Nat) : Ts → Ts
  | .nil => .nil
  | .cons c k lo hi r => bif even c s then .cons (c / p2 s) k lo hi (r.high s) else r.high s

/-- The remaining terms. -/
def Ts.low (s : Nat) : Ts → Ts
  | .nil => .nil
  | .cons c k lo hi r => bif even c s then r.low s else .cons c k lo hi (r.low s)

def Ts.isNil : Ts → Bool
  | .nil => true
  | _ => false

/-- The integer `(c + ts) / 2^s`, which lies in `lo .. hi`. -/
structure Val where
  s : Nat
  c : Int
  ts : Ts
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

structure Val.At (α : Nat → Int) (v : Val) (V : Int) : Prop where
  ok : v.ts.Ok α
  eq : V * 2 ^ v.s = v.c + v.ts.sum α
  lo : v.lo ≤ V
  hi : V ≤ v.hi

def Val.const (c : Int) : Val := ⟨0, c, .nil, c, c⟩
def Val.one (k : Nat) (lo hi : Int) : Val := ⟨0, 0, .cons 1 k lo hi .nil, lo, hi⟩

def Val.add (a b : Val) : Val :=
  bif Nat.beq a.s b.s then ⟨a.s, a.c + b.c, a.ts.add b.ts, a.lo + b.lo, a.hi + b.hi⟩
  else bif Nat.ble a.s b.s then
    ⟨b.s, p2 (b.s - a.s) * a.c + b.c, (a.ts.scale (p2 (b.s - a.s))).add b.ts, a.lo + b.lo, a.hi + b.hi⟩
  else ⟨a.s, a.c + p2 (a.s - b.s) * b.c, a.ts.add (b.ts.scale (p2 (a.s - b.s))), a.lo + b.lo, a.hi + b.hi⟩

def Val.scale (m : Int) (a : Val) : Val :=
  bif izero m then .const 0 else
  bif ineg m then ⟨a.s, m * a.c, a.ts.scale m, m * a.hi, m * a.lo⟩ else ⟨a.s, m * a.c, a.ts.scale m, m * a.lo, m * a.hi⟩

def Val.sub (a b : Val) : Val := a.add (b.scale (-1))

/-- The range that the terms give, and the form in lowest terms if the denominator divides it. -/
def Val.tight (a : Val) : Val :=
  let lo := imax a.lo (-((-(a.c + a.ts.least)) / p2 a.s))
  let hi := imin a.hi ((a.c + a.ts.most) / p2 a.s)
  bif Nat.beq a.s 0 then ⟨0, a.c, a.ts, lo, hi⟩ else
  bif (a.ts.low a.s).isNil then ⟨0, a.c / p2 a.s, a.ts.high a.s, lo, hi⟩ else ⟨a.s, a.c, a.ts, lo, hi⟩

/-- Quotient and remainder by `2^j`, if the terms separate that way. -/
def Val.split (a : Val) (j : Nat) : Option (Val × Val) :=
  let t := Nat.add a.s j
  let l := a.ts.low t
  let h := (a.c + l.least) / p2 t
  let c := a.c - h * p2 t
  bif ile (c + l.most) (p2 t - 1) then
    some (⟨0, h, a.ts.high t, a.lo / p2 j, a.hi / p2 j⟩, ⟨a.s, c, l, -((-(c + l.least)) / p2 a.s), (c + l.most) / p2 a.s⟩)
  else none

/-- The quotient by `2^j`, given the remainder. -/
def Val.over (a : Val) (j : Nat) (l : Val) : Val :=
  let d := a.sub l
  ⟨Nat.add d.s j, d.c, d.ts, a.lo / p2 j, a.hi / p2 j⟩

/-- The integer that a value denotes. -/
def Val.val (α : Nat → Int) (v : Val) : Int := (v.c + v.ts.sum α) / 2 ^ v.s

/-- The value lies in a range. -/
structure Cond where
  v : Val
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

/-- `P` holds exactly if all conditions do. -/
def Iff' (α : Nat → Int) (P : Prop) (cs : List Cond) : Prop :=
  (∀ c ∈ cs, c.v.At α (c.v.val α)) ∧ (P ↔ ∀ c ∈ cs, c.lo ≤ c.v.val α ∧ c.v.val α ≤ c.hi)

/-- What the first pass establishes about anchors. -/
inductive Found where
  | val (k : Nat) (v : Val)                  -- the anchor is this value
  | mul (k : Nat) (a b : Val)                -- the product of these
  | fn (k m : Nat) (c d : Int) (g : Nat) (args : List (Val × Nat))   -- c + d · (a small function of these values, each modulo its number), modulo m (0: exactly)
  | res (k m : Nat) (v : Val)                -- this value modulo m
  | zero (k : Nat) (cs : List Cond)          -- 0 exactly if all conditions hold
  | one (k : Nat) (cs : List Cond)           -- 1 if all conditions hold, else 0
  | twist (k : Nat) (j : Nat) (c : Int) (k' : Nat)   -- ≡ c · k' modulo 2^j
  | low (k : Nat) (j : Nat) (v : Val)        -- ≡ this value modulo 2^j
  deriving DecidableEq, Repr, Inhabited

def Args (α : Nat → Int) : List (Val × Nat) → List Int → Prop
  | [], [] => True
  | a :: r, x :: xs => (∃ V, a.1.At α V ∧ x = if a.2 = 0 then V else V % a.2) ∧ Args α r xs
  | _, _ => False

def Found.Holds (small : List (List Step)) (α : Nat → Int) : Found → Prop
  | .val k v => v.At α (α k)
  | .mul k a b => ∃ A B, a.At α A ∧ b.At α B ∧ α k = A * B
  | .fn k m c d g args => ∃ xs, Args α args xs ∧ (m : Int) ∣ α k - (c + d * Small.eval (small.getD g []) xs)
  | .res k m v => ∃ V, v.At α V ∧ (m : Int) ∣ α k - V
  | .zero k cs => Iff' α (α k = 0) cs
  | .one k cs => (α k = 0 ∨ α k = 1) ∧ Iff' α (α k = 1) cs
  | .twist k j c k' => (2 : Int) ^ j ∣ α k - c * α k'
  | .low k j v => ∃ V, v.At α V ∧ (2 : Int) ^ j ∣ α k - V

end PQ.Lanes

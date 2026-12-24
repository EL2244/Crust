import NistP.Edge.Sym.Rel
/-! # The form of the statements on word code -/
namespace NistP.GoSmall.Words
open Isa NistP.Edge NistP.Edge.Sym

/-- Each object consists of whole elements and belongs to a parameter; each parameter has its object. -/
def formed (u : Sum) : Bool := shaped u && u.params.all fun | .arr i _ w => u.objs[i]?.any (·.out || !w) | .word => true | .num _ => false

/-- A call of `u.name` on objects of the sizes `u.objs` ends if the arguments `x` meet `Q`, and writes the objects marked and nothing else.
One object may be given for several parameters.  An object that is written overlaps no other, but with `u.over` it may overlap those that are only read.
`x` lists, in the order of the parameters, the integers and the elements of the objects that are read (one word each); `R` relates it to the
elements that are written, followed by the value if there is one. -/
def ActsOn (P : Program) (u : Sum) (Q : List W → Prop) (R : List W → List W → Prop) : Prop := formed u = true ∧
  ∀ X m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Q x →
    Call P X u.name args m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u args) ∧
      ∃ y, R x (y ++ if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
        Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧
        (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset)

def Acts (P : Program) (u : Sum) : (List W → List W → Prop) → Prop := ActsOn P u fun _ => True

/-- The number with these limbs of `b` bits, the lowest first. -/
def val (b : Nat) : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ b * val b r

/-- Nine limbs of 60 bits, with every other bit flipped, as keys are stored. -/
def veilWords (a : Nat) : List W := (List.range 9).map fun i => BitVec.ofNat 64 (a / 2 ^ (60 * i) % 2 ^ 60) ^^^ 0x5555555555555555#64
def veiled (a : Nat) : Nat := val 64 (veilWords a)

/-- A relation for two operands of `n` words each. -/
def two (n : Nat) (R : List W → List W → List W → Prop) (x y : List W) : Prop :=
  ∀ a b, x = a ++ b → a.length = n → b.length = n → R a b y

/-- Nine limbs of weight `w` (p521.go). -/
def Weight (w : Nat) (x : List W) : Prop :=
  x.length = 9 ∧ ∀ i, i < 9 → (x.getD i 0).toNat ≤ w * if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13

/-- Nine limbs within their widths. -/
def Tight (x : List W) : Prop := x.length = 9 ∧ ∀ i, i < 9 → (x.getD i 0).toNat ≤ if i < 8 then 2 ^ 58 - 1 else 2 ^ 57 - 1

/-- `n` words that hold a number below `m`. -/
def Below (n m : Nat) (x : List W) : Prop := x.length = n ∧ val 64 x < m

/-- Entry `i` of a table of `n` entries of `l` limbs in groups of four: limb `j` of entry `i` of a group is its word `4j + i`. -/
def Scans (l n : Nat) (x r : List W) : Prop := ∀ t i, x = t ++ [i] → t.length = (n + 3) / 4 * 4 * l → i.toNat < n →
  r = ((List.range l).map fun j => i.toNat / 4 * 4 * l + 4 * j + i.toNat % 4).map (t.getD · 0)

/-- `t` with the words of `c` written into it, `step` words apart. -/
def spread (step : Nat) (c t : List W) : List W :=
  (List.range t.length).map fun k => if k % step = 0 then c.getD (k / step) 0 else t.getD k 0

/-- The arguments of `pick`: a table of `n` entries of twice `l` words, and a digit that names one. -/
def Digit (l n : Nat) (x : List W) : Prop := x.length = 2 * l * n + 1 ∧ (x.getD (2 * l * n) 0).toNat < 2 * n

/-- The first half of entry `d / 2`, and what `neg` relates to the second half and the mask for `d % 2`. -/
def Picks (l n : Nat) (neg : List W → List W → Prop) (x r : List W) : Prop := Digit l n x →
  let d := (x.getD (2 * l * n) 0).toNat
  let e := x.drop (2 * l * (d / 2))
  ∃ y, r = e.take l ++ y ∧ neg ((e.drop l).take l ++ [if decide (d % 2 = 1) then -1 else 0]) y

end NistP.GoSmall.Words

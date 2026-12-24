import NistP.Cores.P384Adx.Cases
import NistP.Models.P384Adx.CombDigits
/-!
# The table lookups of the comb, case by case

The function `select` takes the six words of the signs and two words of masks, and gives the entries of all columns.
-/
namespace NistP.Cores.P384Adx
open Isa NistP.Word NistP.Models.P384Adx NistP.Sched

/-- A form of the comb: teeth, the entries in memory order as (column, table), the highest column. -/
structure Form where
  teeth : Nat → Teeth
  n : Nat
  pos : Nat → Nat × Nat
  top : Nat

def smallForm : Form := ⟨small, 53, fun i => if i = 0 then (13, 3) else (12 - (i - 1) / 4, (i - 1) % 4), 13⟩
def largeForm : Form := ⟨large, 48, fun i => (11 - i / 4, i % 4), 11⟩

/-- The two mask words: all ones if the result is negated, inverted in the byte of the highest column. -/
def Form.mask (c : Form) (m : Bool) : W × W :=
  let a : W := if m then -1 else 0
  (a, a ^^^ (255#64 <<< (8 * (c.top - 8))))

def bitAt (p : Nat) : Bits := ⟨p / 64, p % 64, 1⟩

def Form.teethBits (c : Form) (i : Nat) : List Bits :=
  let s := c.teeth (c.pos i).2
  (List.range (s.low + 1)).map fun u => bitAt (s.first + s.spacing * u + (c.pos i).1)

def Form.bits (c : Form) (i : Nat) : List Bits := c.teethBits i ++ [⟨6, 0, 64⟩, ⟨7, 0, 64⟩]

def Form.high (c : Form) (m : Bool) : Nat := (c.mask m).1.toNat + 2 ^ 64 * (c.mask m).2.toNat

def Form.vals (c : Form) (i : Nat) : List Nat :=
  let w := (c.teeth (c.pos i).2).low + 1
  [false, true].flatMap fun m => (List.range (2 ^ w)).map (· + 2 ^ w * c.high m)

def limbsOf (x : Nat) : Nat → List W
  | 0 => []
  | k + 1 => BitVec.ofNat 64 x :: limbsOf (x / 2 ^ 64) k

/-- The stored numbers of an entry, negated or not. -/
def stored (t : Int × Int) (flip : Bool) : Nat × Nat := (t.1.toNat, if flip then 2 ^ 384 - 1 - t.2.toNat else t.2.toNat)

def Form.entryAt (c : Form) (ls : List (List (Int × Int))) (i v : Nat) : Nat × Nat :=
  let s := c.teeth (c.pos i).2
  let top := v.testBit s.low
  stored ((ls.getD (c.pos i).2 []).getD (index v top ((List.range s.low).map .bit)) (0, 0))
    ((!top ^^ v.testBit (s.low + 1)) ^^ decide ((c.pos i).1 ≠ c.top))

def Form.caseFn (c : Form) (ls : List (List (Int × Int))) (i v : Nat) : Fn :=
  let e := c.entryAt ls i v
  ⟨8, [], (limbsOf e.1 6 ++ limbsOf e.2 6).map .c⟩

def entryOuts (i : Nat) : List Nat := (List.range 12).map (12 * i + ·)

def Form.selectOk (c : Form) (ls : List (List (Int × Int))) (f : Fn) : Bool :=
  rowsOk f c.n entryOuts c.bits c.vals (c.caseFn ls)

end NistP.Cores.P384Adx

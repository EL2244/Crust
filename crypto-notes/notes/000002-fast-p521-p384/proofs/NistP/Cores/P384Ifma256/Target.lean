import NistP.Cores.P384Ifma256.Flow
import NistP.Cores.P384Ifma256.Model.Defs
/-!
# The routines as flows from digits

The same computations as `coreBaseF` and `coreMulF`, with the digits as the method holds them.
-/
namespace NistP

def Expr.ren (ρ : Nat → Nat) : Expr → Expr
  | .var i => .var (ρ i)
  | .const c => .const c
  | .add a b => .add (a.ren ρ) (b.ren ρ)
  | .sub a b => .sub (a.ren ρ) (b.ren ρ)
  | .neg a => .neg (a.ren ρ)
  | .smul c a => .smul c (a.ren ρ)
  | .mul a b => .mul (a.ren ρ) (b.ren ρ)
  | .sq a => .sq (a.ren ρ)

/-- Input `i` of the chain is the variable `ρ i`, its results are the variables from `base` on. -/
def Chain.place (c : Chain) (ρ : Nat → Nat) (base i : Nat) : Nat := if i < c.nIn then ρ i else base + (i - c.nIn)

def Chain.itemsAt (c : Chain) (ρ : Nat → Nat) (base : Nat) : List Item :=
  c.apps.map fun a => .app a.1 (a.2.map (·.ren (c.place ρ base)))

def Chain.outsAt (c : Chain) (ρ : Nat → Nat) (base : Nat) : List Expr := c.outs.map (·.ren (c.place ρ base))

def Chain.width (c : Chain) : Nat := (c.apps.map (·.1.outs.length)).sum

def Chain.flow (c : Chain) : Flow := ⟨c.nIn, c.itemsAt id c.nIn, c.outsAt id c.nIn⟩

namespace P384Ifma256

/-- What a digit of `b + 1` bits selects from a table of `2 ^ b` points: with the top bit clear, the negative of the entry
with the complemented number. -/
def entriesX (b : Nat) (t : List (Int × Int)) : List Expr :=
  (List.range (2 ^ (b + 1))).map fun d => .const (t.getD (if d < 2 ^ b then 2 ^ b - 1 - d else d - 2 ^ b) (0, 0)).1

def entriesY (b : Nat) (t : List (Int × Int)) : List Expr :=
  (List.range (2 ^ (b + 1))).map fun d =>
    .const (if d < 2 ^ b then -(t.getD (2 ^ b - 1 - d) (0, 0)).2 else (t.getD (d - 2 ^ b) (0, 0)).2)

def bitsOf (x : Nat) : List Nat → Nat
  | [] => 0
  | p :: r => (x.testBit p).toNat + 2 * bitsOf x r

/-- Digit `q = 32 r + 4 m + j`: row `r`, table `m`, lane `j`; lane 1 is complemented. -/
def baseDigit (x q : Nat) : Nat :=
  bitsOf x ((List.range 6).map fun t => 8 * (6 * (q / 4 % 8) + t) + q / 32 + 2 * (q % 4)) ^^^ (if q % 4 = 1 then 63 else 0)

/-- The 64 digits, and 1 for even `k`. -/
def baseDigits (k : Nat) : List Nat := (List.range 64).map (baseDigit (signs k)) ++ [1 - k % 2]

def baseFlow (T : List (List (Int × Int))) : Flow :=
  let picks := (List.range 64).flatMap fun q =>
    [Item.pick 0 6 (.var q) (entriesX 5 (T.getD (q / 4 % 8) [])), .pick 0 6 (.var q) (entriesY 5 (T.getD (q / 4 % 8) []))]
  let n := 193 + baseChain.width
  ⟨65, picks ++ baseChain.itemsAt (65 + ·) 193 ++ [.app baseFinish (baseChain.outsAt (65 + ·) 193 ++ [.var 64])],
    [.var n, .var (n + 1), .var (n + 2), .var (n + 3)]⟩

/-- The four bits of column `c` of part `j`, `q = 4 c + j`. -/
def mulBits (x q : Nat) : Nat := x >>> (96 * (q % 4) + 4 * (q / 4)) % 16

/-- The number of the entry. -/
def mulNumber (x q : Nat) : Nat := if mulBits x q < 8 then 7 - mulBits x q else mulBits x q - 8

/-- 1 if the entry is negated; odd columns are negated once more. -/
def mulSign (x q : Nat) : Nat := ((if mulBits x q < 8 then 1 else 0) + q / 4) % 2

/-- 96 numbers, 96 signs, 1 for the special scalar, 1 for odd `k`. -/
def mulDigits (k : Nat) : List Nat :=
  (List.range 96).map (mulNumber (signs k)) ++ (List.range 96).map (mulSign (signs k)) ++
    [if (makeOdd params384.n k).1 = K0 then 1 else 0, k % 2]

/-- (4 X, 4 N, 2 Z Zc) -/
def mulEnd : Slp := ⟨4, [.smul 4 (.var 0), .smul 4 (.var 1), .smul 2 (.mul (.var 2) (.var 3))], [4, 5, 6]⟩

def mulFlowOf (table horner : Chain) : Flow :=
  let T := table.outsAt (194 + ·) 196
  let a := 196 + table.width
  let picks := (List.range 96).flatMap fun q =>
    [Item.pick 0 3 (.var q) ((T.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((T.drop (16 * (q % 4) + 8)).take 8),
      .pick 0 1 (.var (96 + q)) [.var (a + 3 * q + 1), .neg (.var (a + 3 * q + 1))]]
  let b1 := Item.app ⟨4, [], [0, 1, 2, 3]⟩ (T.drop 64)
  let ρ := fun i => if i < 192 then a + 3 * (i / 2) + 2 * (i % 2) else a + 288 + (i - 192)
  let n := a + 292 + horner.width
  let H := fun i => (horner.outsAt ρ (a + 292)).getD i (.const 0)
  ⟨196, table.itemsAt (194 + ·) 196 ++ picks ++ [b1] ++ horner.itemsAt ρ (a + 292) ++
      [.pick 0 1 (.var 192) [H 2, H 5], .pick 0 1 (.var 192) [H 0, H 3], .pick 0 1 (.var 192) [H 1, H 4],
        .pick 0 1 (.var 193) [.var (n + 2), .neg (.var (n + 2))], .app mulEnd [.var (n + 1), .var (n + 3), .var n, H 6]],
    [.var (n + 4), .var (n + 5), .var (n + 6)]⟩

/-- The inputs are the digits, then x and y. -/
def mulFlow : Flow := mulFlowOf tableChain hornerChain

def sel (flip : Bool) (p : Nat) : Sched.Sel := if flip then .nbit p else .bit p

/-- Table, top tooth and lower teeth of table lookup `q = 4 t + j`: table `t`, lane `j`; lanes 1 and 3 are complemented. -/
def largeLook (q : Nat) : Nat × Sched.Sel × List Sched.Sel :=
  let p := fun u => sel (q % 2 == 1) (4 * u + q % 4)
  if q < 4 then (0, p 4, [sel (q != 1) q, p 0, p 1, p 2, p 3])
  else (q / 4, p (7 * (q / 4) + 4), (List.range 6).map fun i => p (7 * (q / 4) - 2 + i))

def largeNumber (x q : Nat) : Nat := Sched.index x ((largeLook q).2.1.eval x) (largeLook q).2.2

/-- The number, and in bit 63 whether the entry is negated. -/
def largeWord (x q : Nat) : Nat := largeNumber x q + 2 ^ 63 * (!(largeLook q).2.1.eval x).toNat

/-- 56 numbers, 56 numbers with signs, 1 for odd `k`. -/
def largeDigits (k : Nat) : List Nat :=
  let x := (Sched.Recoding.triple 384 3).x params384.n k
  (List.range 56).map (largeNumber x) ++ (List.range 56).map (largeWord x) ++ [k % 2]

def largeFlowOf (c : Chain) (T : List (List (Int × Int))) : Flow :=
  let picks := (List.range 56).flatMap fun q =>
    [Item.pick 0 6 (.var q) ((T.getD (q / 4) []).map fun e => .const e.1),
      .pick 0 6 (.var (56 + q)) ((T.getD (q / 4) []).map fun e => .const e.2),
      .pick 63 1 (.var (56 + q)) [.var (113 + 3 * q + 1), .neg (.var (113 + 3 * q + 1))]]
  let ρ := fun i => 113 + 3 * (i / 2) + 2 * (i % 2)
  let H := fun i => (c.outsAt ρ 281).getD i (.const 0)
  ⟨113, picks ++ c.itemsAt ρ 281 ++ [.pick 0 1 (.var 112) [H 1, .neg (H 1)]], [H 0, .var (281 + c.width), H 2]⟩

def largeFlow (T : List (List (Int × Int))) : Flow := largeFlowOf largeChain T

end P384Ifma256
end NistP

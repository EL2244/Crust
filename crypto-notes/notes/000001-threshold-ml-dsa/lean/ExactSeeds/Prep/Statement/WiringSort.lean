import ExactSeeds.Prep.Statement.Wiring
/-! # Written programs on bits: the sorting and the slots

Each program follows the form of the same name in `Statement.Sorting` or `Statement.Circuits`. All definitions compile to code. -/
namespace ExactSeeds.Prep.Wiring
open Finset Function Lines
open Sorter (Layout blocks)
open scoped BigOperators
variable {V A : Type}

/-! ## Rows -/

def row (l : List (Wire V A)) : Row V A := fun i => l.getD i 0
def unit : Row V A := fun k => if k = 0 then 1 else 0
def capped (cap : ℕ) (a : Row V A) : Row V A := fun s => if s ≤ cap then a s else 0
def upto (a : Row V A) (r : ℕ) : Wire V A := .sum (range (r + 1)) a
def above (cap : ℕ) (a : Row V A) (r : ℕ) : Wire V A := .sum (Ioc r cap) a
def fill (ν : Wire V A) (n : ℕ) (x : Row V A) : Row V A := fun r =>
  if r = 0 then ν + .sum (Ico 1 n) x else if r < n then x r else 0
def hot (d : ℕ) (e : Row V A) : Row V A := fun k => .sum {r ∈ range (d + 1) | r &&& k = k} e
/-- A convolution up to a cap, with one gate for each entry. -/
def conv (cap : ℕ) (a b : Row V A) : Build V A (Row V A) := do
  pure (capped cap (← upTo (cap + 1) fun s => dot (s + 1) a fun i => b (s - i)))
/-- The joins of the first 0 to `m` children. The first two take no gate. -/
def prefixes (cap : ℕ → ℕ) (child : ℕ → Row V A) : ℕ → Build V A (ℕ → Row V A)
  | 0 => pure fun _ => unit
  | 1 => pure fun k => if k = 0 then unit else capped (cap 0) (child 0)
  | m + 2 => do
    let p ← prefixes cap child (m + 1)
    pure (update p (m + 2) (← conv (cap (m + 1)) (p (m + 1)) (child (m + 1))))

/-! ## Counts, prefixes and offsets -/

/-- The row of the count of eight flags: seven gates for its digits, and four for their products. -/
def count (cap : ℕ) (f : Row V A) : Build V A (Row V A) := do
  let s₁ := f 0 + f 1 + f 2
  let s₂ := f 3 + f 4 + f 5
  let s₃ := f 6 + f 7 + s₁
  let c₁ ← fullCarry (f 0) (f 1) (f 2)
  let c₂ ← fullCarry (f 3) (f 4) (f 5)
  let c₃ ← fullCarry (f 6) (f 7) s₁
  let c₄ ← mul s₂ s₃
  let m₁ ← fullCarry c₁ c₂ c₃
  let m₂ ← mul c₄ (c₁ + c₂ + c₃)
  let d₃ ← mul m₁ m₂
  let d₀ := s₂ + s₃
  let d₁ := c₁ + c₂ + c₃ + c₄
  let d₂ := m₁ + m₂
  let e₃ ← mul d₀ d₁
  let e₅ ← mul d₀ d₂
  let e₆ ← mul d₁ d₂
  let e₇ ← mul e₃ d₂
  pure (capped cap (hot 8 (row [1, d₀, d₁, e₃, d₂, e₅, e₆, e₇, d₃])))
/-- Step 2 below the root, for `n` nodes at the top of the levels `L`: their counts, and the prefixes at all nodes of each level. -/
def grow (leaf : ℕ → Row V A) : List (ℕ × ℕ) → ℕ → Build V A ((ℕ → Row V A) × List (ℕ → ℕ → Row V A))
  | [], _ => pure (leaf, [])
  | (m, c) :: L, n => do
    let low ← grow leaf L (n * m)
    let pre ← upTo n fun u => prefixes (fun _ => c) (fun k => low.1 (m * u + k)) m
    pure (fun u => pre u m, pre :: low.2)
/-- Step 3 below the root: the offsets of the blocks, from the caps and offsets `o` of `n` nodes at the top of the levels. -/
def descend : List (ℕ × ℕ) → List (ℕ → ℕ → Row V A) → ℕ → (ℕ → ℕ) → (ℕ → Row V A) → Build V A (ℕ → Row V A)
  | (m, _) :: L, pre :: rest, n, cap, o => do
    let x ← upTo n fun u => upTo (m - 1) fun k => conv (cap u) (o u) (pre u (k + 1))
    descend L rest (n * m) (fun v => cap (v / m)) fun v => if v % m = 0 then o (v / m) else x (v / m) (v % m - 1)
  | _, _, _, _, o => pure o
/-- The counts of blocks, the counts before each block, and the total. -/
structure Counts (V A : Type) where (leaf before : ℕ → Row V A) (total : Row V A)
/-- Steps 1 to 3 on the flags `φ`. -/
def offsets (T : Layout) (φ : Row V A) : Build V A (Counts V A) := do
  let n := T.starts.length + 1
  let leaf ← upTo T.size fun b => count T.block fun t => φ (8 * b + t)
  let tree ← grow leaf T.inner n
  let root ← prefixes T.late tree.1 n
  let cap (k : ℕ) := min (T.slots - 1) (T.late k)
  let o ← descend T.inner tree.2 n cap fun k => if k = 0 then unit else capped (cap k) (root k)
  pure ⟨leaf, fun b => if b < T.size then o b else root n, root n⟩

/-! ## The place inside a block -/

/-- The row of the count of the first four flags. -/
def four (f : Row V A) : Build V A (Row V A) := do
  let a ← mul (f 0) (f 1)
  let b ← mul (f 2) (f 3)
  let p ← mul (f 0 + f 1) (f 2 + f 3)
  let q ← gate [(f 0 + f 1, b), (a, f 2 + f 3)]
  let w ← mul a b
  pure (hot 4 (row [1, f 0 + f 1 + (f 2 + f 3), a + b + p, q, w]))
/-- The rows of the counts of the first 0 to 3 flags. -/
def three (g : Row V A) : Build V A (ℕ → Row V A) := do
  let a ← mul (g 0) (g 1)
  let p ← mul (g 0 + g 1) (g 2)
  let q ← mul a (g 2)
  pure fun t => hot t (row ([[1], [1, g 0], [1, g 0 + g 1, a], [1, g 0 + g 1 + g 2, a + p, q]].getD t []))
def pick (m : ℕ) (f ρ : Row V A) (ν : Wire V A) : Build V A (Row V A) := do
  let pre ← four f
  let s₀ ← dot 8 ρ fun r => 1 + upto pre r
  let s₁ := ν + s₀
  let a ← upTo 4 fun s => mul s₁ (pre (s + 1))
  let star := fill ν (min m 5) fun s => a (s - 1)
  let b ← upTo 3 fun r => dot 5 star fun s => ρ (s + (r + 1))
  let res := fill ν 4 fun r => b (r - 1)
  let g ← upTo 3 fun t => gate [(s₀, f t), (s₁, f (4 + t))]
  let e ← three g
  let x ← upTo 3 fun t => dot 4 res fun r => upto (e t) r + upto (e (t + 1)) r
  let last : Row V A := fun t => if t < 3 then x t else ν + x 0 + x 1 + x 2
  let y ← upTo 3 fun i => mul s₁ (last (i + 1))
  pure fun t => if t < 4 then fill s₀ 4 (fun i => last i + y (i - 1)) t else fill s₁ 4 (fun i => y (i - 1)) (t - 4)
/-- Step 4 for slot `j`: the bits of its place, and its payload. -/
def fetch (T : Layout) (φ : Row V A) (pay : ℕ → Row V A) (c : Counts V A) (j : ℕ) : Build V A (Row V A × Row V A) := do
  let sel : Row V A := fun b => upto (c.before b) j + upto (c.before (b + 1)) j
  let ν := above T.slots c.total j
  let m := min T.block (j + 1)
  let rank ← upTo (m - 1) fun r => dot T.size (fun b => c.before b (j - (r + 1))) fun b => above T.block (c.leaf b) (r + 1)
  let flags ← upTo 8 fun t => dot T.size sel fun b => φ (8 * b + t)
  let pays ← upTo 8 fun t => upTo 11 fun i => dot T.size sel fun b => pay (8 * b + t) i
  let one ← pick m flags (fill ν m fun r => rank (r - 1)) ν
  let got ← upTo 11 fun i => dot 8 one fun t => pays t i
  pure (fun i => if i < 3 then .sum {t ∈ range 8 | t.testBit i} one else .sum {b ∈ range T.size | b.testBit (i - 3)} sel, got)

/-! ## The mask, the trim and the tables of a slot -/

/-- The fold of the mask line `x` with the payload `y` and a further bit. -/
def masked (x y : Row V A) (c : Wire V A) : Build V A (Row V A) := do
  foldSmall (← adder 14 x (below 10 fun i => if i < 9 then y i else 1 + y 10) c)
/-- The bits `ν'` and `λ`. -/
def trim (ok ν : Wire V A) (y : Row V A) : Build V A (Wire V A × Wire V A) := do
  let Z ← mul ok (← product (fun i => 1 + y (2 + i)) 7)
  let lone ← mul (← mul (← mul Z (y 9)) (1 + y 0)) (1 + y 1)
  let side ← mul (← mul Z (y 10)) (1 + (← mul (y 0) (y 1)))
  pure (ν + lone + side, lone)
/-- The one-hot vector of `n` digits times the bit `ν`, digit by digit. -/
def hots (η : Row V A) (ν : Wire V A) : ℕ → Build V A (Row V A)
  | 0 => pure fun _ => ν
  | n + 1 => do
    let h ← hots η ν n
    let g ← upTo (2 ^ n) fun k => mul (h k) (η n)
    pure fun k => (if bit k n = 0 then h k else 0) + g (k % 2 ^ n)
/-- The bits of the place of a slot, its two tables and its mark. -/
structure Slot (V A : Type) where (place high low : Row V A) (lam : Wire V A)
instance : Inhabited (Slot V A) := ⟨0, 0, 0, 0⟩
/-- The tables `A` and `B`. -/
def tables (η : Row V A) (ν : Wire V A) : Build V A (Row V A × Row V A) := do
  let low ← hots η 1 5
  let hi ← hots (fun i => η (5 + i)) ν 5
  let x ← mul ν (η 10)
  let y ← mul x (η 5)
  pure (fun h => if h = 0 then hi 0 + x + y else if h = 1 then hi 1 + y else if h < 32 then hi h else if h = 32 then x + y else y, low)
/-- The sorting of a part and the wires of its slots, on the mask lines `x`. The bit `1 + b₄` is added if `low` holds. -/
def slots (T : Layout) (low : Prop) [Decidable low] (φ : Row V A) (pay x : ℕ → Row V A) : Build V A (ℕ → Slot V A) := do
  let c ← offsets T φ
  let ok := upto c.total T.slots
  upTo T.slots fun j => do
    let y ← fetch T φ pay c j
    let η ← masked (x j) y.2 (if low then 1 + y.2 9 else 0)
    let z ← trim ok (above T.slots c.total j) y.2
    let t ← tables η z.1
    pure ⟨y.1, t.1, t.2, z.2 + if j = 0 then 1 + ok else 0⟩
/-- A bound on the number of terms in `ok` and `ν`. An entry of the count of a block has at most 19 terms, and an entry of a
convolution has one. -/
def spread (T : Layout) : ℕ := (T.slots + 1) * if T.inner.head?.any (2 ≤ ·.1) then 1 else 19
end ExactSeeds.Prep.Wiring

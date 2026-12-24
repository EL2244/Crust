import Sylvanite.Spec.SampleTable
/-!
The secret samplers of writeup/SPEC.md section 5 as functions of a list of coin words.
-/
namespace Sylvanite.Spec.Sample

local notation "Word" => BitVec 64

/-- Magnitude chosen by a 31-bit value; 96 means "take one from the pool". -/
def fastMag (u : Nat) : Nat := fastTable.countP (· ≤ u)

/-- Magnitude chosen by a 127-bit value. -/
def slowMag (u : Nat) : Nat := slowTable.countP (· ≤ u)

/-- One pooled magnitude per pair of words. -/
def pool : List Word → List Nat
  | lo :: hi :: r => slowMag ((hi.toNat * 2 ^ 64 + lo.toNat) / 2) :: pool r
  | _ => []

/-- The 32-bit halves of the words, low half first. -/
def halves : List Word → List Nat
  | [] => []
  | w :: r => w.toNat % 2 ^ 32 :: w.toNat / 2 ^ 32 :: halves r

/-- `m` with the sign given by the low bit of `x`. -/
def signed (x m : Nat) : Int := if x % 2 = 1 then -(m : Int) else m

/-- One base sample per 32-bit value, consuming the pool when the fast table runs out. -/
def baseRun : List Nat → List Nat → List Int
  | [], _ => []
  | x :: xs, p =>
    if fastMag (x / 2) = 96 then signed x (p.headD 0) :: baseRun xs p.tail
    else signed x (fastMag (x / 2)) :: baseRun xs p

/-- Base samples: 32 words fill the pool and every later word gives two samples. -/
def base (coins : List Word) : List Int := baseRun (halves (coins.drop 32)) (pool (coins.take 32))

/-- Steps `(z1, z2)` of a convolution ladder. -/
abbrev Ladder := List (Int × Int)

/-- Starts from the first sample and applies `y ↦ z1 y + z2 x` once per step. -/
def climb (l : Ladder) : List Int → Int
  | [] => 0
  | x :: xs => (l.zip xs).foldl (fun y s => s.1.1 * y + s.1.2 * s.2) x

/-- Squared width of the output, in units of the squared base width. -/
def Ladder.W (l : Ladder) : Int := l.foldl (fun W z => z.1 ^ 2 * W + z.2 ^ 2) 1

/-- Largest absolute value of the output. -/
def Ladder.bound (l : Ladder) : Int := l.foldl (fun b z => z.1 * b + 255 * z.2) 255

/-- Starting from squared width `W`, every step is positive, coprime and grows `W` at most 82-fold. -/
def Ladder.okFrom : Int → Ladder → Bool
  | _, [] => true
  | W, z :: l => decide (0 < z.1) && decide (0 < z.2) && decide (Int.gcd z.1 z.2 = 1) &&
      decide (z.1 ^ 2 * W + z.2 ^ 2 ≤ 82 * W) && okFrom (z.1 ^ 2 * W + z.2 ^ 2) l

/-- The ladder is admissible and its outputs are at most 2^61 in absolute value. -/
def Ladder.ok (l : Ladder) : Bool := l.okFrom 1 && decide (l.bound ≤ 2 ^ 61)

def gaussWords (l : Ladder) (n : Nat) : Nat := 32 + (n * (l.length + 1) + 1) / 2

/-- `n` centred Gaussians of the ladder's width. -/
def gauss (l : Ladder) (n : Nat) (coins : List Word) : List Int :=
  let b := base (coins.take (gaussWords l n))
  (List.range n).map fun i => climb l (b.drop (i * (l.length + 1)))

/-- Randomised rounding of `(x - 2^κ c) / 2^κ`, `c` a 128-bit fraction read in [-1/2, 1/2). -/
def cosetRound (κ c : Nat) (x : Int) (w : Word) : Int :=
  let top : Int := (c / 2 ^ (128 - κ) : Nat) - 2 ^ κ * (c / 2 ^ 127 : Nat)
  let up : Int := if w.toNat < c / 2 ^ (64 - κ) % 2 ^ 64 then 1 else 0
  (x - top - up + 2 ^ (κ - 1)) / 2 ^ κ

def cosetWords (l : Ladder) (n : Nat) : Nat := gaussWords l n + n

/-- One integer `k` per centre `c`: `k + c` is Gaussian about an offset independent of `c`. -/
def coset (l : Ladder) (κ : Nat) (c : List Nat) (coins : List Word) : List Int :=
  let n := c.length
  let x := gauss l n coins
  (List.range n).map fun i =>
    cosetRound κ (c.getD i 0) (x.getD i 0) (coins.getD (gaussWords l n + i) 0)

/-- Bit `i` of the coin string, low bit of the first word first. -/
def bit (coins : List Word) (i : Nat) : Nat := ((coins.getD (i / 64) 0).getLsbD (i % 64)).toNat

def bits (n : Nat) (coins : List Word) : List Nat := (List.range n).map (bit coins)

/-- Centred binomial samples from consecutive groups of four bits. -/
def cbd2 (n : Nat) (coins : List Word) : List Int :=
  (List.range n).map fun i =>
    (bit coins (4 * i) : Int) + bit coins (4 * i + 1) - bit coins (4 * i + 2) - bit coins (4 * i + 3)

/-- An index below `n` from one word. -/
def indexBelow (w : Word) (n : Nat) : Nat := w.toNat * n / 2 ^ 64

/-- Exchanges entries `i` and `j`. -/
def swapAt {α} [Inhabited α] (v : List α) (i j : Nat) : List α := (v.set j v[i]!).set i v[j]!

/-- Fisher-Yates shuffle, one word per entry. -/
def shuffle {α} [Inhabited α] (coins : List Word) (v : List α) : List α :=
  (List.range v.length).foldl (fun v i => swapAt v i (indexBelow (coins.getD i 0) (i + 1))) v

/-- The little-endian integer that the words spell. -/
def wide (coins : List Word) : Nat := coins.foldr (fun w a => w.toNat + 2 ^ 64 * a) 0

end Sylvanite.Spec.Sample

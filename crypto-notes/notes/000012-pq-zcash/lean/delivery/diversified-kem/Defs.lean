/- Definitions. Strings are functions of the index. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Abs
namespace DiversifiedKem

/-- block length n = 4, 8, 16, ... -/
def len (k : ℕ) : ℕ := 4 * 2 ^ k
/-- p = 1; p = p + n - 1 -/
def pos : ℕ → ℕ
  | 0 => 1
  | k + 1 => pos k + len k - 1
/-- xor of g_0 .. g_(n-1) -/
def xr (g : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (xr g n) (g n)
/-- w_(n+i) = g_i, w_i = w_i xor g_i for i < n -/
def step (n : ℕ) (w g : ℕ → Bool) (i : ℕ) : Bool :=
  if i < n then xor (w i) (g i) else g (i - n)
/-- g_i = bit p + i for i < n - 1, g_(n-1) = their xor -/
def gEnc (mu : ℕ → Bool) (k i : ℕ) : Bool :=
  if i < len k - 1 then mu (pos k + i) else xr (fun j => mu (pos k + j)) (len k - 1)
/-- the encoder at length 4 * 2^k; the scheme's code is `C mu 6` -/
def C (mu : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => fun _ => mu 0
  | k + 1 => step (len k) (C mu k) (gEnc mu k)
/-- (-1)^b x -/
def sg (b : Bool) (x : ℤ) : ℤ := if b then -x else x
/-- L_n[i] = min(|a|, |b|), negated if exactly one of a = L_2n[i], b = L_2n[n+i] is below 0 -/
def down (n : ℕ) (L : ℕ → ℤ) (i : ℕ) : ℤ :=
  let a := L i
  let b := L (n + i)
  if xor (decide (a < 0)) (decide (b < 0)) then -(min |a| |b|) else min |a| |b|
/-- the least i ≤ m of least |y_i| (`argmin_spec`) -/
def argmin (y : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => let j := argmin y m; if |y (m + 1)| < |y j| then m + 1 else j
/-- the decoder at length 4 * 2^k: (bits, w); bits not written are 0 -/
def dec : ℕ → (ℕ → ℤ) → (ℕ → Bool) × (ℕ → Bool)
  | 0, L =>
    let b := decide (L 0 + L 1 + L 2 + L 3 < 0)
    (fun j => if j = 0 then b else false, fun _ => b)
  | k + 1, L =>
    let n := len k
    let r := dec k (down n L)
    let y := fun i => L (n + i) + sg (r.2 i) (L i)
    let g0 := fun i => decide (y i < 0)
    let par := xr g0 n
    let m := argmin y (n - 1)
    let g := fun i => if par = true ∧ i = m then !(g0 i) else g0 i
    (fun j => if pos k ≤ j ∧ j < pos k + n - 1 then g (j - pos k) else r.1 j, step n r.2 g)

/-- any four values at distinct indices below n sum above 0 -/
def Pos4 (n : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i j k l, i < n → j < n → k < n → l < n →
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → 0 < s i + s j + s k + s l
/-- any four sizes at distinct indices below n sum to at most B -/
def Small4 (n : ℕ) (B : ℤ) (N : ℕ → ℤ) : Prop :=
  ∀ i j k l, i < n → j < n → k < n → l < n →
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → |N i| + |N j| + |N k| + |N l| ≤ B
/-- the representative in [-2^31, 2^31) -/
def cen (x : ℤ) : ℤ := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
/-- floor((2^30 - |z|) / 2^10); integer division by a positive number is the floor -/
def inp (z : ℤ) : ℤ := (2 ^ 30 - |z|) / 2 ^ 10
def bit (b : Bool) : ℤ := if b then 1 else 0
/-- Rd_B(y; t) = floor(((y + t) mod q) / 2^(32-B)) -/
def Rd (B : ℕ) (y t : ℤ) : ℤ := ((y + t) % 2 ^ 32) / 2 ^ (32 - B)
/-- Lf_B(b; t) = 2^(32-B) b + 2^(31-B) - t mod q -/
def Lf (B : ℕ) (b t : ℤ) : ℤ := (2 ^ (32 - B) * b + 2 ^ (31 - B) - t) % 2 ^ 32

end DiversifiedKem

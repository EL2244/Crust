import NistP.Scalar.Recode
import NistP.Scalar.ScheduleCheck

/-!
# Signed combs: recodings of the scalar

A comb (Lim and Lee, CRYPTO 1994) with all digits signed (Hedabou, Pinel and Bénéteau, ISPEC
2005; Hamburg, ePrint 2012/309; related forms: Feng, Zhu, Xu and Li, ePrint 2005/222,
Faz-Hernández, Longa and Sánchez, ePrint 2013/158) writes an odd number as `∑ ±2 ^ i` over `i < L`,
the signs being the bits of a number `x`.  The recodings differ in how an odd representative of the
scalar is found.  This file imports no more than Lean's core library; the theorems are in `CombThm`.
-/
namespace NistP.Sched

inductive Recoding where
  /-- `K = k` or `n - k`, whichever is odd; the result is negated in the second case -/
  | odd (L : Nat)
  /-- `x = k + c`; with `c = (2 ^ L - 1 - n) / 2` the signs sum to `2 k - n`, for the base `G / 2` -/
  | offset (c : Nat)
  /-- `K = k - c` or `k - c - n`, whichever is odd (`c` even); the tables add `c` -/
  | shift (L c : Nat)
  /-- as `odd`, but digit `p` has three times its weight: `x` is the `x` of `odd` plus `2 ^ p` if its
  bit `p` is set, and minus `2 ^ p` if not -/
  | triple (L p : Nat)
  /-- `K = n + k` or `2 n - k`, whichever is odd; the result is negated in the second case -/
  | high (L : Nat)
  /-- as `odd`, but `K = bad` is replaced by `2 n - bad`, and the sign is turned -/
  | avoid (L bad : Nat)
  deriving Repr, DecidableEq

/-- The number whose bits are the signs. -/
def Recoding.x (n k : Nat) : Recoding → Nat
  | .odd L => signBits L (makeOdd n k).1
  | .high L => signBits L (makeOddHigh n k).1
  | .avoid L bad => signBits L (NistP.avoid n bad (makeOdd n k)).1
  | .offset c => k + c
  | .triple L p =>
    let s := signBits L (makeOdd n k).1
    if s.testBit p then s + 2 ^ p else s - 2 ^ p
  | .shift L c => (if k % 2 = 1 then k + 2 ^ L - c else k + 2 ^ L - c - n) >>> 1

/-- Whether the result is to be negated. -/
def Recoding.neg (n k : Nat) : Recoding → Bool
  | .odd _ | .triple .. => (makeOdd n k).2
  | .high _ => (makeOddHigh n k).2
  | .avoid _ bad => (NistP.avoid n bad (makeOdd n k)).2
  | _ => false

/-- The multiple of `H = G / D` that the schedule has to compute. -/
def Recoding.goal (D : Int) : Recoding → Goal
  | .odd L | .high L | .avoid L _ => { α := D * 2, β := D * (1 - 2 ^ L) }
  | .offset c => { α := D, β := D * -c }
  | .shift L c => { α := D * 2, β := D * (1 - 2 ^ L + c) }
  | .triple L p => { α := D * 2, β := D * (1 - 2 ^ L), γ := D * 2 ^ (p + 1), p := p }

/-- A necessary condition for `x` to be the recoding of some `k₀ ≤ k < n`. -/
def Recoding.possible (n k₀ x : Nat) : Recoding → Bool
  | .triple L p =>
    let K := ((Recoding.triple L p).goal 1).eval x
    1 ≤ K && K + 2 * k₀ ≤ n
  | .avoid L bad =>
    let K := ((Recoding.odd L).goal 1).eval x
    K != bad && (K + 2 * k₀ ≤ n || K + bad == 2 * n)
  | _ => true

/-- The least `x` for `k₀ ≤ k < n`, `k₀` being `0` or `1`. -/
def Recoding.lo (n k₀ : Nat) : Recoding → Nat
  | .odd L | .avoid L _ => 2 ^ (L - 1)
  | .high L => 2 ^ (L - 1) + (n - 1) / 2 + k₀
  | .offset c => c + k₀
  | .triple L p => 2 ^ (L - 1) - 2 ^ p
  | .shift L c => (2 ^ L - c - n) / 2 + k₀

/-- The greatest `x`. -/
def Recoding.hi (n k₀ : Nat) : Recoding → Nat
  | .odd L => 2 ^ (L - 1) + (n - 1) / 2 - k₀
  | .high L => 2 ^ (L - 1) + n - 1
  | .avoid L bad => 2 ^ (L - 1) + (2 * n - bad) / 2
  | .offset c => c + n - 1
  | .triple L p => 2 ^ (L - 1) + (n - 1) / 2 - k₀ + 2 ^ p
  | .shift L c => (n - 2 + 2 ^ L - c) / 2

def Recoding.ok (n : Nat) : Recoding → Bool
  | .odd L | .high L => n % 2 == 1 && 1 ≤ L
  | .avoid L bad => n % 2 == 1 && 1 ≤ L && bad < n
  | .offset _ => true
  | .triple L p => n % 2 == 1 && p + 1 ≤ L
  | .shift L c => n % 2 == 1 && 1 ≤ L && c % 2 == 0 && c + n ≤ 2 ^ L

/-- The ranges follow one another and cover `lo ≤ x ≤ hi`. -/
def covers (lo hi : Nat) : List (Nat × Nat) → Bool
  | [] => hi < lo
  | (a, b) :: l => a ≤ lo && covers (b + 1) hi l

/-- The checker accepts the schedule, for a base point `H = G / D`, on ranges that cover the recoded
scalars `k₀ ≤ k < n`, and finds no exceptional `x` but those of `E` and some that are the recoding of
no scalar. -/
structure Certified (S : Schedule) (n : Nat) (r : Recoding) (D : Int) (k₀ : Nat) (E : List Nat) :
    Prop where
  ok : r.ok n = true
  k₀_le : k₀ ≤ 1
  ranges : ∃ (l : List Range) (E' : List Nat),
    covers (r.lo n k₀) (r.hi n k₀) (l.map fun R => (R.lo, R.hi)) = true ∧
    (E'.all fun x => !r.possible n k₀ x) = true ∧
    ∀ R ∈ l, S.accepts n R (r.goal D) (E ++ E') = true

/-- The value of column `j` of a set of `t` teeth with spacing `s` whose lowest place is `m`: the
signs are read at `m + s u + j`, the weights are `2 ^ (m + s u)`, `u < t`. -/
def column (x m s j : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => column x m s j t + (if x.testBit (m + s * t + j) then 1 else -1) * 2 ^ (m + s * t)

/-- The table of such a set with `t + 1` teeth. -/
def combTable (m s t : Nat) : Table :=
  ⟨2 ^ (m + s * t), (List.range t).map fun u => 2 ^ (m + s * u)⟩

/-- The table lookup for column `j`. -/
def combLook (tab m s t j : Nat) : Step :=
  .look tab (.bit (m + s * t + j)) ((List.range t).map fun u => .bit (m + s * u + j))

end NistP.Sched

import Common.Dist
import Common.Hardness
/-! # A joint grid with local fine pieces

A natural saving makes only the top bits of each coefficient of the nonce jointly, and lets each party add a short piece of
its own. Any one party may be the honest one. If the view of the others on a pass does not depend on the key, then the test
can read nothing but the response, and it must pass only responses that each key and each choice of pieces can give. So
the pieces of the other parties cut a strip from the range of the response.

Limits. The pass is that of the test on `z`, whose stock rate is 0.62, and its simulation reads neither the key nor `t`. The
stock test on low bits depends on `t` and lies outside, as does one secret test on both blocks. All parties but one may be
corrupt. The challenge is fixed, which stands for a challenge that is independent of the nonce. The simulation is exact
for each choice of the other pieces. The strip is a worst case over these pieces and over keys, and a negligible error
shrinks it. A joint part that depends on the pieces (a secret carry or a wrap), other shapes of pieces and a number of joint
bits that varies with the coefficient lie outside too. -/
noncomputable section
namespace LowerBounds.Nonce.Grid
open Common Classical Finset Function
open scoped ENNReal

/-- One attempt on `n` coefficients among `T` parties. The joint part is `u j` for `j` uniform on `[0, M)^n`, and each party adds a
piece uniform on `[0, u)^n`. `shift k` is the product `c s₁` for the key `k`. Given all values, the attempt passes with chance
`pass`, which any protocol may decide. -/
structure Attempt (Key : Type) (n T M u : ℕ) where
  shift : Key → Fin n → ℤ
  pass : (Fin n → Fin M) → (Fin T → Fin n → ZMod u) → Key → ℝ≥0∞
  pass_le : ∀ j y k, pass j y k ≤ 1

namespace Attempt
variable {Key : Type} {n T M u : ℕ} [NeZero M] [NeZero u] (X : Attempt Key n T M u)
/-- The response `z = u j + Σ y + c s₁` over the integers. -/
def response (j : Fin n → Fin M) (y : Fin T → Fin n → ZMod u) (k : Key) : Fin n → ℤ :=
  fun i => u * (j i).val + ∑ h, ((y h i).val : ℤ) + X.shift k i
/-- The chance of a pass under the key `k`. -/
def rate (k : Key) : ℝ≥0∞ := mean (unif _) fun y => mean (unif _) fun j => X.pass j y k
/-- The chance of a pass with the response `z`, given the pieces that `o` lists for the parties other than `h`. -/
def shown (h : Fin T) (k : Key) (o : Fin T → Fin n → ZMod u) (z : Fin n → ℤ) : ℝ≥0∞ :=
  mean (unif _) fun x => mean (unif _) fun j => 
    if X.response j (update o h x) k = z then X.pass j (update o h x) k else 0
/-- An exact simulation with no key: whichever party is honest, the others see the same on a pass under all keys. -/
def Exact : Prop := ∀ h k k' o z, X.shown h k o z = X.shown h k' o z
/-- The differences of the shifts generate all residues modulo `u`. -/
def Generates : Prop :=
  AddSubgroup.closure {d : Fin n → ZMod u | ∃ k k', d = fun i => ((X.shift k i - X.shift k' i : ℤ) : ZMod u)} = ⊤
/-- At each coefficient, each integer in `[-β, β]` is the shift of some key. -/
def Spans (β : ℕ) : Prop := ∀ i (x : ℤ), x.natAbs ≤ β → ∃ k, X.shift k i = x
/-- A passing response lies in a window of `w` values, as the verifier's bound demands. -/
def Within (w : ℕ) : Prop := ∃ lo : ℤ, ∀ j y k, X.pass j y k ≠ 0 → ∀ i, X.response j y k i ∈ Ico lo (lo + w)
end Attempt

/-- **The test reads only the response.** -/
def ReadsResponse : Prop :=
  ∀ (Key : Type) (n T M u : ℕ) [NeZero M] [NeZero u] (X : Attempt Key n T M u), 2 ≤ T → X.Generates → X.Exact →
    ∃ a : (Fin n → ℤ) → ℝ≥0∞, ∀ j y k, X.pass j y k = a (X.response j y k)

/-- **The pieces cost a strip.** Of the `W = M u` values of a coefficient, at most `W - (T - 1)(u - 1) - 2 β` can pass. -/
def RateBound : Prop :=
  ∀ (Key : Type) (n T M u : ℕ) [NeZero M] [NeZero u] (X : Attempt Key n T M u) (β w : ℕ), 2 ≤ T → X.Generates → X.Exact →
    X.Spans β → X.Within w → ∀ k, X.rate k ≤ ((min (M * u - (T - 1) * (u - 1) - 2 * β) w : ℕ) / (M * u : ℕ)) ^ n

/-- The shifts of ML-DSA-65: the product of the challenge with a key whose coefficients lie in `[-4, 4]`. -/
def Stock {T M u : ℕ} (c : Fin 256 → ℤ) (X : Attempt {s : Vec 5 ℤ // size s ≤ 4} (5 * 256) T M u) : Prop :=
  ∀ s, X.shift s = scale c s.1

/-- **Each challenge meets the premises.** For a challenge with 49 coefficients `±1` and pieces of a width that is a power of
two, the shifts generate all residues and reach each integer in `[-196, 196]` at each coefficient. -/
def ChallengesFit : Prop :=
  ∀ (T M e : ℕ) [NeZero M], ∀ c ∈ Ball, ∀ X : Attempt _ (5 * 256) T M (2 ^ e), Stock c X → X.Generates ∧ X.Spans 196

/-- **At ML-DSA-65,** with `W = 2^20` and `m` joint bits in each coefficient. In each row `(T, m₀, p)`, fewer than `m₀` joint bits
give the test on `z` a pass rate under `p / 100`. -/
def Mldsa65 : Prop :=
  ∀ r ∈ ([(2, 11, 33), (3, 12, 33), (5, 13, 33), (9, 14, 33), (17, 15, 33), (67, 17, 33),
      (2, 9, 5), (3, 10, 5), (5, 11, 5), (9, 12, 5), (17, 13, 5), (67, 15, 5)] : List (ℕ × ℕ × ℕ)),
    ∀ m < r.2.1, ∀ c ∈ Ball, ∀ X : Attempt _ (5 * 256) r.1 (2 ^ m) (2 ^ (20 - m)), Stock c X → X.Exact →
      ∀ k, X.rate k < r.2.2 / 100

end LowerBounds.Nonce.Grid

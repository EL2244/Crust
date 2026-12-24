import Mathlib
/-!
# Far keys: how many announced keys serve every delay

A timelock without identity-based encryption announces one key for each view that can be addressed. To reach far
views it may round the delay: a sender who wants a delay of `d` views accepts any key for a view between `d` and
`(1 + ε) d` views ahead. This file asks how many keys for views beyond a horizon `U` must be outstanding so that every
delay up to `D` is served at every time. Each doubling from `U + 1 + 1/ε` to `D + 1 + 1/ε` needs at least about `1/ε` keys, and the binary
schedule holds `1/ε + 1/2`. The count is of keys that are outstanding, not of keys that are made: for `ε < 1` every
view still gets a key. The statements are about schedules alone and use no cryptography.
-/
open scoped ENNReal BigOperators
namespace LowerBounds.Timelock.Far

/-- A schedule is any family of keys. Key `k` opens at the view `view k` and is announced at the earlier view
`made k`. A view may have several keys or none. -/
structure Sched (K : Type*) where
  view : K → ℤ
  made : K → ℤ
  lt : ∀ k, made k < view k

variable {K : Type*}

/-- At the view `y`, each delay `d` from 1 to `D` has an announced key for a view in `[y + d, y + d + ⌊ε d⌋]`. -/
def Sched.ServesAt (S : Sched K) (ε : ℝ) (D : ℕ) (y : ℤ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ D → ∃ k, S.made k ≤ y ∧ y + d ≤ S.view k ∧ S.view k ≤ y + d + ⌊ε * d⌋

/-- The schedule serves every delay up to `D` at every view from 0 on. -/
def Sched.Serves (S : Sched K) (ε : ℝ) (D : ℕ) : Prop := ∀ y : ℤ, 0 ≤ y → S.ServesAt ε D y

/-- The far keys at the view `y`: those announced by `y` for views beyond `y + U`. -/
noncomputable def Sched.far (S : Sched K) (U : ℕ) (y : ℤ) : ℝ≥0∞ :=
  ({k | y + U < S.view k ∧ S.made k ≤ y} : Set K).encard

/-- The width `ε (n + 1) + 1` of the gaps between keys that a delay just above `n` tolerates. -/
noncomputable def len (ε : ℝ) (n : ℕ) : ℝ := ε * (n + 1) + 1

/-- The average number of far keys over the views `0, …, Y - 1`. -/
noncomputable def Sched.avg (S : Sched K) (U : ℕ) (Y : ℕ) : ℝ≥0∞ := (∑ y ∈ Finset.range Y, S.far U y) / Y

/-- The average over the views `r, r + E, …, r + (J - 1) E`, such as the changes of committee. -/
noncomputable def Sched.avgAt (S : Sched K) (U r E : ℕ) (J : ℕ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range J, S.far U (r + j * E)) / J

/-- How many views ahead a key is announced, if `2^j` divides its view exactly: `2^j - s + ⌈(2^(j+1) - 1)/ε⌉`, and at most `D + ⌊ε D⌋`. The
schedule has `s = 2`, and `s` is a parameter for a control. -/
noncomputable def binLead (s : ℤ) (ε : ℝ) (D j : ℕ) : ℤ := min (D + ⌊ε * D⌋) (2 ^ j - s + ⌈(2 ^ (j + 1) - 1) / ε⌉)
/-- How many views ahead the key for the view `x` is announced. The view 0 takes the cap. -/
noncomputable def binD (s : ℤ) (ε : ℝ) (D : ℕ) (x : ℤ) : ℤ :=
  if x = 0 then D + ⌊ε * D⌋ else binLead s ε D (padicValInt 2 x)
/-- The binary schedule: one key for each view whose lead is positive, announced that far ahead. -/
noncomputable def binSched (s : ℤ) (ε : ℝ) (D : ℕ) : Sched {x : ℤ // 0 < binD s ε D x} where
  view k := k.1
  made k := k.1 - binD s ε D k.1
  lt k := by have := k.2; omega

/-- **The lower bound.** A schedule that serves every delay up to `D` holds, on average over the views
`r, r + E, r + 2E, …`, at least `(log₂(L/L₀) - 0.0861)/ε` far keys, with `L = len ε D` and `L₀ = len ε (U + E - 1)`.
The average over all views is the case `E = 1`, `r = 0`. -/
def ClaimLower : Prop := ∀ (K : Type) (S : Sched K) (ε : ℝ) (D U r E : ℕ), 0 < ε → 1 ≤ E → S.Serves ε D →
  ENNReal.ofReal ((Real.logb 2 (len ε D / len ε (U + E - 1)) - 0.0861) / ε) ≤
    Filter.liminf (S.avgAt U r E) Filter.atTop

/-- **The slope.** For `ε ≤ 1` and long horizons each doubling costs at least `1/ε + 1/2 - ε ln 2 / 8` keys: with
`x = log₂(L/L₀) ≥ 2` the average is at least this constant times `x - log₂ x - 2.1`. This passes the bound above
only in the limit: from 78 doublings at `ε = 1/4`. -/
def ClaimSlope : Prop := ∀ (K : Type) (S : Sched K) (ε : ℝ) (D U r E : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ E → S.Serves ε D →
  4 * len ε (U + E - 1) ≤ len ε D →
  let x := Real.logb 2 (len ε D / len ε (U + E - 1))
  ENNReal.ofReal ((1 / ε + 1 / 2 - Real.log 2 / 8 * ε) * (x - Real.logb 2 x - 2.1)) ≤
    Filter.liminf (S.avgAt U r E) Filter.atTop

/-- **The binary schedule.** It serves every delay at every view. Each power of two from `2^m` to `2^n` costs it at
most `1/ε + 1/2` far keys on average, where the keys of the levels below `m` are announced within `U` views. The last
part gives the average level by level. -/
def ClaimBinary : Prop := ∀ (ε : ℝ) (D : ℕ), 0 < ε → (∀ y, (binSched 2 ε D).ServesAt ε D y) ∧
  (∀ U m n : ℕ, m ≤ n → (∀ j < m, binLead 2 ε D j ≤ U) →
    Filter.limsup ((binSched 2 ε D).avg U) Filter.atTop ≤
      ENNReal.ofReal ((n - m) * (1 / ε + 1 / 2) + (1 + ε) * D / 2 ^ n)) ∧
  ∀ U n : ℕ, Filter.limsup ((binSched 2 ε D).avg U) Filter.atTop ≤ ENNReal.ofReal
    (∑ j ∈ Finset.range n, ((binLead 2 ε D j - U).toNat : ℝ) / 2 ^ (j + 1) + ((D + ⌊ε * D⌋ - U : ℤ).toNat : ℝ) / 2 ^ n)

/-- At `ε = 1/4` and `U = 864,000`, every schedule that serves `D` holds at least `lo` far keys in the limit of the average over ever more views, and the
binary schedule at most `hi`. -/
def Row (D : ℕ) (lo hi : ℝ) : Prop :=
  (∀ (K : Type) (S : Sched K), S.Serves (1 / 4) D → ENNReal.ofReal lo ≤ Filter.liminf (S.avg 864000) Filter.atTop) ∧
  Filter.limsup ((binSched 2 (1 / 4) D).avg 864000) Filter.atTop ≤ ENNReal.ofReal hi

/-- **Numbers,** for delays up to `2^27` and up to `2^64` views. -/
def ClaimRow : Prop := Row (2 ^ 27) 28.7 34.41 ∧ Row (2 ^ 64) 176.7 200.95

end LowerBounds.Timelock.Far

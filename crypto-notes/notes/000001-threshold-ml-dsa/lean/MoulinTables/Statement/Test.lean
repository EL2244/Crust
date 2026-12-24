import MoulinTables.Statement.Numbers

/-! # Frazil: the claims on the tables, the coin and the verdict

These are the computed facts of section 1 and Lemmas 4 to 6 of proofs/frazil.md. The noise of variance `V_s` is a discrete Gaussian on the
integers around any real offset, which is the form that the proof of the theorem reads. -/
noncomputable section
namespace MoulinTables
open Common Finset Classical
open MoulinCores (Chal bits)
open scoped ENNReal

/-- **The masses fill their tables.** That they can be dealt into rows at the first 1 is not claimed. -/
def Totals : Prop := ∀ r : Row, ∑ j, r.wideMasses j = 2 ^ (r.t₁ + 3) ∧ ∑ j, r.narrowMasses j = 2 ^ 63 ∧ ∑ j, r.highMasses j = 2 ^ 44 * r.cells
/-- `-log₂ ε_E`. -/
def Row.tailBits : Row → ℝ | three => 43.6 | twoSmall => 43 | _ => 41.6
/-- **The tail of the coin** is geometric up to the last value of `E_hi`, and `E_lo` stays inside one cell. -/
def CoinTail : Prop := ∀ r : Row, (∀ E ∈ r.coin.support, E.1 < 2 ^ 22 / r.cells ∧ E.2 ≤ r.top) ∧ ∀ y : ℕ, y ≤ 2 ^ 22 / r.cells * r.top →
  |(r.coin.toOuterMeasure {E | y ≤ r.total E}).toReal / Real.exp (-(y * r.circle / 2 ^ 22)) - 1| ≤ bits r.tailBits

/-- The shifts that occur. -/
def ShortShift (ν : Pair) : Prop := ∑ i, ν.1 i ^ 2 + 12 * ∑ i, ν.2 i ^ 2 ≤ 3140 ^ 2 ∧ size ν.1 ≤ 196 ∧ size ν.2 ≤ 196
/-- **The key test and the filter bound the shift.** -/
def Shifts : Prop := ∀ (s : Pair) (c : Chal), size s.1 ≤ 4 → size s.2 ≤ 4 → KeyTest s → Fit c → ShortShift (shift c s)

/-- The errors of the known scaled pieces are within the margin. -/
def Face.Small {m : ℕ} (φ : Face m) : Prop := |φ.error| ≤ 10.9 * √(m + 1)
/-- **Lemma 4 in three rounds.** For all pieces `r̂_U` and uniform `υ_U` the errors are small but for `2^-340`, and then the known error is at most `η/L`. -/
def KnownErrors : Prop := ∀ m : ℕ, (∀ (a : Fin m → Fp) (e : Dial),
    (unif (Fin m → Fp)).toOuterMeasure {υ | ¬ Face.Small ⟨fun U => (a U, υ U), e⟩} ≤ .ofReal (bits 340)) ∧
  ∀ (r : Cover m) (φ : Face m) (c : Chal), Fit c → φ.Small → |knownError r φ c| ≤ margin m / Row.three.circle

/-- `θ_far` for a bound `ω₀` on `ω`. -/
def Row.farEnd (r : Row) (ω₀ : ℝ) : ℝ := r.top * r.circle / r.cells - r.level - ω₀ - bits 14
/-- `θ_top`. -/
def Row.topEnd (r : Row) : ℝ := r.level + r.k₀ * r.circle / r.cells - bits 14
/-- `ω₀` in three rounds. -/
def widest (m : ℕ) : ℝ := Row.three.circle / 128 + 2 * margin m
/-- The most seeds: those of 25 holders with 12 corrupt. -/
abbrev mostSeeds : ℕ := 5200300

/-- **Lemma 5 in three rounds.** Fix the challenge, the nonce with a true reply, the face of the kit, its hidden piece `a` and `D = T(c) + r̂`. The chance is over
the coin and the hidden `υ`. -/
def Verdict : Prop := ∀ (m : ℕ) (s : Pair) (c : Chal) (n : Nonce m) (φ : Face m) (a : Fp), m + 1 ≤ mostSeeds → Fit c → ShortShift (shift c s) →
  φ.Small → n.reply = (fun i => (product n.x s i : Short)) - ∑ U, n.known U - n.hidden →
  let r := Row.three; let D := statistic s n c + (Kit.mk φ (a, 0) 0).mask
  let rate := passRate n.toCover φ c D; let θ := logRatio r (shift c s) n.x; let ε := bits r.testBits
  let b := ((do pure (← unif Fp, ← r.coin) : PMF (Fp × ℕ × ℕ)).toOuterMeasure {y | (Kit.mk φ (a, y.1) y.2).Passes r (index m D)}).toReal
  (Real.exp (-r.level - widest m) ≤ rate ∧ rate ≤ Real.exp (-r.level)) ∧ (-r.farEnd (widest m) ≤ θ → b ≤ rate * Real.exp θ * (1 + ε) ∧
    (θ ≤ r.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
    (r.level - bits 15 ≤ θ → θ ≤ r.topEnd → rate * Real.exp (r.level - bits 14) * (1 - ε) ≤ b))

section Table
variable (r : Row) (ν : Pair) (o : Vec 5 ℝ × Vec 6 ℝ)
/-- The grid point of `x` plus noise of the variances `V_s`, around the offset `o`. -/
def smoothed (x : Pair) : PMF Pair :=
  indep₂ (fun i => gauss √r.smooth₁ (r.step₁ * x.1 i + o.1 i)) fun i => gauss √r.smooth₂ (r.step₂ * x.2 i + o.2 i)
def plainMass (z : Pair) : ℝ≥0∞ := mean r.table fun x => smoothed r o x z
def tiltedMass (z : Pair) : ℝ≥0∞ := mean r.table fun x => .ofReal (Real.exp (logRatio r ν x)) * smoothed r o x (z - ν)
/-- `N`. -/
def tiltTotal : ℝ := (mean r.table fun x => .ofReal (Real.exp (logRatio r ν x))).toReal
/-- The lack `λ₀`. -/
def lack (ω₀ : ℝ) : ℝ≥0∞ := mean r.table fun x => let θ := logRatio r ν x
  .ofReal (Real.exp θ - Real.exp (r.level - bits 14)) + if -r.farEnd ω₀ ≤ θ ∧ θ ≤ r.topEnd then 0 else .ofReal (Real.exp θ)
/-- A bound on `Ξ_256` at the shift `ν`. The last term covers the terms of second order. -/
def excess : ℝ := bits 82.7 * (∑ i, ν.1 i ^ 2 : ℤ) + bits 81 * (∑ i, ν.2 i ^ 2 : ℤ) + bits 80
end Table
/-- A bound on `ω₀` for each row, in two rounds at `p' ≥ 61`, and `p' ≥ 151` on the small row. -/
def Row.mostWide : Row → ℝ | three => 0.0294 | two => 0.5 | twoFine => 0.41 | twoSmall => 0.117

/-- `-log₂` of the chance of the far end. -/
def Row.farBits : Row → ℝ | two => 526 | twoFine => 700 | _ => 160

/-- **Lemma 6, for each shift.** -/
def TableBounds : Prop := ∀ (r : Row) (ν : Pair) (ω₀ : ℝ), ShortShift ν → ω₀ ≤ r.mostWide → |tiltTotal r ν - 1| ≤ bits 52 ∧
  (∀ o, ∑' z, tiltedMass r ν o z ^ (256 : ℝ) / plainMass r o z ^ (255 : ℝ) ≤ .ofReal (1 + 256 * (tiltTotal r ν - 1) + excess ν)) ∧
  excess ν ≤ bits 59.4 ∧ lack r ν ω₀ ≤ .ofReal (bits 68.1) ∧
  r.table.toOuterMeasure {x | logRatio r ν x < -r.farEnd ω₀} ≤ .ofReal (bits r.farBits)
/-- **Lemma 6, in the mean** over an admitted challenge from a uniform answer of the hash. -/
def MeanExcess : Prop := ∀ s : Pair, size s.1 ≤ 4 → size s.2 ≤ 4 → KeyTest s →
  mean (given ballLaw Admitted) (fun c => .ofReal (excess (shift c s))) ≤ .ofReal (bits 61.4)

/-- `Λ_α` at `α = 256`. -/
def Row.loss (r : Row) : ℝ :=
  let ε := bits r.testBits + bits 52 + 2 * bits 68.1 + bits 100; let rate := Real.exp (-r.level)
  1.01 * rate * (2 * bits 61.4 / 256 + bits 68.1 + 256 * ε ^ 2 * (1 + rate / (2 * (1 - rate))))

end MoulinTables

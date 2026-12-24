import MoulinCores.Statement.Numbers

/-! # Serac: the claims on the table, the coin and the verdict

These are the computed facts of section 1 and Lemmas 3 and 4 of proofs/serac.md. That file states Lemma 4 for a real normal
noise of variance `V_s`. Here this noise is a discrete Gaussian on the integers around any real offset, which is the form that the proof
of the theorem reads. -/
noncomputable section
namespace MoulinCores
open Common Finset Classical
open scoped ENNReal

/-- The three scales. -/
def Scale (k : ℕ) : Prop := k = 320 ∨ k = 384 ∨ k = 480
/-- `2^-x`. -/
def bits (x : ℝ) : ℝ := 2 ^ (-x)

/-- An alias table: a uniform index names one of `n + 1` cells, and `t` fair bits keep it or take its alias. -/
def aliasDraw {n : ℕ} (t : ℕ) (keep : Fin (n + 1) → ℕ) (other : Fin (n + 1) → Fin (n + 1)) : PMF (Fin (n + 1)) := do
  let j ← unif (Fin (n + 1)); let u ← unif (Fin (2 ^ t))
  pure (if u.val < keep j then j else other j)
/-- **Alias tables draw the masses.** Integer masses on `n + 1` cells that total `(n + 1) 2^t` have an alias table. The masses of the
nonce and of the digits of the coin have such totals, those of its top bit total `2^47`, and the magnitudes above 28 have no mass. -/
def Alias : Prop :=
  (∀ (n t : ℕ) (w : Fin (n + 1) → ℕ), ∑ j, w j = (n + 1) * 2 ^ t → ∃ keep other, aliasDraw t keep other = byMass w) ∧
  ∑ m, magnitudes m = 32 * 2 ^ 60 ∧ (∀ m : Fin 32, magnitudes m = 0 ↔ 28 < m.val) ∧
  ∀ k, Scale k → (∀ i, ∑ j, digitMasses k i j = 16 * 2 ^ 47) ∧ ∑ j, topMasses k j = 2 ^ 47

/-- **The tail of the coin** is geometric within `1 ± 2^-43.2` up to `2^40`, and the coin stays under `2^40 + 2^29`. -/
def CoinTail : Prop := ∀ k, Scale k → (∀ E ∈ (coin k).support, E < 2 ^ 40 + 2 ^ 29) ∧ ∀ y : ℕ, y ≤ 2 ^ 40 →
  |((coin k).toOuterMeasure {E | y ≤ E}).toReal / Real.exp (-(y * circle k / 2 ^ 41)) - 1| ≤ bits 43.2

/-- The shifts that occur: norm at most `ν₀ = 843`, and entries of size at most `β = 196`. -/
def ShortShift (ν : Vec 5 ℤ) : Prop := ∑ i, ν i ^ 2 ≤ 843 ^ 2 ∧ size ν ≤ 196
/-- **The key test and the filter bound the shift.** -/
def Shifts : Prop := ∀ (s₁ : Vec 5 ℤ) (c : Chal), size s₁ ≤ 4 → KeyTest s₁ → Fit c → ShortShift (scale c s₁)

/-- `θ_far`. -/
def farEnd (k : ℕ) : ℝ := 30 * circle k / 64 - level k - bits 16
/-- `θ_top`. -/
def topEnd (k : ℕ) : ℝ := level k + 63 * circle k / 4096 - bits 16
/-- `ε_t`. -/
def testError : ℝ := bits 41.5

/-- **Lemma 3 (the verdict).** Fix the challenge, the nonce with a true reply, the pieces of the kit and `D = T(c) + r̂`. Over the coin, a pass
has the chance `p̄ exp θ`, within `1 ± ε_t` and inside the stated range of `θ`. -/
def Verdict : Prop := ∀ (k : ℕ) (s₁ : Vec 5 ℤ) (c : Chal) (n : Nonce) (known : Pieces Fp) (hidden : Fp), Scale k → Fit c →
  ShortShift (scale c s₁) → n.reply = (fun i => (cross n.x s₁ i : Short)) - ∑ U, n.known U - n.hidden →
  let D := statistic k s₁ n c + (Kit.mk known hidden 0).mask
  let ω := circle k * slack k n.toCover known c D
  let rate := passRate k n.toCover known c D
  let θ := logRatio k (scale c s₁) n.x
  let b := ((coin k).toOuterMeasure {E | (Kit.mk known hidden E).Passes k D}).toReal
  (-bits 17 ≤ ω ∧ ω ≤ circle k / 64 + bits 17) ∧ (-farEnd k ≤ θ → b ≤ rate * Real.exp θ * (1 + testError) ∧
    (θ ≤ level k - bits 16 → rate * Real.exp θ * (1 - testError) ≤ b) ∧
    (θ ≤ topEnd k → min 1 (rate * Real.exp θ) * (1 - testError) ≤ b))

section Table
variable (k : ℕ) (ν : Vec 5 ℤ) (o : Vec 5 ℝ)
/-- The grid point of `x` plus noise of variance `V_s`, around the offset `o`. -/
def smoothed (x : Vec 5 ℤ) : PMF (Vec 5 ℤ) := each _ fun i => gauss √(smoothing k) (stepSize k * x i + o i)
/-- `𝒬'`, the smoothed table. -/
def plainMass (z : Vec 5 ℤ) : ℝ≥0∞ := mean table fun x => smoothed k o x z
/-- The smoothed table, tilted by `exp θ` and shifted by `ν`. Its ratio to `plainMass` is `ℓ`. -/
def tiltedMass (z : Vec 5 ℤ) : ℝ≥0∞ := mean table fun x => .ofReal (Real.exp (logRatio k ν x)) * smoothed k o x (z - ν)
/-- `N`. -/
def tiltTotal : ℝ := (mean table fun x => .ofReal (Real.exp (logRatio k ν x))).toReal
/-- The lack `λ₀`. -/
def lack : ℝ≥0∞ := mean table fun x => let θ := logRatio k ν x
  .ofReal (Real.exp θ - Real.exp (level k - bits 16)) + if -farEnd k ≤ θ ∧ θ ≤ topEnd k then 0 else .ofReal (Real.exp θ)
end Table

/-- **Lemma 4 (the table).** The second bound says `Ξ_α ≤ α² 2^-81.5`. -/
def TableBounds : Prop := ∀ (k : ℕ) (ν : Vec 5 ℤ), Scale k → ShortShift ν → |tiltTotal k ν - 1| ≤ bits 69.5 ∧
  (∀ (o : Vec 5 ℝ) (α : ℝ), 2 ≤ α → α ≤ 1024 → ∑' z, tiltedMass k ν o z ^ α / plainMass k o z ^ (α - 1) ≤
    .ofReal (1 + α * (tiltTotal k ν - 1) + α ^ 2 * bits 81.5)) ∧
  lack k ν ≤ .ofReal (bits 68.7) ∧ table.toOuterMeasure {x | logRatio k ν x < -farEnd k} ≤ .ofReal (bits 167)

/-- `Λ_α`, with the bounds of Lemmas 3 and 4 in place. -/
def loss (k : ℕ) (α : ℝ) : ℝ :=
  let ε := testError + bits 69.5 + 2 * bits 68.7 + bits 100; let rate := Real.exp (-level k + bits 17)
  1.01 * (2 * α * bits 81.5 + bits 68.7 + α * ε ^ 2 * (1 + rate / (2 * (1 - rate))))

/-! ## Two facts behind the model -/
/-- **The arc.** If `n` is `X` modulo `q`, then `(X - n)/q` is `X - n` modulo 16. -/
def Arc : Prop := ∀ X n : ℤ, (q : ℤ) ∣ X - n → (((X - n) / q : ℤ) : ZMod 16) = X - n
/-- **Weighted points.** Values lie in `V` and points in `R`, and `pr` is linear over `V` and fixes it. Let the points of `f` holders `C⁺ ⊇ C` be
named, and let `L` be weights among `S` for the degree `f`. Then each signer's weighted point is `λ_j x + b_j` for the value `x`, where `λ` and `b`
do not read `x`, and the `λ_j` of the signers outside `C` sum to 1. -/
def Points : Prop := ∀ (V R ι : Type) [CommRing V] [CommRing R] [Algebra V R] (pr : R →ₗ[V] V) (pos L named : ι → R) (f : ℕ)
  (S C C' : Finset ι), pr 1 = 1 → C ⊆ C' → #C' = f → (∀ l ∈ C', IsUnit (pos l) ∧ ∀ l' ∈ C', l ≠ l' → IsUnit (pos l - pos l')) →
  (∀ F : Polynomial R, F.natDegree ≤ f → ∑ j ∈ S, L j * F.eval (pos j) = F.eval 0) →
  ∃ unit base : ι → V, ∑ j ∈ S \ C, unit j = 1 ∧ ∀ (x : V) (F : Polynomial R), F.natDegree ≤ f → F.eval 0 = algebraMap V R x →
    (∀ l ∈ C', F.eval (pos l) = named l) → ∀ j ∈ S, pr (L j * F.eval (pos j)) = unit j * x + base j

end MoulinCores

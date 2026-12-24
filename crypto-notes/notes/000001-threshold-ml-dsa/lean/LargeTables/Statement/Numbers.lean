import MoulinTables.Statement.Test

/-! # Frazil for large groups: the number, the kit and the verdict

This file follows proofs/frazil-large.md. Tables, key test, filter, coin and Pick are those of row 3 of Frazil
(MoulinTables). The number of the test lies in the integers modulo 2^64, and no piece is scaled, so the rate reads no rounding error that the
adversary knows. All maps here are
functions of values. -/
noncomputable section
namespace LargeTables
open Common Common.Negacyclic Finset Classical MoulinTables
open MoulinCores (Chal nearest bits)

/-- The ring of the number. -/
abbrev Long := ZMod (2 ^ 64)
/-- g', the integer nearest to 2^64/2k₁q. -/
def gain : ℕ := nearest (2 ^ 64 / (2 * Row.three.k₁ * q))
/-- The integer for 2^64 Λ'/L, rounded up, with Λ' = Λ + 2^-30. -/
def lead : ℕ := ⌈2 ^ 64 * (Row.three.level + bits 30) / Row.three.circle⌉₊
/-- The margin η = Λ' - Λ, after this rounding. -/
def margin : ℝ := Row.three.circle * lead / 2 ^ 64 - Row.three.level
/-- ω₀ = L/G + 2η. -/
def widest : ℝ := Row.three.circle / 128 + 2 * margin

/-- A kit: the number o of 64 bits, the number U of 20 bits and the coin (E_lo, E_hi). -/
structure Kit where (o : Long) (dither : Fin (2 ^ 20)) (coin : ℕ × ℕ)
namespace Kit
/-- The three parts are independent. -/
def law : PMF Kit := do pure ⟨← unif Long, ← unif (Fin (2 ^ 20)), ← Row.three.coin⟩
variable (κ : Kit)
/-- ρ = o - 2^22 U - 2^42 E_lo. -/
def mask : Long := κ.o - 2 ^ 22 * κ.dither.val - 2 ^ 42 * κ.coin.1
/-- The cell: the top seven bits of o. -/
def cell : ℕ := κ.o.val / 2 ^ 57
/-- The verdict bit b_j. The difference of cells is lifted to [k₀ - G + 1, k₀] = [-123, 4]. -/
def Passes (j : ℤ) : Prop := 0 ≤ (κ.cell - j - 5) % 128 - 123 + κ.coin.2
end Kit
/-- T'(c) = 2^47 ⟨c, u⟩ + g' ⟨c c*, Γ⟩, for the key s and the nonce x. -/
def statistic (s x : Pair) (c : Chal) : Long := (2 ^ 47 * ∑ i, c i * product x s i + gain * ∑ i, mul c (conj c) i * gram s i : ℤ)
/-- The index j₀(D) = ⌈G (D/2^64 + Λ'/L)⌉, before it is reduced. -/
def index (D : Long) : ℤ := ⌈((D.val + lead : ℕ) : ℚ) / 2 ^ 57⌉
/-- p̄ = exp(-Λ - ω). It reads D only. The last term is half a step of the grid 2^22. -/
def passRate (D : Long) : ℝ := Real.exp (-(Row.three.circle * (index D / 128 - D.val / 2 ^ 64 + bits 43)))

/-- **The two integers,** g' and the one for 2^64 Λ'/L, are those that the specification prints. -/
def Constants : Prop := gain = 2132919163 ∧ lead = 6588621948905050795

/-- **Lemma 3.** The number D = T'(c) + ρ of a new kit is uniform and independent of U and E. Given D, the chance of a pass over U and E
follows the rate within ε_t = 2^-40.4. -/
def Verdict : Prop := ∀ (s x : Pair) (c : Chal), Fit c → ShortShift (shift c s) →
  let at' (D : Long) (U : Fin (2 ^ 20)) (E : ℕ × ℕ) : Kit := ⟨D - statistic s x c + 2 ^ 22 * U.val + 2 ^ 42 * E.1, U, E⟩
  (Kit.law.map fun κ => (statistic s x c + κ.mask, κ)) =
    (do let D ← unif Long; pure (D, at' D (← unif (Fin (2 ^ 20))) (← Row.three.coin))) ∧ ∀ D : Long,
  let r := Row.three; let rate := passRate D; let θ := logRatio r (shift c s) x; let ε := bits 40.4
  let b := ((do pure (at' D (← unif (Fin (2 ^ 20))) (← r.coin)) : PMF Kit).toOuterMeasure {κ | κ.Passes (index D)}).toReal
  (Real.exp (-r.level - widest) ≤ rate ∧ rate ≤ Real.exp (-r.level)) ∧ (-r.farEnd widest ≤ θ → b ≤ rate * Real.exp θ * (1 + ε) ∧
    (θ ≤ r.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
    (r.level - bits 15 ≤ θ → θ ≤ r.topEnd → rate * Real.exp (r.level - bits 14) * (1 - ε) ≤ b))

/-- **The far end** has chance under 2^-166 for each shift that occurs. -/
def FarEnd : Prop := ∀ ν : Pair, ShortShift ν →
  Row.three.table.toOuterMeasure {x | logRatio .three ν x < -Row.three.farEnd widest} ≤ .ofReal (bits 166)

/-- Λ_α at α = 256, with ε_t = 2^-40.4. -/
def loss : ℝ :=
  let ε := bits 40.4 + bits 52 + 2 * bits 68.1 + bits 100; let rate := Real.exp (-Row.three.level)
  1.01 * rate * (2 * bits 61.4 / 256 + bits 68.1 + 256 * ε ^ 2 * (1 + rate / (2 * (1 - rate))))

end LargeTables

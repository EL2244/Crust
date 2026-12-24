import Common.Hardness
import Moulin.Statement.Field
import Moulin.Statement.Nonce
/-! # The rejection test of Moulin

Gaussian rejection accepts the shifted nonce `x + ν` with probability in proportion to `exp θ`, where
`θ = -(2 ⟨x, ν⟩ + ‖ν‖²)/(2 σ_x²)` and `ν = 2 g c s`. The parties hold `u = ∑ g x s*` and `Γ = ∑ g² s s*` before the message,
so `6 σ_x² θ` is a public linear form in them once `c` is known. They open `v = 6 σ_x² θ + E + r` modulo `P`, for a nearly
exponential `E` and a uniform mask `r`. The accept bit `b` reads only the top bits of `r`. -/
noncomputable section
namespace Moulin
open Common Finset Classical

/-- A polynomial of degree below 256 over the integers, read modulo `X^256 + 1`. -/
abbrev Poly := Fin 256 → ℤ
def Poly.mul (a b : Poly) (k : Fin 256) : ℤ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
/-- The conjugate `a* = a(X⁻¹)`. -/
def Poly.conj (a : Poly) (m : Fin 256) : ℤ := if m = 0 then a 0 else -a (-m)
/-- Element `i` of a vector of polynomials. -/
def elt {n : ℕ} (v : Vec n ℤ) (i : Fin n) : Poly := fun k => v (finProdFinEquiv (i, k))
/-- The sum of `f` over the coefficients 1 to 127. A product `a a*` is fixed by its coefficients 0 to 127. -/
def sides (f : Poly) : ℤ := ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, f k

/-- The parameters that depend on the number of signers: the scales `g₁, g₂`, the window `[W_lo, W_hi)` and the bound
`B` on `‖ν‖/σ_x`. The pairs `d₁, d₂` fix the widths of the dither on the two parts. -/
structure Row where (g₁ g₂ lo hi : ℕ) (B : ℝ) (d₁ d₂ : ℕ × ℕ)
/-- The row for up to 40 signers. -/
def Row.small : Row := ⟨5, 20, 1341888974713, 10705314658420, 0.0522628174429894,
  (20, 715 * 2 ^ 44), (19, 925 * 2 ^ 41)⟩
/-- The row for 41 to 128 signers. -/
def Row.large : Row := ⟨6, 24, 1608560234020, 10207528307714, 0.0627158298003614,
  (20, 658 * 2 ^ 44), (19, 754 * 2 ^ 41)⟩
variable (ρ : Row)

/-- `a ∑ x₁ s₁* + b ∑ x₂ s₂*`, summed over the 5 and the 6 elements of the two parts. -/
def paired (a b : ℤ) (x s : Pair) : Poly := fun k =>
  a * ∑ j, (elt x.1 j).mul (elt s.1 j).conj k + b * ∑ j, (elt x.2 j).mul (elt s.2 j).conj k
/-- `u = ∑ g x s*`. -/
def cross (x s : Pair) : Poly := paired ρ.g₁ ρ.g₂ x s
/-- `Γ = ∑ g² s s*`. -/
def gram (s : Pair) : Poly := paired (ρ.g₁ ^ 2) (ρ.g₂ ^ 2) s s
/-- The key test, on `Γ/g₁² = ∑ s₁ s₁* + 16 ∑ s₂ s₂*`. Both rows have `g₂ = 4 g₁`, so one test serves both. -/
def KeyTest (s : Pair) : Prop := paired 1 16 s s 0 ≤ 181888 ∧ sides (paired 1 16 s s · ^ 2) ≤ 3184000000
/-- The filter on a challenge. -/
def Filter (c : Poly) : Prop := sides (c.mul c.conj · ^ 2) ≤ 1250
/-- The challenges that an attempt can use: outputs of SampleInBall that pass the filter. -/
def Challenge := {c : Poly // (∃ o, c = sampleInBall o) ∧ Filter c}
/-- The shift `ν = 2 g c s`. -/
def shift (c : Poly) (s : Pair) : Pair := (fun k => 2 * ρ.g₁ * scale c s.1 k, fun k => 2 * ρ.g₂ * scale c s.2 k)
/-- The linear form that the parties evaluate on their shares of `u` and `Γ`. -/
def linearForm (c u Γ : Poly) : ℤ :=
  -12 * (∑ i, c i * u i + c.mul c.conj 0 * Γ 0 + 2 * sides fun i => c.mul c.conj i * Γ i)

/-! ## The noise `E` -/
/-- The binary digits of an exponential variable are independent. Digit `31 + i` of `E` is set if a uniform number of
46 bits lies below threshold `i`, and the top digit, of weight `2^42`, takes the values 0 to 2 by two thresholds. -/
def threshold : Fin 13 → ℕ := ![35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
  34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763,
  2514429550063]
/-- The randomness of `E`: twelve numbers of 46 bits, and four numbers of 31 bits given by their bits. -/
abbrev Coin := (Fin 12 → Fin (2 ^ 46)) × (Fin 124 → Bool)
/-- `E`: the digits above `2^31`, plus four uniform numbers below `2^31` that smooth the steps between them. -/
def Coin.E (u : Coin) : ℕ :=
  let below (i : Fin 12) (k : Fin 13) : ℕ := if (u.1 i).val < threshold k then 1 else 0
  ∑ i : Fin 11, 2 ^ (31 + i.val) * below i.castSucc (i.castLE (by decide)) + 2 ^ 42 * (below 11 11 + below 11 12) +
    ∑ j, 2 ^ (j.val % 31) * (u.2 j).toNat

/-! ## The accept bit -/
/-- Cell `j` holds the values `r'` with `⌊r'/2^37⌋ = j`, below `P`. The opened `v` admits the cell if `v - r'` lies in the
window for all of them. There are 120 cells. -/
def Admitted (v : Fp) (j : ℕ) : Prop :=
  let first : ℕ := 2 ^ 37 * j; let last : ℕ := min (first + 2 ^ 37) P - 1
  ρ.lo ≤ (v - last).val ∧ (v - last).val ≤ (v - first).val ∧ (v - first).val < ρ.hi
/-- `b = 1` just when `v` admits the cell of the mask `r`. -/
def Accepts (v r : Fp) : Prop := Admitted ρ v (r.val / 2 ^ 37)
/-- The probability of `b = 1` given the opened `v`, when the linear form has the value `y`. The mask is uniform, so `v`
is uniform and independent of `y` and `E`, and `r = v - y - E`. -/
def acceptChance (v : Fp) (y : ℤ) : ℝ := ((unif Coin).toOuterMeasure {u | Accepts ρ v (v - (y + u.E))}).toReal
/-- The constant `C` with `Pr[E = y] ≈ C exp(-λ y)` for `4 · 2^31 ≤ y < 3 · 2^42` and `λ = 1/(6 σ_x²)`: the chance that all
ideal digits are 0, times the mean of `exp(λ n)` over the smoothing sum `n`, over the step `2^31`. -/
def density : ℝ :=
  let lam : ℝ := 1 / (6 * variance); let top := Real.exp (-(lam * 2 ^ 42))
  (∏ i : Fin 11, (1 - 1 / (1 + Real.exp (lam * 2 ^ (31 + i.val))))) * (1 / (1 + top + top ^ 2)) *
    ((∑ n : Fin (2 ^ 31), Real.exp (lam * n.val)) / 2 ^ 31) ^ 4 / 2 ^ 31
/-- `p₀(v)`, the public probability of acceptance: that of an exactly exponential `E` at `θ = 0`. It reads no key. -/
def publicChance (v : Fp) : ℝ :=
  density * ∑ y : Fp with Accepts ρ v (v - y), Real.exp (-(y.val : ℝ) / (6 * variance))
end Moulin

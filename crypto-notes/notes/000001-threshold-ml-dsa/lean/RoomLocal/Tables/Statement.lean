import RoomLocal.Tables.Statement.Rows
import RoomLocal.Statement.Lift
/-! # The tables: the premise `Figures`, the figures of the rows, and the costs of an accept bit and a release

`RowsFit` holds the ranges on cells, attempts, variances and the sampler's bits, and the width of the hidden sum. `Figures` is the premise on a table for one
count of honest signers: the table as a rule of the masked-sum theorem (Theorem 1 of `proofs/moment-matching.md`), at the error `2⁻⁵⁷` of a score and
with the sharper damping at `γ` (Lemma 3 of `proofs/all-live.md`).
`Tables` says that each stored table meets it at each count that a session can have, within the stored figures. `Costs` joins `Figures` with `ShortShift`, `RuleOnIntegers` and the
masked-sum theorem, for a good matrix, exact nonces, rounded normal pads, uniform coins, independent signers and one common challenge. `Lost` is arithmetic on the core term
`Row.carried`, and bounds no forger.

*Left out.* Games of forgery with their bounds, and a step to MLWE at the width 2.7. In `Costs`: that the rests split with a known `ô` (on the ramp, Lemma 9 (b)
of `proofs/rime-wider.md`), and the sum
of the costs over `2 Q_s` releases and `n Q_a` bits. In `Lost`: all additive terms of a bound on forgery, the `2⁻³⁷⁶` of `Lift` among them, with the factors
inside them, and the count `R` of runs. There
1.03 for `π⁻¹`, where `π` is the chance that a draw of the dealer is kept, is a sampled figure, and `2⁻¹⁰¹`, `2^(-92.43)` and `2^(-118.1)` are written in as
numbers that no claim here derives. Also the width of the hidden sum on a family of holder sets, the size of
`λ`, the common piece of an honest pair, bounded integers in KeyCheck and Accept, the rate of
failed key checks and the prices of signing. The orders are the stored integers. -/
noncomputable section
namespace RoomLocal
open Classical Common Finset Real
open scoped ENNReal
open AllLive (Filter shift εs es Xi sharpL sharpLD)
open MomentMatching (Rule Env XiData XiOK D0 fF pr)
open Rime.Lemmas.Sampler (ladder)

/-- The pass rate `p_a` of a table, at a standard normal score. -/
def Test.p (t : Test) : ℝ := pr t.W
/-- The premise on a table, for `g` honest signers at the order `α`. -/
structure Figures (t : Test) (g : ℕ) (α : ℝ) where
  (ψ : Rule) (E : Env ψ.ψ (1 / 2 ^ 57)) (X : XiData)
  rule : ψ.ψ = t.W
  rate : 0 < t.p ∧ t.p < 1
  band : D0 t.B ψ E ≤ 0.4
  main : sharpL t.γ g t.B ψ + sharpLD t.γ g t.B ψ E / 2 ≤ 1
  tails : XiOK g t.B ψ E X
/-- The bound `Ξ(g)`, and the cost `f_F` of an accept bit. -/
def Figures.release {t g α} (F : Figures t g α) : ℝ≥0∞ := Xi t.γ g εs α t.B F.ψ F.E F.X
def Figures.bit {t g α} (F : Figures t g α) : ℝ := fF α (1 / t.p) (D0 t.B F.ψ F.E) εs
namespace Row
variable (r : Row)
/-- The signers of a session: `T` on the ramp and `N` otherwise. At least `n - f` of them are honest. -/
def n : ℕ := if r.kind = 1 then r.T else r.N
/-- `Ξ*` at the upper end of its stored value. -/
def Ξ : ℝ := 2 ^ (-(r.xi : ℝ) / 10 + 0.05)
/-- The variance that the hidden sum must keep, in squared steps. -/
def keeps : ℚ := 2 ^ 20 * if r.width = .wide then 36 else 2.7 ^ 2 + 1 / 2 ^ 18
/-- The variance `ϱ²` of the hidden sum beside `f'` corrupt parties, by the formula of Lemma 3 of `proofs/rime-wider.md` on a ramp with all holder sets and
groups of three, and by that of `CorrelatedParts.hiddenVector` on correlated parts.
On correlated parts it is right at `f' = T - 1` only. No claim here ties it to a distribution. -/
def hiddenVariance (f' : ℕ) : ℚ := let g := r.N - r.T + 1
  if r.kind = 1 then 1 / (1 / ((r.N - f').choose g * r.v₁) + (g.choose 3) ^ 2 / ((r.N - f').choose 3 * r.v₂))
  else g ^ 2 / (1 / r.v₁ + f' / r.v₂) + g * r.v₂
/-- `n_V`, the count of hidden vectors drawn for a key, with no corrupt party, for 30,000 holder sets and groups of two in the family. -/
def drawn : ℕ := if r.kind ≠ 1 then r.N + 1 else if r.family then 30000 + r.N.choose 2 else r.N.choose (r.N - r.T + 1) + r.N.choose 3
end Row

/-- **The ranges and the width**, on each row. On the 18 rows with neither a family of holder sets nor stock pieces the width lies between `ρ` and 100, on the
ramp for each count of corrupt parties up to `f` and on correlated parts at `f = T - 1`,
and its square lies within 0.01% of `ρ²` at `f`. Each table has one entry of at most `2⁶³` for each cell. -/
def RowsFit : Prop := rows.length = 23 ∧ ∀ r ∈ rows, let fair (v : ℕ) := (ladder v 1).sum
  r.bits ∈ [7, 8, 9] ∧ r.K < 2 ^ 16 ∧ V₀ < r.test.V ∧ 0 < r.test.bnd ∧ 0 < r.test.m ∧ 2 ≤ r.α ∧ r.N ≤ 64 ∧ 2 ≤ r.n - r.f ∧ (if r.kind = 1 then 2 * r.f < r.T else r.f + 1 = r.T ∧ r.T < r.N) ∧
  5 * r.test.V ≤ 496 * 4 ^ 12 ∧ 2289 + 20 * fair (5 * r.test.V) + 24 * fair (4 * r.test.V) ≤ 5440 ∧ 2289 + 20 * fair (2 ^ 31) + 24 * fair 1 ≤ 5440 ∧ r.drawn ≤ 2 ^ 22 ∧
  (r.kind ≠ 3 → (∀ v ∈ [r.v₁, r.v₂], 1 ≤ v ∧ v ≤ 496 * 4 ^ 12 ∧ 2289 + 44 * fair v ≤ 5440) ∧ (r.family = false → r.hiddenVariance r.f ≤ 1.0001 * r.keeps ∧
    ∀ f' ≤ r.f, (r.kind = 1 ∨ f' = r.f) → r.keeps ≤ r.hiddenVariance f' ∧ r.hiddenVariance f' ≤ 2 ^ 20 * 100 ^ 2)) ∧
  r.test.tab.length = 20 * r.test.m + 2 ∧ ∀ x ∈ r.test.tab, x ≤ 2 ^ 63
/-- **The tables.** The pass rate is the stored one, and for each count of honest signers from `n - f` to `n` the table meets `Figures` at the stored order,
with `Ξ ≤ Ξ*` and `f_F ≤ 2⁻⁹⁰`. -/
def Tables : Prop := ∀ r ∈ rows, |r.test.p - r.rate / 10 ^ 4| ≤ 0.00005 ∧
  ∀ g ∈ Icc (r.n - r.f) r.n, ∃ F : Figures r.test g r.α, F.release ≤ .ofReal r.Ξ ∧ F.bit ≤ 1 / 2 ^ 90

/-! ## The costs of an accept bit and a release -/
section
variable (t : Test) (D : ℕ) (A : Mat) (c : Rime.Challenge)
/-- A nonce given its image `w`, with its accept bit on the rest `x`. -/
def tested (x : Pair) (w : Vec 6 Fq) : PMF (Pair × Bool) := do
  let y ← given t.nonce (Common.image A · = w); let pad ← rounded; let coin ← unif (Rime.B 8)
  pure (y, t.accept D y (shift c x) pad coin)
/-- `Z = ∑ ȳᵢ + c s`, given the images and that all `g` honest signers accept. -/
def released {g : ℕ} (x : Fin g → Pair) (w : Fin g → Vec 6 Fq) (s : Pair) : PMF Pair :=
  (each g fun i => given (tested t D A c (x i) (w i)) (·.2 = true)).map fun y => ∑ i, (y i).1 + shift c s
/-- The Gaussian of covariance `g Σ` around `-c ô / D` on the coset of `u`. -/
def target (g : ℕ) (o : Pair) (u : Vec 6 Fq) : PMF Pair :=
  given (Ladder.gaussAt √(g * (5 * t.V)) √(g * (4 * t.V)) (fun j => -(shift c o).1 j / D, fun j => -(shift c o).2 j / D)) (Common.image A · = u)
/-- A coin that shows true with the chance `p_a`. -/
def Test.coin : PMF Bool := MomentMatching.coin (.ofReal t.p)
end
/-- **An accept bit and a release**, for each table with figures `F`, a good matrix, a challenge that passes the filter and rests that pass KeyCheck. The Rényi sum of a bit against the coin is at
most `1 + f_F`. If the rests of `g ≥ 2` honest signers sum to `D s + ô`, for any vector `ô`, that of `Z` against the target, which reads `ô` and the image of `s`, is at most `1 + Ξ(g)`.
`Ξ(g)` may be infinite, and only the claims on the stored tables bound it. -/
def Costs : Prop := ∀ (t : Test) (g D : ℕ) (α : ℝ) (F : Figures t g α) A o, V₀ < t.V → 0 < t.bnd → 0 < t.m → 0 < D → 2 ≤ α → Good A →
  Filter (sampleInBall o) → let c := sampleInBall o
  (∀ x w, t.KeyCheck D x → renyi α ((tested t D A c x w).map (·.2)) t.coin ≤ 1 + .ofReal F.bit) ∧
  ∀ (x : Fin g → Pair) w s o', 2 ≤ g → (∀ i, t.KeyCheck D (x i)) → ∑ i, x i = D • s + o' →
    renyi α (released t D A c x w s) (target t D A c g o' (∑ i, w i + scale c (Common.image A s))) ≤ 1 + F.release

/-! ## Bits lost -/
namespace Row
variable (r : Row)
/-- `Q_a` at `Q_s = 2⁶⁴`. -/
def qa : ℝ := r.K * 2 ^ 64
/-- `Λ_s`, for `n_V ≤ 2²²`. -/
def Λs : ℝ := r.n * r.qa * (2820 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 118) + 2 ^ 22 * (2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)) +
  (2560 * r.n ^ 2 * 2 ^ 64 + 768 * r.N ^ 2) * 2 ^ (-105.1 : ℝ)
/-- The bound of the step to MLWE at the advantage `x` in all, with `2⁻¹⁰¹` for `Λ_emb` and for `2816 λ`, and the order 1,116 for the lift. -/
def ending (x : ℝ) : ℝ := match r.width with
  | .narrow => (1 + 1 / 2 ^ 14) * exp (1 / 2 ^ 101) * x
  | .wide => exp (1 / 2 ^ 101) * (RoomLocal.K 6 1116).toReal ^ (1 / 1116 : ℝ) * x ^ (1 - 1 / 1116 : ℝ)
  | .stock => x
/-- The factors and powers of the core term, less the count `R` of runs, on the advantage `x`, for values `ξ` of `Ξ*` and `φ` of `f_F`, with 1.03 for `π⁻¹`. The term `α (e_s - 1)` is
the ramp's and only raises the bound on kinds 2 and 3. `K` is that of the longest session. -/
def carried (ξ φ x : ℝ) : ℝ := let Λ := 2 * 2 ^ 64 * ξ + r.n * r.qa * (φ + r.α * (es - 1))
  (if r.kind = 1 then 1 else 1.03) * exp r.Λs * (exp (Λ / r.α) * (es ^ ((r.n + 2) * r.qa) * r.ending x) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ)
end Row
/-- **The bits lost.** Some values that bound `Ξ` and `f_F` at all counts give at most the stored loss plus 0.01 bit, at an advantage of `2⁻¹²⁸`. -/
def Lost : Prop := ∀ r ∈ rows, ∃ ξ φ : ℝ, (∀ g ∈ Icc (r.n - r.f) r.n, ∃ F : Figures r.test g r.α, F.release ≤ .ofReal ξ ∧ F.bit ≤ φ) ∧
  r.carried ξ φ (1 / 2 ^ 128) ≤ 2 ^ ((r.lost + 1 : ℝ) / 100) / 2 ^ 128
end RoomLocal

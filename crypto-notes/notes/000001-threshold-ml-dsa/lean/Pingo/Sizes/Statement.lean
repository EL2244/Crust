import Common.Lattice
import Common.Tools.GaussTheta

/-! # Pingo with helpers: the hidden sum, with estimates of several sizes and a centre

The paragraph "The hidden sum" in the proof of Lemma 1 of `proofs/glaze-helpers-whole.md`, and the columns of its Table 2 that
this paragraph reads. Fix the set of `f` parties around the corrupt ones (static corruption), and number the `X = N - f` other
parties. Each group of `g'` of them holds a hidden piece. Each group of a listed size has a *bare estimate*: the hidden pieces that all its members
hold, plus a noise. With a *centre*, the empty group has one too, and its noise is the sum of one draw for each of the `X`
parties. Given all bare estimates, the sum of the hidden pieces is nearly a discrete Gaussian of variance `ϱ²` and centre `m(y)`.

**Model.** One coefficient, in steps of `2⁻¹⁰`, with exact and independent draws on all integers. On teams and on pairs and a
triangle no estimate stands and only the number of hidden pieces counts, so these keys are read as `g' = 1` among as many parties
as there are hidden pieces. That `n - f` teams, or one piece of pairs and a triangle, stay hidden is step 4 in the proof of Lemma 1 of `proofs/glaze-helpers-whole.md`.

**The figure.** The part of `Λ_emb` that is proved here is at most `2^-2,000,000`. The figure `2^-101.3` comes from the term
`2816 · 2^-112.8` alone, which pays for the rounding in the reduction. It is added as a number, and `Ramp.Columns` shows what it covers.

**Not covered.** The rest of Lemma 1: steps 1 to 6 of key generation, the step from a deal to the bare estimates, and stock
pieces. The sampler, whose draws are bounded: `proofs/glaze-helpers-whole.md` pays `Λ_K < 2^-73.9` for it, a larger loss, and the count of draws below
serves that term only. The reduction to MLWE: `ϱ² ≥ ρ²` is the premise of the reduction in `proofs/pingo-keys.md` (Lemma 3), and no claim joins these rows
to MLWE. `Ramp.Embeds` has one size and no centre, and at the widths of `proofs/glaze-helpers-whole.md` it asks 18 squared steps above `ρ²`, which the eight
keys with no estimate lack. The columns `g`, `L`, weights, rest, whole key, seeds and bytes are not read. -/
noncomputable section
namespace Pingo.Sizes
open Classical Finset Real Common
open scoped ENNReal

/-- `ϑ(x) = 2 Σ_{k ≥ 1} exp(-2π² x k²)`. It is read at positive `x` only, and it is 0 by convention elsewhere. -/
def theta (x : ℝ) : ℝ := Gauss.delta √x

/-- The numbers for one coefficient: `X`, `g'` (the field `g`), the listed sizes, the variances `v` and `w_s`, and `w₀` if there is a centre. -/
structure Key where
  (X g : ℕ)
  sizes : Finset ℕ
  v : ℝ
  w : ℕ → ℝ
  centre : Option ℝ

namespace Key
variable (K : Key)

/-- The listed sizes, and 0 with a centre. -/
def listed : Finset ℕ := if K.centre.isSome then insert 0 K.sizes else K.sizes
/-- `w_s`, where `X w₀` stands at `s = 0`. -/
def var (s : ℕ) : ℝ := if s = 0 then K.X * K.centre.getD 0 else K.w s
/-- A hidden piece, by its holders. -/
abbrev Piece := {V : Finset (Fin K.X) // #V = K.g}
/-- A group with an estimate. -/
abbrev Group := {G : Finset (Fin K.X) // #G ∈ K.listed}
/-- `n_p`. -/
def pieces : ℕ := K.X.choose K.g

/-- `ϱ²`, `m(y)` and `v₀`. -/
def spread : ℝ := (1 / (K.pieces * K.v) + ∑ s ∈ K.listed, (K.g.choose s : ℝ) ^ 2 / (K.X.choose s * K.var s))⁻¹
def mid (y : K.Group → ℤ) : ℝ :=
  K.spread * ∑ s ∈ K.listed, (K.g.choose s : ℝ) / (K.X.choose s * K.var s) * ∑ G : K.Group with #G.1 = s, (y G : ℝ)
def least : ℝ := (1 / K.v + ∑ s ∈ K.listed, (K.g.choose s : ℝ) / K.var s)⁻¹

/-- The noise of a group: one draw, or the sum of `X` draws for the empty group. -/
def noise (G : K.Group) : PMF ℤ :=
  if G.1 = ∅ then (fun ψ => ∑ l, ψ l) <$> indep fun _ : Fin K.X => gauss √(K.centre.getD 0) else gauss √(K.w #G.1)

/-- The bare estimates and the hidden sum. -/
def joint : PMF ((K.Group → ℤ) × ℤ) := do
  let p ← indep fun _ : K.Piece => gauss √K.v
  pure (← indep fun G => (∑ V : K.Piece with G.1 ⊆ V.1, p V + ·) <$> K.noise G, ∑ V, p V)

/-- The same estimates, with a discrete Gaussian of variance `a` and centre `c y` in place of the sum. -/
def beside (a : ℝ) (c : (K.Group → ℤ) → ℝ) : PMF ((K.Group → ℤ) × ℤ) := do
  let y := (← K.joint).1
  pure (y, ← gauss √a (c y))

/-- `3 n_p ϑ(v₀/2) + 6 X ϑ(w₀/2)`, where the second term needs a centre. -/
def loss : ℝ := 3 * K.pieces * theta (K.least / 2) + (K.centre.map fun w₀ => 6 * K.X * theta (w₀ / 2)).getD 0

/-- The premises: sizes from 1 to `g' - 1`, positive variances, and both values of `ϑ` at most 1/10. -/
structure Ok : Prop where
  holders : 1 ≤ K.g ∧ K.g ≤ K.X
  sizes : ∀ s ∈ K.sizes, 1 ≤ s ∧ s < K.g ∧ 0 < K.w s
  piece : 0 < K.v
  smooth : theta (K.least / 2) ≤ 1 / 10
  centre : ∀ w₀ ∈ K.centre, 0 < w₀ ∧ theta (w₀ / 2) ≤ 1 / 10
end Key

/-- Each mass of either distribution is at most `exp x` times that of the other. -/
def Within {β : Type} (x : ℝ) (p p' : PMF β) : Prop := RatioLe (.ofReal (exp x)) p p' ∧ RatioLe (.ofReal (exp x)) p' p

/-- **The hidden sum given all estimates.** -/
def HiddenSum : Prop := ∀ K : Key, K.Ok → Within K.loss K.joint (K.beside K.spread K.mid)

/-- **A sum of draws**, as for the noise of the centre and for keys with no estimate. -/
def Draws : Prop := ∀ (n : ℕ) (v : ℝ), 1 ≤ n → 0 < v → theta (v / 2) ≤ 1 / 10 →
  Within (3 * n * theta (v / 2)) ((fun x => ∑ i, x i) <$> indep fun _ : Fin n => gauss √v) (gauss √(n * v))

/-! ## Table 2 -/

/-- A Gaussian line of the table: `X`, `g'`, the variances in units of `ρ²`, and the printed counts of hidden pieces and of groups
of listed sizes, and `√v₀`. -/
structure Row where
  (X g : ℕ)
  v : ℚ
  sizes : List (ℕ × ℚ)
  centre : Option ℚ
  (hidden groups least : ℕ)

/-- A ramp for `T'` of `N` with `f` corrupt parties. -/
def ramp (T' N f : ℕ) : ℚ → List (ℕ × ℚ) → Option ℚ → ℕ → ℕ → ℕ → Row := Row.mk (N - f) (N - T' + 1)
/-- A key on `n` teams with `f` corrupt parties. -/
def teams (n f : ℕ) (v : ℚ) (hidden least : ℕ) : Row := ⟨n - f, 1, v, [], none, hidden, 0, least⟩
/-- Pairs and a triangle, with one hidden piece. -/
def triangle : Row := ⟨1, 1, 1, [], none, 1, 0, 1510⟩

/-- The thirteen ramps, the three keys on teams, and pairs and a triangle. -/
def rows : List Row := [
  ramp 3 5 2 3.648 [(2, 4.134)] none 1 3 1511, ramp 4 7 3 3.357 [(2, 8.547)] none 1 6 1510,
  ramp 5 9 4 4.628 [(2, 27.31), (3, 23.95)] none 1 20 1511, ramp 7 9 4 0.3846 [(2, 1.217)] none 10 10 671,
  ramp 6 11 5 5.974 [(2, 32), (4, 41.25)] none 1 30 1511, ramp 9 11 5 0.2161 [(2, 0.7807)] none 20 15 519,
  ramp 5 13 4 11.2 [(3, 145.2), (7, 108.5)] none 1 120 1511,
  ramp 7 13 6 7.088 [(2, 62.88), (3, 147.6), (5, 72.98)] none 1 77 1510,
  ramp 9 17 8 11.37 [(3, 137.1), (7, 120.8)] (some 100) 1 120 1511,
  ramp 9 9 4 (1 / 5) [] none 5 0 675, ramp 13 13 6 (1 / 7) [] none 7 0 571,
  ramp 17 17 8 (1 / 9) [] none 9 0 503, ramp 25 25 12 (1 / 13) [] none 13 0 419,
  teams 6 4 (1 / 2) 2 1068, teams 9 6 (1 / 3) 3 872, teams 12 8 (1 / 4) 4 755, triangle]

/-- `ρ²` in the two parts of the key. -/
def hard : ℚ × ℚ := (7.2 ^ 2 * 2 ^ 20, 1.475 ^ 2 * 2 ^ 20)

namespace Row
variable (r : Row)
/-- The numbers in the part with `ρ² = h`. An integer variance is the product, rounded up. -/
def key (h : ℚ) : Key :=
  ⟨r.X, r.g, (r.sizes.map (·.1)).toFinset, ⌈r.v * h⌉, fun s => ⌈(r.sizes.lookup s).getD 0 * h⌉, r.centre.map fun w => ⌈w * h⌉⟩
/-- The part of `Λ_emb` for the hidden sum, at the smaller variances, which are those of the second part. -/
def loss : ℝ := 2816 * (r.key hard.2).loss
/-- `Λ_emb`. -/
def emb : ℝ := r.loss + 2816 * 2 ^ (-112.8 : ℝ)
/-- The number of hidden draws. -/
def draws : ℕ := r.hidden + r.groups + if r.centre.isSome then r.X else 0
end Row

/-- Independent draws for the 1,280 and the 1,536 coefficients of the two parts. -/
def both {β γ : Type} (p : PMF β) (p' : PMF γ) : PMF ((Fin 1280 → β) × (Fin 1536 → γ)) := do
  pure (← indep fun _ => p, ← indep fun _ => p')

/-- **The rows.** Each Gaussian line meets the premises in both parts and keeps `ϱ²/ρ²` between 1 and 1.0005. The counts and `√v₀`
are the printed ones, the hidden draws number at most 130, and `Λ_emb` rounds to `2^-101.3`. On all 2,816 coefficients the hidden
sums lie within the part of `Λ_emb` that is theirs, which is at most `2^-2,000,000`. -/
def Rows : Prop := ∀ r ∈ rows, let K := r.key hard.1; let K' := r.key hard.2
  K.Ok ∧ K'.Ok ∧ K.spread / hard.1 ∈ Set.Icc (1 : ℝ) 1.0005 ∧ K'.spread / hard.2 ∈ Set.Icc (1 : ℝ) 1.0005 ∧
  K.pieces = r.hidden ∧ ∑ s ∈ K.sizes, r.X.choose s = r.groups ∧ round √K'.least = r.least ∧ r.draws ≤ 130 ∧
  r.emb ∈ Set.Ioo (2 ^ (-101.35 : ℝ)) (2 ^ (-101.3 : ℝ)) ∧ r.loss ≤ 2 ^ (-2000000 : ℝ) ∧
  Within r.loss (both K.joint K'.joint) (both (K.beside K.spread K.mid) (K'.beside K'.spread K'.mid))

end Pingo.Sizes

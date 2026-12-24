import Common.Dist
import Common.Tools.GaussTheta
import Common.Tools.Product
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Local rejection for larger groups: what the estimates show

In Rime the key is a sum of short *pieces*, one for each set `U` of `T - 1` of the `N` parties, and the parties outside
`U` hold the piece of `U`. Each signer runs the rejection test on its own share. Two wider forms shorten what that test
reads by subtracting from each share a public combination of *estimates*: noisy sums of pieces that the parties of a
group derive alike from seeds that they share. The security proof hands every estimate to the adversary, so it needs
the part of the key that the corrupt parties miss to keep its width given all estimates. This file states what the
estimates show about that part. Pieces and noises are drawn coefficient by coefficient and independently, so every
statement is about one coefficient.

* **Group estimates**, against a set `C` of `T - 1` corrupt parties (`GroupPosterior`). A hash draws the family of groups,
  and may draw a group more than once. So the draws are numbered by a finite type `ι`: draw `j` has the group `G j` and
  its own noise, of width `σ j ρ`, and a group drawn twice gives two estimates with independent noises. Pieces have
  width `√γ ρ`. Pieces and noises are discrete Gaussians on a grid, and every value is in units of the grid's step, so
  the widths are in steps too; for the group estimates of proofs/rime-wider.md (sections 1 and 2, Table 3) the step is 1, each piece and noise has weight 1
  in each estimate, and `ρ` is 7.2 in the first part and 1.475 in the second. The corrupt parties miss exactly one piece,
  that of `C`. Under the joint draw of pieces and noises, Bayes' rule gives the distribution of the piece of `C` given
  all other pieces and all estimates: a discrete Gaussian around a known centre, with parameter `1/√p` for the *precision*
  `p = (1/γ + Σ 1/σ j²)/ρ²`, summed over the draws whose group misses `C`. Sort the draws into classes (by the size of
  their group, say), and give class `c` a width `w c` that none of its noises undercuts. If `1/γ + Σ N_c/w c² ≤ 1`, where
  `N_c` is the largest number of draws of class `c` whose group misses one set of `T - 1` parties, with repeats counted,
  the precision is at most `1/ρ²` for every corrupt set. With one class this is the premise `1/γ + N_G/σ₀² ≤ 1` of Lemma 1 (c) there, with `σ₀` for its `σ_G`.
* **The hidden sum, for any family** (`HiddenSum`). Let hidden pieces have real Gaussian priors of variance `v`, and let
  estimates be noisy linear functions `P p` of them, with noise precisions `d`. Write `Θ = I/v + Pᵀ D P`, `ϱ² = 1ᵀΘ⁻¹1`
  and `m(y) = 1ᵀΘ⁻¹PᵀD y`. The exponent of the joint density splits into `(s* - m(y))²/ϱ²` in the hidden sum `s*`, plus
  the exponent at the pieces less `s*` times the fixed direction `Θ⁻¹1/ϱ²`, less a term free of the pieces. This is
  the first half of Lemma 3 there, for any family of holder sets and any groups.
* **A ramp key**, against a set `C` of `f ≤ T - 1` corrupt parties (`RampHidden`, `RampSum`). The corrupt parties miss
  the pieces of all sets that contain `C`, and every other piece is held by a corrupt party. Numbered in order, the
  `n = N - f` honest parties name each hidden piece by its `g = N - T + 1` honest holders. There are `H = C(n, g) ≥ 1`
  hidden pieces, the bare estimate of a group of honest parties is `heldBy` of the renumbered pieces plus its noise,
  and the hidden sum is `hiddenSum` of them (`RampHidden`). With estimates of all sets of `k` honest parties, for `k` in
  `ks`, `RampSum` evaluates the terms of `HiddenSum`: `1/ϱ² = 1/(H v) + Σₖ C(g,k)²/(C(n,k) σₖ²)`, the centre reads the
  summed estimates of each size, and the direction is the mean of the pieces. On a smaller family of holder sets `1`
  need not be an eigenvector of `Θ`, and this formula, with `H = C(n, g)`, overstates `ϱ²`; `HiddenSum` holds
  there. The bound `f < T/2` of section 4 of that file is not needed for these statements.
* **What the tests read** (`Rests`). Take any rule that splits each piece among the signers that hold it, with parts
  that sum to the piece, and rests that subtract from the shares any function of the estimates. The honest signers'
  rests sum to the pieces that the corrupt parties miss, each once, plus a value that the estimates and the pieces
  held by corrupt parties fix. With `T - 1` corrupt parties the only such piece is that of `C` (Lemma 2 of that file); on
  a ramp they are the hidden pieces (Lemma 4).

**What these statements leave out.** Lemma 1 of proofs/rime-wider-groups.md treats the hidden draws and the image of the key under group estimates. In
proofs/rime-wider.md, Lemmas 1 (a) and 7 treat the hidden noises, Lemmas 5, 7, 8 and 10 and Game 10 treat the fraction,
the image and the key checks on a ramp, and Lemmas 3 and 5 treat the change of variables and the grid.
* The joint draw hands the adversary the other pieces and the estimates, and nothing else of the key. That the noise of
  each draw whose group misses `C` is hidden from the adversary, and independent of its view, of the pieces and of the
  other noises, is Lemma 1 (a) there. Such a group is all honest, and its noise key hashes the seeds of the pieces
  that all of it holds, the seed of the piece of `C` among them, which no corrupt party holds. Each draw's noise is
  expanded from that key under the salt of key generation and the draw's place in the family. That the noises of honest
  groups on a ramp are hidden follows there by the same argument: a group's noise key hashes the seed of every
  hidden piece that its estimate holds (the proof of Lemma 7).
* The opened fraction `φ` of the key, the image `t` and the key checks are not in the conditioning. Where the grid is
  finer than the integers, `φ` confines the hidden part to one coset of the integers, while `GroupPosterior` gives mass
  to every point of the grid; Lemma 5 there treats the coset on a ramp. With group estimates the pieces are
  integers and no fraction opens.
* `HiddenSum` and `RampSum` are about real Gaussians. They split the exponent of the joint density, and leave out the
  change of variables from the pieces to the hidden sum and the deviation, which turns the split into the
  distribution of the hidden sum, and the grid (Lemmas 3 and 5 there). In that file `v` and `σₖ²` are in units of `ρ₁²` or `ρ₂²`, with
  `(ρ₁, ρ₂) = (7.04, 1.403)`, and the ramp's grid is `2⁻¹⁰ℤ`; the statements here hold in any unit.
* `Rests` covers a rounding of the subtracted sum, as in specs/rime-wider.md, and no rounding of the whole rest after the subtraction. -/
noncomputable section
namespace RimeWider
open Finset Common Common.Gauss
open scoped Matrix

/-! ## Group estimates -/
section Groups
variable {N T : ℕ} {ι : Type} [Fintype ι]

/-- The sets of `T - 1` parties, each of which names one piece of the key. -/
abbrev PieceSet (N T : ℕ) := {U : Finset (Fin N) // U.card = T - 1}

/-- One coefficient of the sum of the pieces that every party of the group `G` holds: those whose set misses `G`. -/
def held {M : Type} [AddCommMonoid M] (s : PieceSet N T → M) (G : Finset (Fin N)) : M :=
  ∑ U ∈ univ.filter (fun U : PieceSet N T => Disjoint U.1 G), s U

/-- One coefficient of the estimate of the group `G`, with the noise `ζ`. -/
def estimate (s : PieceSet N T → ℤ) (ζ : ℤ) (G : Finset (Fin N)) : ℤ := held s G + ζ

/-- The draws of the family whose group misses the set `C`. A group drawn twice is counted twice. -/
def missing (G : ι → Finset (Fin N)) (C : PieceSet N T) : Finset ι := univ.filter fun j => Disjoint C.1 (G j)

/-- `n*`, the number of draws whose group misses `C`. -/
def nStar (G : ι → Finset (Fin N)) (C : PieceSet N T) : ℕ := (missing G C).card

/-- `N_G`, the largest `n*` over all sets of `T - 1` parties. -/
def largestCount (N T : ℕ) (G : ι → Finset (Fin N)) : ℕ := univ.sup (nStar (T := T) G)

/-- `N_c`, the largest number of draws of class `c` whose group misses one set of `T - 1` parties, where `cls` sorts the
draws into classes. A group drawn twice is counted twice. -/
def largestCountOf {K : Type} [DecidableEq K] (N T : ℕ) (G : ι → Finset (Fin N)) (cls : ι → K) (c : K) : ℕ :=
  univ.sup fun C : PieceSet N T => ((missing G C).filter (cls · = c)).card

/-- What the draws that miss `C` add to the precision of its piece, `Σ 1/σ j²`, in units of `1/ρ²`. -/
def info (σ : ι → ℝ) (G : ι → Finset (Fin N)) (C : PieceSet N T) : ℝ := ∑ j ∈ missing G C, (σ j ^ 2)⁻¹

/-- The precision of the piece of `C` given the rest, `(1/γ + Σ 1/σ j²)/ρ²`: the inverse square of the parameter of
its discrete Gaussian. -/
def groupPrecision (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (C : PieceSet N T) : ℝ :=
  (1 / γ + info σ G C) / ρ ^ 2

/-- The joint draw of one coefficient of the pieces and of the estimates of all draws of the family, in units of the
grid's step. Each piece is `gauss (√γ * ρ)`, the noise of draw `j` is `gauss (σ j * ρ)`, all are independent, and the
estimate of draw `j` is what its group holds plus its noise. -/
def draw (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) : PMF ((PieceSet N T → ℤ) × (ι → ℤ)) :=
  (Subgaussian.pi fun _ : PieceSet N T => gauss (√γ * ρ)).bind fun s =>
    (Subgaussian.pi fun j => gauss (σ j * ρ)).map fun ζ => (s, fun j => held s (G j) + ζ j)

/-- Bayes' rule: the chance under `draw` that the piece of `C` is `x`, given that every other piece is that of `s` and
the estimates are `y`. -/
def posterior (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ) (y : ι → ℤ) (C : PieceSet N T)
    (x : ℤ) : ℝ :=
  ((draw γ ρ σ G).toOuterMeasure {p | p.1 = Function.update s C x ∧ p.2 = y}).toReal /
    ((draw γ ρ σ G).toOuterMeasure {p | (∀ U, U ≠ C → p.1 U = s U) ∧ p.2 = y}).toReal

/-- The bare estimate of draw `j`: its estimate less the pieces other than that of `C`, which the proof gives the
adversary. -/
def bare (s : PieceSet N T → ℤ) (y : ι → ℤ) (G : ι → Finset (Fin N)) (C : PieceSet N T) (j : ι) : ℤ :=
  y j - held (Function.update s C 0) (G j)

/-- The centre of the piece of `C` given the rest: the bare estimates of the draws that miss `C`, each weighed by its
precision, against the prior. -/
def groupCentre (γ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ) (y : ι → ℤ) (C : PieceSet N T) : ℝ :=
  (∑ j ∈ missing G C, (bare s y G C j : ℝ) / σ j ^ 2) / (1 / γ + info σ G C)

/-- Lemma 1's widths: pieces of positive variance, noises and `ρ` of non-zero width. -/
structure GroupWidths (γ ρ : ℝ) (σ : ι → ℝ) : Prop where
  piece : 0 < γ
  noise : ∀ j, σ j ≠ 0
  width : ρ ≠ 0

/-- Lemma 1 (b) and (c) of proofs/rime-wider.md, for one coefficient and any family of groups, drawn with repeats.
1. A bare estimate holds the piece of `C` if its group misses `C`, and nothing of it otherwise.
2. Under `draw`, given the other pieces and all estimates, the piece of `C` is the discrete Gaussian of precision
   `groupPrecision` around `groupCentre`.
3. Sort the draws into classes by `cls`, and let the noise of each draw of class `c` be at least `|w c ρ|` wide. If
   `1/γ + Σ_c N_c/w c² ≤ 1`, that precision is at most `1/ρ²` for every set of `T - 1` parties. A class for each size
   of group serves noises of several widths.
4. The case of one class: if every noise is at least `|σ₀ ρ|` wide and `1/γ + N_G/σ₀² ≤ 1`, the same bound holds. -/
def GroupPosterior : Prop := ∀ (N T : ℕ) (ι : Type) [Fintype ι] (G : ι → Finset (Fin N)),
  (∀ (s : PieceSet N T → ℤ) (ζ : ℤ) (C : PieceSet N T) (H : Finset (Fin N)),
    estimate s ζ H - held (Function.update s C 0) H = (if Disjoint C.1 H then s C else 0) + ζ) ∧
  ∀ (γ ρ : ℝ) (σ : ι → ℝ), GroupWidths γ ρ σ →
    (∀ (s : PieceSet N T → ℤ) (y : ι → ℤ) (C : PieceSet N T) (x : ℤ),
      posterior γ ρ σ G s y C x =
        (gauss (1 / √(groupPrecision γ ρ σ G C)) (groupCentre γ σ G s y C) x).toReal) ∧
    (∀ (K : Type) [Fintype K] [DecidableEq K] (cls : ι → K) (w : K → ℝ), (∀ c, w c ≠ 0) →
      (∀ j, w (cls j) ^ 2 ≤ σ j ^ 2) → 1 / γ + ∑ c, (largestCountOf N T G cls c : ℝ) / w c ^ 2 ≤ 1 →
      ∀ C : PieceSet N T, groupPrecision γ ρ σ G C ≤ 1 / ρ ^ 2) ∧
    ∀ σ₀ : ℝ, σ₀ ≠ 0 → (∀ j, σ₀ ^ 2 ≤ σ j ^ 2) → 1 / γ + largestCount N T G / σ₀ ^ 2 ≤ 1 →
      ∀ C : PieceSet N T, groupPrecision γ ρ σ G C ≤ 1 / ρ ^ 2
end Groups

/-! ## The hidden sum, for any family -/
section AnyFamily
variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ℕ → Type} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- The precision matrix of the hidden pieces given the estimates, `Θ = I/v + Σₖ Pₖᵀ Dₖ Pₖ`. The estimates come in
blocks `k ∈ ks` (sizes of groups, say): block `k` has rows `κ k`, the matrix `P k` of estimates against hidden pieces (1
where the group holds the piece), and the precision `d k K = 1/σ²` of the noise of row `K`. -/
def Theta (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ) : Matrix ι ι ℝ :=
  v⁻¹ • 1 + ∑ k ∈ ks, (P k)ᵀ * Matrix.diagonal (d k) * P k

/-- Twice the negative logarithm of the joint density of the hidden pieces `p` and the bare estimates `y`, up to a
constant: the prior of each piece and the noise that each estimate then implies. -/
def anyExponent (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ) (p : ι → ℝ)
    (y : ∀ k, κ k → ℝ) : ℝ :=
  ∑ i, p i ^ 2 / v + ∑ k ∈ ks, ∑ K, d k K * (y k K - (P k *ᵥ p) K) ^ 2

/-- `ϱ² = 1ᵀΘ⁻¹1`, the variance of the hidden sum given the estimates in the Gaussian reading. -/
def spread (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ) : ℝ :=
  (fun _ => 1) ⬝ᵥ ((Theta v ks P d)⁻¹ *ᵥ fun _ => 1)

/-- `m(y) = 1ᵀΘ⁻¹ Σₖ Pₖᵀ Dₖ yₖ`, the centre of the hidden sum given the estimates. -/
def centre (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ) (y : ∀ k, κ k → ℝ) : ℝ :=
  (fun _ => 1) ⬝ᵥ ((Theta v ks P d)⁻¹ *ᵥ ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * y k))

/-- The direction `Θ⁻¹1/ϱ²`, whose entries sum to one. -/
def along (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ) : ι → ℝ :=
  (spread v ks P d)⁻¹ • ((Theta v ks P d)⁻¹ *ᵥ fun _ => 1)

/-- The first half of Lemma 3 of proofs/rime-wider.md, for any family: any nonempty set of hidden pieces, and any blocks of
estimates with non-negative precisions.
1. `ϱ²` is positive, and the entries of the direction sum to one.
2. The exponent of the joint density is `(s* - m(y))²/ϱ²` for the hidden sum `s* = 1ᵀp`, plus the exponent at
   `p - s*·Θ⁻¹1/ϱ²`, whose entries sum to zero, less `m(y)²/ϱ²`. -/
def HiddenSum : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (κ : ℕ → Type) [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] (v : ℝ) (ks : Finset ℕ) (P : ∀ k, Matrix (κ k) ι ℝ) (d : ∀ k, κ k → ℝ),
  0 < v → (∀ k ∈ ks, ∀ K, 0 ≤ d k K) →
  (0 < spread v ks P d ∧ (fun _ => 1) ⬝ᵥ along v ks P d = 1) ∧
  ∀ (p : ι → ℝ) (y : ∀ k, κ k → ℝ), anyExponent v ks P d p y =
    ((fun _ => 1) ⬝ᵥ p - centre v ks P d y) ^ 2 / spread v ks P d
      + anyExponent v ks P d (p - ((fun _ => 1) ⬝ᵥ p) • along v ks P d) y
      - centre v ks P d y ^ 2 / spread v ks P d
end AnyFamily

/-! ## A ramp key -/
section Ramp

/-- The sets of `T - 1` parties that contain all of the corrupt set `C`: the pieces that the corrupt parties miss. -/
def hiddenSets (N T : ℕ) (C : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (univ.powersetCard (T - 1)).filter (C ⊆ ·)

/-- The sets of `N - T + 1` honest parties. -/
def honestSets (N T : ℕ) (C : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (univ.powersetCard (N - (T - 1))).filter (Disjoint · C)

/-- The sets of `k` of the `n` honest parties. A hidden piece is named by the set of its `g` holders, and an estimate
by the set of honest parties that derive it. -/
abbrev Sets (n k : ℕ) := {V : Finset (Fin n) // V.card = k}

variable {n g : ℕ}

/-- One coefficient of the sum of the hidden pieces that every party of `K` holds. -/
def heldBy (s : Sets n g → ℝ) (K : Finset (Fin n)) : ℝ := ∑ V ∈ univ.filter (fun V : Sets n g => K ⊆ V.1), s V

/-- The hidden sum `s*`. -/
def hiddenSum (s : Sets n g → ℝ) : ℝ := ∑ V, s V

/-- What the corrupt parties miss on a ramp key, for `f ≤ T - 1` corrupt parties.
1. The holders of a hidden piece, the parties outside its set, are the sets of `N - T + 1` honest parties, one for
   each hidden piece.
2. A corrupt party holds every other piece.
3. A set of parties that meets `C` holds no hidden piece in common, so its estimate holds none.
4. The hidden pieces number `H = C(N - f, N - T + 1)`, and at least one.
5. Numbering the honest parties in some order `e`, a hidden piece is the set of its renumbered holders, and the hidden
   pieces that all of a group `K` of honest parties hold are `heldBy` of the renumbered pieces at `K`. So is what the
   group holds once the pieces of corrupt holders are struck out, which its bare estimate sums. All hidden pieces
   together are `hiddenSum` of the renumbered pieces. -/
def RampHidden : Prop := ∀ (N T : ℕ) (C : Finset (Fin N)), C.card ≤ T - 1 → T - 1 ≤ N →
  Set.BijOn (fun U => univ \ U) (hiddenSets N T C : Set (Finset (Fin N))) (honestSets N T C) ∧
  (∀ U : Finset (Fin N), ¬ C ⊆ U → ∃ c ∈ C, c ∉ U) ∧
  (∀ K : Finset (Fin N), ¬ Disjoint K C → ∀ U ∈ hiddenSets N T C, ¬ K ⊆ univ \ U) ∧
  (hiddenSets N T C).card = (N - C.card).choose (N - (T - 1)) ∧ 0 < (hiddenSets N T C).card ∧
  ∃ e : Fin (N - C.card) ↪ Fin N, (∀ i, e i ∉ C) ∧
    (∀ (s : Finset (Fin N) → ℝ) (K : Finset (Fin (N - C.card))),
      ∑ U ∈ (hiddenSets N T C).filter (fun U => Disjoint U (K.map e)), s U =
        heldBy (n := N - C.card) (g := N - (T - 1)) (fun V => s (univ \ V.1.map e)) K) ∧
    (∀ (s : Finset (Fin N) → ℝ) (K : Finset (Fin (N - C.card))),
      held (fun U : PieceSet N T => if C ⊆ U.1 then s U.1 else 0) (K.map e) =
        heldBy (n := N - C.card) (g := N - (T - 1)) (fun V => s (univ \ V.1.map e)) K) ∧
    ∀ s : Finset (Fin N) → ℝ, ∑ U ∈ hiddenSets N T C, s U =
      hiddenSum (n := N - C.card) (g := N - (T - 1)) (fun V => s (univ \ V.1.map e))

/-- The incidence of the `k`-sets of honest parties against the hidden pieces: 1 where all of the set hold the piece. -/
def incidence (n g k : ℕ) : Matrix (Sets n k) (Sets n g) ℝ := fun K V => if K.1 ⊆ V.1 then 1 else 0

/-- The precision matrix of the hidden pieces given the estimates, `I/v + Σₖ PₖᵀPₖ/σₖ²` over `k` in `ks`. -/
def precisionMatrix (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) : Matrix (Sets n g) (Sets n g) ℝ :=
  v⁻¹ • 1 + ∑ k ∈ ks, (σ k ^ 2)⁻¹ • ((incidence n g k)ᵀ * incidence n g k)

/-- The precision of Lemma 3, `1/(H v) + Σₖ C(g,k)²/(C(n,k) σₖ²)` with `H = C(n, g)`. -/
def sumPrecision (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) : ℝ :=
  1 / (n.choose g * v) + ∑ k ∈ ks, (g.choose k : ℝ) ^ 2 / (n.choose k * σ k ^ 2)

/-- Twice the negative logarithm of the joint density of the hidden pieces `s` and the estimates `y`, up to a constant:
the prior of each piece and, for each `k`-set `K`, the noise that its estimate implies. -/
def exponent (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) (s : Sets n g → ℝ) (y : (k : ℕ) → Sets n k → ℝ) : ℝ :=
  ∑ V, s V ^ 2 / v + ∑ k ∈ ks, ∑ K : Sets n k, (y k K - heldBy s K.1) ^ 2 / σ k ^ 2

/-- The posterior centre of the hidden sum: the summed estimates of each size, weighed against the prior. -/
def rampCentre (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) (y : (k : ℕ) → Sets n k → ℝ) : ℝ :=
  (∑ k ∈ ks, (g.choose k : ℝ) / (n.choose k * σ k ^ 2) * ∑ K : Sets n k, y k K) / sumPrecision n g v σ ks

/-- The noise precisions of the estimates of all sets of `k` honest parties, `1/σₖ²` for each. -/
def rampNoise (n : ℕ) (σ : ℕ → ℝ) (k : ℕ) : Sets n k → ℝ := fun _ => (σ k ^ 2)⁻¹

/-- Lemma 3's setting: pieces of positive variance, noises of non-zero deviation, and sets no larger than the holders. -/
structure RampWidths (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) : Prop where
  pos : 0 < v
  noise : ∀ k ∈ ks, σ k ≠ 0
  small : ∀ k ∈ ks, k ≤ g
  holders : g ≤ n

/-- The second half of Lemma 3 of proofs/rime-wider.md: all holder sets, and estimates of all sets of `k` honest parties for each
size `k` in `ks` (pairs are `{2}`, pairs and triples `{2, 3}`).
1. The all-ones vector is an eigenvector of `PₖᵀPₖ`, with eigenvalue `C(g,k) C(n-k, g-k)`.
2. `precisionMatrix` and `exponent` are `HiddenSum`'s `Θ` and exponent for this family, with rows the `k`-sets.
3. `ϱ²` is the inverse of `sumPrecision`, the centre `m(y)` is `rampCentre`, and the direction is the mean, `1/H` on
   every piece.
4. So the exponent is `sumPrecision` times the square of the hidden sum less `rampCentre`, plus the exponent at the
   deviation `s - s*/H`, less a term free of `s`. -/
def RampSum : Prop := ∀ (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ), RampWidths n g v σ ks →
  (∀ k ∈ ks, ((incidence n g k)ᵀ * incidence n g k) *ᵥ (fun _ => 1) =
    fun _ => (g.choose k * (n - k).choose (g - k) : ℝ)) ∧
  precisionMatrix n g v σ ks = Theta (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) ∧
  (∀ (s : Sets n g → ℝ) (y : (k : ℕ) → Sets n k → ℝ),
    exponent v σ ks s y = anyExponent (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) s y) ∧
  spread (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) = (sumPrecision n g v σ ks)⁻¹ ∧
  (∀ y : (k : ℕ) → Sets n k → ℝ,
    centre (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) y = rampCentre n g v σ ks y) ∧
  along (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) = (fun _ => 1 / (n.choose g : ℝ)) ∧
  ∀ (s : Sets n g → ℝ) (y : (k : ℕ) → Sets n k → ℝ),
    exponent v σ ks s y = sumPrecision n g v σ ks * (hiddenSum s - rampCentre n g v σ ks y) ^ 2
      + exponent v σ ks (fun V => s V - hiddenSum s / n.choose g) y
      - sumPrecision n g v σ ks * rampCentre n g v σ ks y ^ 2
end Ramp

/-! ## What the honest signers' tests read -/
section Rests
variable {N T : ℕ} {M E : Type}

/-- A rule that splits each piece among the signers of `S` that hold it: `part U x i` is party `i`'s part of the value
`x` of the piece of `U`, and the parts over the holders in `S` sum to `x`. The even split, a rounding of it whose parts
still sum to the piece, and a split modulo `q` all qualify. -/
def Splits [AddCommMonoid M] (S : Finset (Fin N)) (part : PieceSet N T → M → Fin N → M) : Prop :=
  ∀ U x, ∑ i ∈ S \ U.1, part U x i = x

/-- The share of party `i`: its parts of the pieces that it holds. -/
def shareOf [AddCommMonoid M] (part : PieceSet N T → M → Fin N → M) (s : PieceSet N T → M) (i : Fin N) : M :=
  ∑ U ∈ univ.filter (fun U : PieceSet N T => i ∉ U.1), part U (s U) i

/-- The rest of party `i`: its share less `cut i e`, any function of the estimates `e`. -/
def rest [AddCommGroup M] (part : PieceSet N T → M → Fin N → M) (cut : Fin N → E → M) (s : PieceSet N T → M) (e : E)
    (i : Fin N) : M :=
  shareOf part s i - cut i e

/-- Lemmas 2 and 4 of proofs/rime-wider.md, for any corrupt set `C`, any split and any rests, in any additive group.
1. The rests of the honest signers sum to the pieces that the corrupt parties miss, each once, plus the honest parts of
   the other pieces, less what the rests subtract.
2. So that sum less the missed pieces is fixed by the estimates and the pieces that a corrupt party holds: two keys that
   agree on those pieces give the same value.
3. The missed pieces are those of `hiddenSets`, the hidden pieces of `RampHidden` on a ramp (Lemma 4). With `T - 1`
   corrupt parties the only missed piece is that of `C` (Lemma 2). -/
def Rests : Prop := ∀ (N T : ℕ) (M E : Type) [AddCommGroup M] (S C : Finset (Fin N))
  (part : PieceSet N T → M → Fin N → M) (cut : Fin N → E → M), Splits S part →
  (∀ (s : PieceSet N T → M) (e : E),
    ∑ i ∈ S \ C, rest part cut s e i =
      ∑ U ∈ univ.filter (fun U : PieceSet N T => C ⊆ U.1), s U +
      ∑ U ∈ univ.filter (fun U : PieceSet N T => ¬ C ⊆ U.1), ∑ i ∈ (S \ C) \ U.1, part U (s U) i -
      ∑ i ∈ S \ C, cut i e) ∧
  (∀ (s s' : PieceSet N T → M) (e : E), (∀ U : PieceSet N T, ¬ C ⊆ U.1 → s U = s' U) →
    ∑ i ∈ S \ C, rest part cut s e i - ∑ U ∈ univ.filter (fun U : PieceSet N T => C ⊆ U.1), s U =
      ∑ i ∈ S \ C, rest part cut s' e i - ∑ U ∈ univ.filter (fun U : PieceSet N T => C ⊆ U.1), s' U) ∧
  (univ.filter (fun U : PieceSet N T => C ⊆ U.1)).map (Function.Embedding.subtype _) = hiddenSets N T C ∧
  ∀ hC : C.card = T - 1, univ.filter (fun U : PieceSet N T => C ⊆ U.1) = {⟨C, hC⟩}
end Rests
end RimeWider

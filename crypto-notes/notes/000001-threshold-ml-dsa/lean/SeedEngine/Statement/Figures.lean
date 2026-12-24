import SeedEngine.Statement.Simulator

/-! # The engine on seeds: figures

The bound of `Realizes` at the sizes of the designs: a field `K` of `2²⁵⁶` or `2²⁶⁰` elements, a field `F` of `q¹¹` elements, a
ring with as many residues as `K` for values modulo 16, nine sums in the link, digests of 64 bytes and MACs of 32. Sizes of rings are
stated as numbers of residues. A field has as many residues as elements (`FieldResidues`). The last claims add the modulus 1021,
with twenty sums and a field of `1021²⁶` elements. `SeedEngine.MoreRings` has the figures for Serac and Frazil, which test more rings. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting

/-- The modulus is `q`, with nine sums and `q¹¹` residues in its ring. -/
def Large (G : Setting) (m : G.Mod) : Prop := G.modulus m = .large 9 ∧ residues (G.F m).Λ = q ^ 11

/-- The modulus is 1021 in one of its two forms, with twenty sums and `1021²⁶` residues in its ring. -/
def Small (G : Setting) (m : G.Mod) : Prop := (G.modulus m = .small 20 ∨ G.modulus m = .short 20) ∧ residues (G.F m).Λ = 1021 ^ 26

/-- The sizes, for a field `K` of `2ˡ` elements and the one modulus `q`. The order `n_*` is that of a generator of its units. -/
structure Sized (G : Setting) (l : ℕ) : Prop where
  two : residues G.K.Λ = 2 ^ l
  odd : ∃ m, G.Large m ∧ ∀ m', m' = m
  star : G.star = 2 ^ l - 1
  digest : Fintype.card G.Dg = 2 ^ 512
  mac : Fintype.card G.Mac = 2 ^ 256

/-- The same sizes with the two moduli `q` and 1021. -/
structure Paired (G : Setting) (l : ℕ) : Prop where
  two : residues G.K.Λ = 2 ^ l
  odd : ∃ m m', G.Large m ∧ G.Small m' ∧ ∀ x, x = m ∨ x = m'
  star : G.star = 2 ^ l - 1
  digest : Fintype.card G.Dg = 2 ^ 512
  mac : Fintype.card G.Mac = 2 ^ 256

/-- The rings in `S`, for `l = 256` or `l = 260`: `K`, the rings of the moduli, and at most one further ring, with `2ˡ` residues.
Where section 1 of proofs/seed-engine-packed.md puts points in the field of 256 elements, it takes `l = 256` for both binary rings. -/
def Rings (G : Setting) (l : ℕ) (S : Finset G.Rg) : Prop :=
  (l = 256 ∨ l = 260) ∧ ∀ r, .more r ∈ S → residues (G.more r).Λ = 2 ^ l ∧ ∀ r', .more r' ∈ S → r' = r

/-- The figure for each call with rows in `S`: `2⁻²⁴⁹`, and `142 · 2⁻²⁵⁶`, about `2^(-248.85)`, with a further ring at `l = 256`. -/
def callFigure (G : Setting) (l : ℕ) (S : Finset G.Rg) : ℝ := if l = 256 ∧ ∃ r, .more r ∈ S then 142 / 2 ^ 256 else 1 / 2 ^ 249

/-- At most `2¹²⁸` calls of the hash, those of honest parties among them, `2⁶⁴` names, `2⁸⁰` tests of Join and Verdict, `2¹²⁸` salts,
and `2³²` digests in a request. -/
def Counts.Capped {G : Setting} (N : Counts) (X : G.Profile) : Prop :=
  N.calls G ≤ 2 ^ 128 ∧ N.names ≤ 2 ^ 64 ∧ N.tests ≤ 2 ^ 80 ∧ N.salts ≤ 2 ^ 128 ∧ X.width ≤ 2 ^ 32

end Setting
open Setting

/-- **A field has as many residues as elements.** -/
def FieldResidues : Prop := ∀ (H σ : Type) (c : CheckRing H σ), IsField c.Λ → residues c.Λ = Fintype.card c.Λ

/-- **The term of the link for one modulus and for two.** With `q` alone it is `q⁻ⁿ + (q + 1) 2⁴³ / n_*`. The modulus 1021 with
`n'` sums adds `1021^(-n')`, in each of its two forms. -/
def LinkTerm : Prop := ∀ (G : Setting) (m : G.Mod) (n : ℕ), G.modulus m = .large n →
  ((∀ x, x = m) → G.perLink = 1 / (q : ℝ) ^ n + (q + 1) * 2 ^ 43 / G.star) ∧
  ∀ m' n', G.modulus m' = .small n' ∨ G.modulus m' = .short n' → (∀ x, x = m ∨ x = m') →
    G.perLink = 1 / (q : ℝ) ^ n + 1 / 1021 ^ n' + (q + 1) * 2 ^ 43 / G.star

/-- **For each call.** With rows in `K` and `F` at `l = 256`, or in the three rings at `l = 260`, `ε_call < 2⁻²⁴⁹`. With rows in the
three rings at `l = 256`, `ε_call < 142 · 2⁻²⁵⁶`. -/
def PerCall : Prop := ∀ (G : Setting) (X : G.Profile) (l : ℕ), G.Sized l → G.Rings l X.rowed → X.perCall < G.callFigure l X.rowed

/-- **For each name, if programs have a link.** `ε_link` is at most `2⁻¹⁹⁰` at `l = 256` and at most `2⁻¹⁹⁴` at `l = 260`. -/
def PerLink : Prop := ∀ G : Setting, (G.Sized 256 → G.perLink ≤ 1 / 2 ^ 190) ∧ (G.Sized 260 → G.perLink ≤ 1 / 2 ^ 194)

/-- **The four terms,** for any counts, with `k = q¹¹`, the least number of residues. -/
def FourTerms : Prop := ∀ (G : Setting) (X : G.Profile) (l : ℕ), G.Sized l → G.Rings l X.rowed → ∀ (N : Counts) (link : ℕ), link ≤ 1 →
  bound X N (q ^ 11) link ≤
    3 * (N.all X : ℝ) ^ 2 / 2 ^ 512 + N.tests / 2 ^ 252 + N.calls G * G.callFigure l X.rowed + N.names / 2 ^ 190

/-- **The whole bound** at the capped counts is under `2⁻¹²⁰`. The term for calls gives `2⁻¹²¹`, or `142 · 2⁻¹²⁸` with three
rings at `l = 256`, and the term for names `2⁻¹²⁶`. -/
def WholeBound : Prop := ∀ (G : Setting) (X : G.Profile) (l : ℕ), G.Sized l → G.Rings l X.rowed →
  ∀ (N : Counts) (link : ℕ), link ≤ 1 → N.Capped X → bound X N (q ^ 11) link < 1 / 2 ^ 120

/-- **Theorem 1 at these sizes.** The engine and the simulator over the functionality lie within `2⁻¹²⁰` for every environment
that keeps to the capped counts. -/
def AtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, G.Sized l → G.Rings l X.used → ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120

/-- **With two moduli,** `ε_call` grows by less than `2⁻²⁵⁶` and `ε_link` by less than `2⁻¹⁹⁹`. -/
def PairedTerms : Prop := ∀ (G : Setting) (X : G.Profile) (l : ℕ), G.Paired l → G.Rings l X.rowed →
  X.perCall < G.callFigure l X.rowed + 1 / 2 ^ 256 ∧ G.perLink < (if l = 256 then 1 / 2 ^ 190 else 1 / 2 ^ 194) + 1 / 2 ^ 199

/-- **Theorem 1 with two moduli.** The bound at the capped counts stays under `2⁻¹²⁰`. -/
def AtSizePaired : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, G.Paired l → G.Rings l X.used → ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120

end SeedEngine

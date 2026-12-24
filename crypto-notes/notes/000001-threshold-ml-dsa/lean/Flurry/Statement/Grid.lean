import Flurry.Statement.OneSample
import ShortLived.Ledger
/-! # The sampler on a grid

The reduction of `Flurry.Statement.Leak` keeps a distribution, and the sampler of `OneSample` draws real numbers. This file writes
the reduction as a program whose draws are all integers. It keeps one vector `V` and the precision `b` that is left. Each
normal draw is cut to `p` binary places, each centre of a hint's rounding needs only `p` correct places, `V` may be stored with a
small error, and each sampler may be off by `2^-p`. `OnGrid` says that its advantage against ML-DSA-65's MLWE differs from that of `Machine.toMlwe` by a term that falls
as `2^-p`.

The error does not blow up as `b` runs out. Let `Δ` be the difference between this vector and the exact one. The noise of a
hint is `R g` for a standard normal `g`, where `R` is the root of its covariance, so a cut in `g` moves `Δ` least in the
directions where `b` is small, and the root of `Δᵀ b⁻¹ Δ` grows by at most the length of the cut.

A machine computes with approximations, which `near`, `keep` and `draw` stand for: any rules that meet `Grid.Ok` will do. While `b`
stays above `μ`, about `p + 6 + log₂(1/μ)/2` places of the stored `V` are enough. `Margin` gives `μ` for calls within a budget, and
`GridGame` shows that the solver's run keeps it. On the
rows of the specification `b` has rational entries, so `Machine.Takes` is a test on rationals. Not counted here are steps, the
precision of the arithmetic that gives these places from the stored values, and the work of the samplers. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Ladder
open scoped MatrixOrder

/-- The integer `⌊2^p e⌋`, for a normal `e` of width `σ`. -/
def cell (p : ℕ) (σ : ℝ) : PMF ℤ :=
  have : IsProbabilityMeasure ((gaussianReal 0 (σ ^ 2).toNNReal).map fun e => ⌊2 ^ p * e⌋) :=
    (Measure.isProbabilityMeasure_map_iff (Int.measurable_floor.comp (measurable_const_mul _)).aemeasurable).2 inferInstance
  ((gaussianReal 0 (σ ^ 2).toNNReal).map fun e => ⌊2 ^ p * e⌋).toPMF
/-- One such integer for each place. -/
def cells (p : ℕ) (a1 a2 : ℝ) : PMF Pair := indep₂ (fun _ => cell p a1) fun _ => cell p a2
/-- The point of the grid that the integers name. -/
def gridPoint (p : ℕ) (g : Pair) : Vec 5 ℝ × Vec 6 ℝ := (fun i => g.1 i / 2 ^ p, fun i => g.2 i / 2 ^ p)
/-- The precision left, the copy of the secret, and the integers drawn and the calls served so far, which only `near` and `keep` may read.
`Grid.cut` reads neither list. -/
structure Walk where (b : Precision) (V : Copy) (drawn : List Pair) (asked : List Ask)
/-- The number `p` of binary places, the centre that a machine computes in place of the exact point `u`, the vector that it
stores in place of the exact `V`, and the sampler that it runs for a distribution. -/
structure Grid where
  (p : ℕ) (near : List Pair → List Ask → Copy → Copy) (keep : List Pair → List Ask → Precision → Copy → Copy)
  (draw : PMF Pair → PMF Pair)
/-- The centre is right to `p ≥ 1` places, the stored vector is off by at most `2^-p` in the norm of `b⁻¹`, and a sampler by at most
`2^-p` in distance. -/
def Grid.Ok (Γ : Grid) : Prop := 0 < Γ.p ∧ (∀ l xs u i, |Γ.near l xs u i - u i| ≤ 1 / 2 ^ Γ.p) ∧
  (∀ l xs (b : Precision) V, b.PosDef → ∀ y, y ⬝ᵥ (Γ.keep l xs b V - V).ofLp ≤ 1 / 2 ^ Γ.p * √(y ⬝ᵥ b *ᵥ y)) ∧
  ∀ χ, statDist χ (Γ.draw χ) ≤ 1 / 2 ^ Γ.p
/-- The same, but the stored vector is right to `r` places, whatever `b` is. -/
def Grid.Stores (Γ : Grid) (r : ℕ) : Prop := 0 < Γ.p ∧ (∀ l xs u i, |Γ.near l xs u i - u i| ≤ 1 / 2 ^ Γ.p) ∧
  (∀ l xs b V i, |Γ.keep l xs b V i - V i| ≤ 1 / 2 ^ r) ∧ ∀ χ, statDist χ (Γ.draw χ) ≤ 1 / 2 ^ Γ.p
/-- The grid that stores as `Γ` while `b` is at least `μ`, and exactly below it. -/
def Grid.above (Γ : Grid) (μ : ℝ) : Grid :=
  { Γ with keep := fun l xs b V => if (b - μ • (1 : Precision)).PosSemidef then Γ.keep l xs b V else V }
/-- A vector cut to `p` places. -/
def cutTo (p : ℕ) (u : Copy) : Copy := WithLp.toLp 2 fun i => ⌊2 ^ p * u i⌋ / 2 ^ p
/-- The grid that cuts centres to `p` places and the stored vector to `r` places. Its samplers are exact. -/
def Grid.cut (p r : ℕ) : Grid := ⟨p, fun _ _ => cutTo p, fun _ _ _ => cutTo r, id⟩
variable (M : Machine) (Γ : Grid)
/-- The start of `Machine.toMlwe` at a point `e` of the grid. It gives `ν + j` and the first state. -/
def Machine.start : PMF (Pair × Walk) := do
  let g ← Γ.draw (cells Γ.p M.a1 M.a2); let e := gridPoint Γ.p g
  let ν ← Γ.draw (M.rest e); let j ← Γ.draw (M.wide e)
  pure (ν + j, ⟨M.first, Γ.keep [j, g] [] M.first (M.copy j e), [j, g], []⟩)
/-- A hint. It draws `g` on the grid, forms `u = C b⁻¹ V + R g`, rounds the centre near `u` at width `2 √k`, and takes the part of
`u` out of `V` and `b`. -/
def Machine.walk (x : Ask) (s : Walk) : PMF (Option Pair × Walk) :=
  if M.Takes x s.b then do
    let C := times₂ x.c; let v := M.noise x
    let g ← Γ.draw (cells Γ.p 1 1); let e := gridPoint Γ.p g
    let u := x.point s.b (s.V, onCopy (CFC.sqrt (diagonal v - C * s.b⁻¹ * Cᵀ)) (WithLp.toLp 2 (Sum.elim e.1 e.2)))
    let z ← Γ.draw (x.round (Γ.near (g :: s.drawn) (x :: s.asked) u))
    pure (some z, ⟨M.less x s.b, Γ.keep (g :: s.drawn) (x :: s.asked) (M.less x s.b) (s.V - onCopy (Cᵀ * diagonal v⁻¹) u),
      g :: s.drawn, x :: s.asked⟩)
  else pure (none, s)
/-- **The reduction on the grid.** It forwards calls of `H` and runs the player once. -/
def Machine.onGrid (D : Hinted Prop) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← sample (M.start Γ)
  beside (M.walk Γ) (D a.2 (b + image a.2 x.1)) x.2
/-- All widths are at most `S`. -/
def Machine.Under (S : ℝ) : Prop := (∀ T, (M.row T).σ1 ≤ S ∧ (M.row T).σ2 ≤ S) ∧ M.π1 ≤ S ∧ M.π2 ≤ S
/-- The cost of `p` places, for `v` hints and widths up to `S`. At `p = 512`, `v = 2^64` and `S = 2^17` it is about `2^-330`. -/
def cutting (p v : ℕ) (S : ℝ) : ℝ := 2 ^ 20 * (v + 1) ^ 2 * S ^ 2 / 2 ^ p
/-- **The grid serves.** For a player with at most `v` calls for hints, the two advantages differ by at most `cutting`. A grid that
stores `r` places meets the test while `b` is at least `μ`, if `54/2^r ≤ √μ/2^p`, and plain cuts are such a grid. -/
def OnGrid : Prop := ((∀ p r, 0 < p → (Grid.cut p r).Stores r) ∧
    ∀ (Γ : Grid) r μ, Γ.Stores r → 54 / 2 ^ r ≤ √μ / 2 ^ Γ.p → (Γ.above μ).Ok) ∧ ∀ M : Machine, M.Fits → ∀ S, M.Under S → ∀ Γ : Grid, Γ.Ok →
  ∀ (D : Hinted Prop) (v : ℕ), (∀ A t, Law.Calls Sum.isRight (D A t) v) →
  |World.rom.mlwe65 (M.toMlwe D) - World.rom.mlwe65 (M.onGrid Γ D)| ≤ cutting Γ.p v S
/-- **The precision left keeps a margin.** If calls on one row have loads `|c(ζ)|²/k` that add up to at most `B` at each root, and `B`
fits the first precision with `μ` to spare, then the precision left is at least `μ`. -/
def Margin : Prop := ∀ (M : Machine) (T : ℕ) (B μ : ℝ) (xs : List Ask), 2 < (M.row T).σ1 → 2 < (M.row T).σ2 → (∀ x ∈ xs, x.T = T) →
  (∀ j, (xs.map fun x => Complex.normSq (ShortLived.atRoot x.c j) / x.k).sum ≤ B) →
  B / ((M.row T).σ1 ^ 2 - 4) + μ ≤ 1 / M.a1 ^ 2 - 1 / M.π1 ^ 2 → B / ((M.row T).σ2 ^ 2 - 4) + μ ≤ 1 / M.a2 ^ 2 - 1 / M.π2 ^ 2 →
  (xs.foldr M.less M.first - μ • (1 : Precision)).PosSemidef
end Flurry

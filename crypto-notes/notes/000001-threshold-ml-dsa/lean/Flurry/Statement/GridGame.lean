import Flurry.Statement.Grid
import Flurry.Statement.Figures
import Flurry.Statement.Quantum
/-! # The solver for a key, on the grid

The bounds of `Setup` name `toKey`, which keeps a distribution. `toKeyGrid` is the same solver with the sampler of `Grid`: it draws
integers and keeps one vector. It may stand for `toKey` in each bound at the cost `cutting` for each key. The simulator's own draws stay exact
here, and `Samplers` prices their precision. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting}

/-- **To MLWE, for the key with the number `τ`, on the grid `Γ`.** -/
def toKeyGrid (Γ : Grid) (a1 a2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  (G.machine a1 a2).onGrid Γ (toLeak E 𝒜 τ)
/-- The two solvers have nearly one advantage, for any player with a bound on its moves that are no hash calls and at most `v` Reveals, both on all paths, the
shadow of a quantum adversary included.
On the rows of the specification all widths are at most `2^15`. -/
def KeyOnGrid : Prop := (∀ (G : Setting) a1 a2 W, (G.machine a1 a2).Fits → (G.machine a1 a2).Under W → ∀ Γ : Grid, Γ.Ok →
    ∀ (E : Event G) (𝒜 : Player G (Forgery G)) qS qD v τ, Sends 𝒜 qS qD v →
    |World.rom.mlwe65 (toKey a1 a2 E 𝒜 τ) - World.rom.mlwe65 (toKeyGrid Γ a1 a2 E 𝒜 τ)| ≤ cutting Γ.p v W) ∧
  ∀ large N T U (C : Finset (Fin N)) a1 a2, ((Rows.setting large N T U C).machine a1 a2).Under (2 ^ 15)
/-- A spent budget leaves a piece the widths `a₁`, `a₂` with the precision `μ` to spare. -/
def Setting.Spares (G : Setting) (a1 a2 μ : ℝ) : Prop := ∀ D, (G.row D).B / ((G.row D).σ1 ^ 2 - 4) + μ ≤ 1 / a1 ^ 2 - 1 / G.π1 ^ 2 ∧
  (G.row D).B / ((G.row D).σ2 ^ 2 - 4) + μ ≤ 1 / a2 ^ 2 - 1 / G.π2 ^ 2
/-- The rows spare `2^-26`, and above that margin `p + 19` stored places meet the test of `Grid.Ok`. -/
def RowsMargin : Prop := (∀ large N T U (C : Finset (Fin N)),
    (Rows.setting large N T U C).Spares 25 (if large then 6 else 7.5) (1 / 2 ^ 26)) ∧
  ∀ Γ : Grid, Γ.Stores (Γ.p + 19) → (Γ.above (1 / 2 ^ 26)).Ok
/-- The walk, with a flag that rises when a call is refused or leaves a precision under `μ`. -/
def Machine.watched (M : Machine) (Γ : Grid) (μ : ℝ) (x : Ask) (s : Walk × Prop) : PMF (Option Pair × Walk × Prop) :=
  (fun r => (r.1, r.2, s.2 ∨ ¬ (M.Takes x s.1.b ∧ (M.less x s.1.b - μ • (1 : Precision)).PosSemidef))) <$> M.walk Γ x s.1
/-- **The solver's run keeps the margin.** For any player, matrix, vector and grid, the first precision is at least `μ` and the flag
never rises. So a grid has one advantage with the grid that stores as it does above `μ` alone. -/
def Stays : Prop := ∀ (G : Setting) a1 a2 μ, #G.C < G.T → 0 < G.P → G.Keeps a1 a2 → G.Spares a1 a2 μ → let M := G.machine a1 a2
  (M.first - μ • (1 : Precision)).PosSemidef ∧ ∀ (Γ : Grid) (E : Event G) (𝒜 : Player G (Forgery G)) τ,
  (∀ A t (s : Walk), s.b = M.first → Pr ((·.2.2) <$> (toLeak E 𝒜 τ A t).serve
    (fun | .inl y, s => (·, s) <$> call y | .inr x, s => sample (M.watched Γ μ x s)) (s, False)) = 0) ∧
  World.rom.mlwe65 (toKeyGrid Γ a1 a2 E 𝒜 τ) = World.rom.mlwe65 (toKeyGrid (Γ.above μ) a1 a2 E 𝒜 τ)
/-- A grid of 512 places or more that meets the test, or that has centres and samplers right to `2^-p` and always stores its vector to `p + 19` places. -/
def Grid.Serves (Γ : Grid) : Prop := 512 ≤ Γ.p ∧ (Γ.Ok ∨ Γ.Stores (Γ.p + 19))
namespace Setup
/-- **The bounds in numbers, with the solver on such a grid.** The classical one gains `2^-260`. -/
def GridFigures : Prop := ∀ Γ : Grid, Γ.Serves → FiguresWith (toKeyGrid Γ 25 6) Strong.toSis (1.01 / 2 ^ 127 + 1 / 2 ^ 260)
def GridQuantumFigures : Prop := ∀ Γ : Grid, Γ.Serves → QuantumFiguresWith (toKeyGrid Γ 25 6) Strong.toSis (1 / 2 ^ 155)
/-- **The solver on the grid is a quantum program** around a quantum adversary, with the counts and tables of `Solvers`. The walk
runs on its classical side, at Reveals alone. -/
def GridSolver : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI → ∀ (Γ : Grid) a1 a2 τ,
  Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
    toKeyGrid Γ a1 a2 Strong.Past (Strong.wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2)
    Tables.size Tables.Same 2 (8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w)
end Setup
end Flurry

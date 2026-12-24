import HelpedWhiteout.Statement.Quantum
import Flurry.Statement.Grid
/-! # The solver for the key on a grid

`Sessions.toKey` keeps a distribution and draws from integrals, which no machine can do. `Flurry.Machine.onGrid` is the same reduction as a program
that draws integers and keeps one vector, with centres and samplers that are right to `p` binary places. This file joins it to the bounds on
rung 2. The precision matrix and the test of the budget stay exact, the solver of SelfTargetMSIS draws exact Gaussians, and work is not counted. -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Finset Flurry
variable {G : Setting} {w : ℕ}
/-- **To MLWE, on the grid `Γ`.** -/
def Sessions.toKeyGrid (Γ : Grid) (a1 a2 : ℝ) (B : Sessions.Caller G w) : World.rom.Distinguisher (Vec 6 Fq) :=
  (Nonces.machine G.row G.π1 G.π2 a1 a2).onGrid Γ (Nonces.deferred G.row (Sessions.player Sessions.won B))
/-- A spent budget leaves the widths `a` with the precision `μ` to spare. -/
def Setting.Spares (G : Setting) (a1 a2 μ : ℝ) : Prop :=
  G.B / (G.σ1 ^ 2 - 4) + μ ≤ 1 / a1 ^ 2 - 1 / G.π1 ^ 2 ∧ G.B / (G.σ2 ^ 2 - 4) + μ ≤ 1 / a2 ^ 2 - 1 / G.π2 ^ 2
/-- **The grid serves.** The two solvers have nearly one advantage, it does not matter how a grid stores its vector below the spare precision,
and the solver on the grid is a quantum program around a quantum adversary, with the counts of `Solvers`. -/
def KeyOnGrid : Prop := ∀ (G : Setting) (w : ℕ) (Γ : Grid) a1 a2,
  (Nonces.Keeps G.row G.π1 G.π2 a1 a2 → ∀ B : Sessions.Caller G w,
    (∀ W n, (Nonces.machine G.row G.π1 G.π2 a1 a2).Under W → Γ.Ok → Sends Sessions.Call.isAsk B n →
      |World.rom.mlwe65 (Sessions.toKey a1 a2 B) - World.rom.mlwe65 (Sessions.toKeyGrid Γ a1 a2 B)| ≤ cutting Γ.p n W) ∧
    ∀ μ, G.Spares a1 a2 μ →
      World.rom.mlwe65 (Sessions.toKeyGrid Γ a1 a2 B) = World.rom.mlwe65 (Sessions.toKeyGrid (Γ.above μ) a1 a2 B)) ∧
  Solves (G := G) (w := w) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Sessions.toKeyGrid Γ a1 a2 (front 𝒜) i.1 i.2) Tables.size Tables.Same 2
    ((G.most + 4) * (G.N + 2) + 7 * w)
/-- **The bounds in numbers, with the solver on a grid** of 512 places or more that meets the test of `Grid.Ok`, or stores its vector to `p + 23`
places, since the rows spare `2^-34`. On each row and for each adversary, the shadow of a quantum one included, the term of MLWE in
`Rows.Figures` and `Rows.QuantumFigures` is at most that of this solver and `2^-330`, under the factor of that bound. -/
def Rows.GridFigures : Prop := ∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 100 →
  let G := Rows.setting N T f m most C pick
  G.Spares 8.9 6 (1 / 2 ^ 34) ∧ ∀ Γ : Grid, 512 ≤ Γ.p → Γ.Ok ∨ Γ.Stores (Γ.p + 23) →
  ∀ (w qS : ℕ) (𝒜 : Adversary G w), Sends Move.isAsk 𝒜 qS → requests G qS ≤ 2 ^ 64 →
  |World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))| ≤ |World.rom.mlwe65 (Sessions.toKeyGrid Γ 8.9 6 (front 𝒜))| + 1 / 2 ^ 330
end HelpedWhiteout

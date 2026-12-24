import Ml87.Glaze.Game.Statement.Closed
import Ml87.Glaze.JointTest.Statement.Published
/-! # Glaze: the closed bounds at the published form of SelfTargetMSIS

The two bounds of `Statement/Closed` with their whole factors, where SelfTargetMSIS has its published form with one oracle (`Ml87/Glaze/Common/Ladder/Statement/OneOracle`). Games, premises,
forgers and limits are those of that file. The price `oracleLoss` is read at the forger's count of hash calls and three calls more. It is near `2⁻²⁰³` at `2¹²⁸` calls and
`2^-150.4` at the cap of `2¹⁸⁰` (both computed by code/calc/variants/glaze_87_lean_figures.py), far below the term of the argument. The solver of the published form
makes at most five calls more than the forger, and both claims state this count. The verifier of the game still reads at most 256 bytes in SampleInBall. The step to a verifier that reads on
costs about `q/2³³¹` more for `q` calls, and these bounds do not include it.

**Category 5 is not reached.** The other problem stays MLWE at narrow widths or grid MLWE. `PublishedPrinted` also names `8192 + 262 r` advantages against ring-LWE and module-LWE of the engine for `r` runs,
one against the PRF and one against the hash of the channels. At advantages that are not negative the argument at 192 bits costs `Q/2^191.8`, so no bound here falls under `2⁻¹⁶⁹`, and the caps end at `2¹⁸⁰` calls.
Its twin at ML-DSA-65 is `Glaze/Game/Statement/Published`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
open Common.Ladder (stmsisPublished toOne oracleLoss)

/-- The sum `advantages`, with the solver that `toOne` makes for the published form in place of the solver with two calls. -/
def published {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : ℝ :=
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) (fun a t => do let o ← sample known; accepting B o a (t + image a.2 o.secret)) +
      stmsisPublished (toOne (solving known B))
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      stmsisPublished (toOne (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B))
/-- The price at the count of `Closed` and `ClosedPrinted`. -/
def Numbers.oneOracle (n : Numbers) : ℝ := oracleLoss (n.total + 2 ^ 22 * n.Qa + 3)
/-- **`FactorOverCoins` at the published form**, with the count of the calls of its solver. -/
def PublishedOverCoins : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
    n.onLattices Γ.ρ 0.55 (published U (solver C n Qr U j A) + n.oneOracle) ∧
  ∀ known a t, Law.Calls (fun _ => true) (toOne (solving known (solver C n Qr U j A)) a t) (n.total + 2 ^ 22 * n.Qa + 5)
/-- **`FactorPrinted` at the published form**, with the count of the calls of its solver. -/
def PublishedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 290 + n.Qa / 2 ^ 204 +
    1.072 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    n.onLattices Γ.ρ 0.67 (published U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))) + n.oneOracle))) ∧
  ∀ known a t, Law.Calls (fun _ => true)
    (toOne (solving known (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A))))) a t) (n.total + 2 ^ 22 * n.Qa + 5)

end Glaze.Game

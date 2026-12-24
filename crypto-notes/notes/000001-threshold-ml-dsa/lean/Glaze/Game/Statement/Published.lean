import Glaze.Game.Statement.Closed
import JointTest.Statement.Published
/-! # Glaze: the closed bounds at the published form of SelfTargetMSIS

The bounds `Closed` and `ClosedPrinted` of `Statement/Closed`, where SelfTargetMSIS has its published form with one oracle (`Common/Ladder/Statement/OnSupport`, whose limits hold here). Games, premises,
forgers and limits are those of that file. The verifier of the game still reads at most 256 bytes in SampleInBall. The step to a verifier that reads on costs at most about `h / 2⁴⁰⁰` more for `h` calls of the hash
(by reading), and no bound includes it.

**Counts.** Both claims keep the forger's count of hash calls, and they count the calls of the solver of the published form, at most five more. No count holds the calls `q` of `G` in `PublishedPrinted`, which have no cap.
Each solver draws about `2³³` entries for such a call, so the lattice terms have content only under about `2¹⁶⁰` calls of `G` by estimate.

**The price** is `(k + 2)² / 2³⁸⁴ + (k + 3) / 2⁴⁰⁰` at `k = Q + 2²² Qa + 3`, the forger's count of hash calls and three calls more, where `Q` is `Numbers.total`. It stands beside the advantage, under the same factors.
It is near `2⁻¹²⁸` at `k = 2¹²⁸` and `2⁻²⁴` at the cap of `2¹⁸⁰`. It passes the floor `2⁻¹⁹²` of the maximum at `k = 2⁹⁶`, and from there on it leads the two other terms of the maximum that are no advantages.
With the factor of `Closed` it passes the term for failed proofs at `Qa = 2⁷²` near `2^146.4`, and the term for links at `Qr = 2⁶⁴` near `2^158.1` (all computed). Within the caps it stays under the term
`Q / 2^191.8` of the argument at 192 bits by a factor of `2¹⁰` (`PublishedPrice`). It is small beside that argument alone. The forms of `Closed` and `ClosedPrinted` with the argument at 228 bits (`Quantum/At228`) have the same caps and the term `Q / 2^229.1`.
There the price would pass this term from `2^153.8` calls on, and lead the terms that are no advantages from about `2¹⁵⁸` at `Qr = 2⁶⁴` (computed).

**Not joined** to the published form are the bounds at 228 bits, `ClosedAll`, and the bounds at real errors, at integer secrets, by parts, with streams, in numbers, with heavy draws by a program, with key generation and against quantum queries.

**Category 3 is not reached.** The adversary is classical, and the caps end at `2¹⁸⁰` calls. The other problem stays MLWE at narrow widths or grid MLWE. The term for links is `2^-130.7` for one first step of a pool and
`2^-66.7` at `Qr = 2⁶⁴`, where it leads the term of the argument up to about `2¹²⁵` calls. Failed proofs cost `Qa / 2¹⁶²`. `PublishedPrinted` also holds `r / 2^130.7` for `r` runs of the engine, and it names `8192 + 262 r`
advantages against ring-LWE and module-LWE of the engine, one against the PRF and one against the hash of the channels. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
open Common.Ladder (stmsisPublished toOne oracleLoss)

/-- The sum `hardness`, where the advantage of the solver with two calls gives way to the price `x` plus the advantage of the solver that `toOne` makes for the published form. -/
def published {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) (x : ℝ) : ℝ :=
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ 7.2 1.475) (fun a t => do let o ← sample known; accepting B o a (t + image a.2 o.secret)) +
      (stmsisPublished (toOne (solving known B)) + x)
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    (1 + 2⁻¹ ^ 16) * (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      (stmsisPublished (toOne (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)) + x))
/-- The price at the count of `Closed` and `ClosedPrinted`. -/
def Numbers.oneOracle (n : Numbers) : ℝ := oracleLoss (n.total + 2 ^ 22 * n.Qa + 3)
/-- **`Closed` at the published form**, with the counts of the forger and of the solver. -/
def PublishedOverCoins : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (published U (solver C n Qr U j A) n.oneOracle) ∧
  (∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)) ∧
  ∀ known a t, Law.Calls (fun _ => true) (toOne (solving known (solver C n Qr U j A)) a t) (n.total + 2 ^ 22 * n.Qa + 5)
/-- **`ClosedPrinted` at the published form**, with the counts of the forger and of the solver. -/
def PublishedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (published U B n.oneOracle + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  (∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)) ∧
  ∀ known a t, Law.Calls (fun _ => true) (toOne (solving known B) a t) (n.total + 2 ^ 22 * n.Qa + 5)
/-- **The size of the price.** Within the caps, the price under the larger factor of the two claims is at most `2⁻¹⁰` times the term of the argument. -/
def PublishedPrice : Prop := AtCounts fun _ n => 2 ^ (0.56 : ℝ) * 1.55 * ((1 + 2⁻¹ ^ 16) * n.oneOracle) ≤ 2⁻¹ ^ 10 * (n.total / 2 ^ (191.8 : ℝ))

end Glaze.Game

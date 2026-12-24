import Glaze.Finer.Game.Statement.All
import Glaze.Finer.Game.Statement.Heavy
import Glaze.Finer.Game.Statement.KeyRate
-- A copy of `Glaze.Game.Statement.Closed` for cells of 11 bits and more signers.
/-! # Glaze: the bound for a named dealer and a written sampler of heavy draws

The claims of `Statement/Whole` and `Statement/All` for one setting on each row: the rotation and the steering of the specification, the dealer of
`Statement/KeyRate` on any list of signer sets, and the sampler of `Statement/Heavy`. No premise on the dealer, on heavy draws or on a figure is left.
The claims on the engine still ask that the signers' programs meet the table of precisions, which the programs of the code do if their starting values have 21 bits (`CodeMeets`).

What these files keep ideal stays ideal. Dealer and sampler compute with exact reals, and the sampler's draws on the line have no program. The dealer
tries the specification's rule first and then further rules, and it makes none of the other refusals of section 5. Its weights are not the specification's (`Statement/KeyWeights`), and they leave nearly the same
variance. So no key of the specification's dealer or of the crate is covered. The end problems are those that
`Statement/All` lists, with grid MLWE at deviations down to 7.1982 and 1.4666. `Statement/ContinuousEnds` ends `Closed` at real errors, and `Statement/Integer` at integer errors.
`Witness/WireSigns` shows that the game on real messages signs with a positive chance at exact draws. No rate is shown, and no run with samplers. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- The setting of a row, for the list `L` of signer sets. -/
def Row.written (ρ : Row) (L : Finset (Party ρ) → Prop) : Setting :=
  ⟨ρ, .spec, ρ.dealer L, .spec ρ.T' ρ.dev₂, Heavy.sampler ρ (2 ^ 19)⟩
/-- The proved figures with `1.18` in the place of `R`, a loop of `2¹⁶ - 2` rounds, and the counts. -/
def Numbers.proved (Qa Qs q qM : ℕ) : Numbers :=
  ⟨1.18, 1 + 0.243 / 2 ^ 72, 2⁻¹ ^ 212, 2⁻¹ ^ 169, 2⁻¹ ^ 185, 5975, Qa, Qs, 2 ^ 16 - 2, q, qM, 2⁻¹ ^ 272⟩
/-- A claim for each row, list of sets and counts within the caps. The number `Qr` of first steps of pools has no cap here, and its term `Qr/2^130.7`
passes that of the argument up to `2^61.1 Qr` calls. -/
def AtCounts (claim : Setting → Numbers → Prop) : Prop := ∀ ρ ∈ rows, ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 180 → claim (ρ.written L) (.proved Qa Qs q qM)

/-- **Over ideal coins, with exact draws.** The factor `2^0.43 · 1.18` on `hardness` is under `2^0.67`, also with the price of the step to the grid, which lies
inside `hardness` (`FactorOverCoins`). -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j A)) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)
/-- **On the engine with real messages, with seeds and samplers.** The routine meets the table of precisions at `2^-44.2`, where Table 9 has `2⁻⁴⁴`. The printed
programs meet it if their series are sharp (`ProgramsMeet`). The samplers raise the factor on `hardness` to at most `2^0.78`. The numbers `d` of deals and `r` of runs are free. The
term for deals falls under `2⁻⁶⁴` at `d = 24` and under `2⁻¹²⁸` at `d = 48`, and `OnWire.Small` sums the terms of the engine and its channels at caps on `r`, `m`, `q`
and tags. `Statement/InNumbers` caps all counts. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey d n Qr) Φ) m q, P.Meets (2 ^ (-44.2 : ℝ)) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.2 : ℝ)))
    (n.inPrint Qr (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))
/-- **The same in print**, at the precision of Table 9 and 256 deals. The factor `2^0.54 · 1.18` on `hardness` is under `2^0.78`, also with the
price of the step to the grid (`FactorPrinted`). `All.Figure` puts the terms outside the maximum that are no advantages under `2⁻⁶³` at its caps, with `2¹²⁸` calls. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.067 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.54 : ℝ) * 1.18 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)

/-! ## The whole factor on the lattice advantages -/
/-- The plain sum of the two advantages in `hardness`, for the same solvers, with no price for the step to the grid. -/
def advantages {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : ℝ :=
  let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)
/-- The lattice part of a bound: the factor `2^b`, which holds the price of the step to the grid (`GridCost`), on the larger of `2⁻¹⁹²` and the
advantages `x`, and on the remainder of the sampler and collisions. -/
def Numbers.onLattices (n : Numbers) (b x : ℝ) : ℝ :=
  2 ^ b * (max (2⁻¹ ^ 192) x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **`Closed` with its whole factor**, `2^0.67`. -/
def FactorOverCoins : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
    n.onLattices 0.67 (advantages U (solver C n Qr U j A))
/-- **`ClosedPrinted` with its whole factor**, `2^0.78`. The factor of the engine, under 1.0003 at `2⁶⁴` runs, lies in
`OnWire.total`. -/
def FactorPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.067 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    n.onLattices 0.78 (advantages U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))

end Glaze.Game

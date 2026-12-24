import Ml87.Glaze.Game.Statement.All
import Ml87.Glaze.Game.Statement.Heavy
import Ml87.Glaze.Game.Statement.KeyRate
-- A copy of `Glaze.Game.Statement.Closed` at the constants of ML-DSA-87.
/-! # Glaze: the bound for a named dealer and a written sampler of heavy draws

The claims of `Statement/Whole` and `Statement/All` for one setting on each row, which serves all sizes that the table has for the key of this row: the rotation and the steering of the specification, the dealer of
`Statement/KeyRate` on any list of signer sets, and the sampler of `Statement/Heavy`. No premise on the dealer, on heavy draws or on a figure is left.
The claims on the engine still ask that the signers' programs meet the table of precisions, which the programs of the code do if their starting values have 21 bits (`CodeMeets`).

What these files keep ideal stays ideal. Dealer and sampler compute with exact reals, and the sampler's draws on the line have no program. The dealer
tries the specification's rule first and then further rules, and it makes none of the other refusals of section 5. Its weights are not the specification's (`Statement/KeyWeights`), and they leave nearly the same
variance. So no key of the specification's dealer or of the crate is covered. The end problems are those that
`Statement/All` lists, with grid MLWE at the deviations 0.9995 and 0.6622, or 0.9995 on both parts, on the nine rows with `T < N`. `Statement/ContinuousEnds` ends `Closed` at real errors there.
`Statement/Published` ends the bounds with their whole factors at the published form of SelfTargetMSIS.
`Witness/WireSigns` shows that the game on real messages signs with a positive chance at exact draws. No rate is shown, and no run with samplers. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- The setting for the key of a row, with all sizes that the table has for this key and the list `L` of signer sets. All blocks have the length `K` of `ρ`,
where the specification gives each size its own. A list with sets of the size of `ρ` alone gives the named dealer's key for this size,
with the specification's length of blocks. -/
def Row.written (ρ : Row) (L : Finset (Party ρ) → Prop) : Setting :=
  let Δ := ρ.familyDealer L; ⟨ρ, .spec, Δ, Δ.steering, fun t => Heavy.sampler (Δ.row t) (2 ^ 19)⟩
/-- The proved figures with `1.1` in the place of `R`, a loop of `2¹⁶ - 2` rounds, and the counts. -/
def Numbers.proved (Qa Qs q qM : ℕ) : Numbers :=
  ⟨1.1, 1 + 0.23 / 2 ^ 72, 2⁻¹ ^ 212, 2⁻¹ ^ 169, 2⁻¹ ^ 185, 5975, Qa, Qs, 2 ^ 16 - 2, q, qM, 2⁻¹ ^ 272⟩
/-- A claim for each row, list of sets and counts within the caps. The number `Qr` of first steps of pools has no cap here, and its term `Qr/2^130.7`
passes that of the argument up to `2^61.1 Qr` calls. -/
def AtCounts (claim : Setting → Numbers → Prop) : Prop := ∀ ρ ∈ rows, ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 180 → claim (ρ.written L) (.proved Qa Qs q qM)

/-- **Over ideal coins, with exact draws.** The factor `2^0.41 · 1.1` on `hardness` is under `2^0.55`. At `T < N` the price of the step to the grid lies inside
`hardness` and comes on top (`FactorOverCoins`). -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j A)) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)
/-- **On the engine with real messages, with seeds and samplers.** The routine meets the table of precisions at `2^-44.4`, where Table 9 has `2⁻⁴⁴`. The printed
programs meet it if their series are sharp (`ProgramsMeet`). The samplers raise the factor on `hardness` to at most `2^0.67`. The numbers `d` of deals and `r` of runs are free. The
term for deals falls under `2⁻⁶⁴` at `d = 19` and under `2⁻¹²⁸` at `d = 38`, and `OnWire.Small` sums the terms of the engine and its channels at caps on `r`, `m`, `q`
and tags. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey d n Qr) Φ) m q, P.Meets (2 ^ (-44.4 : ℝ)) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.4 : ℝ)))
    (n.inPrint Qr (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))
/-- **The same in print**, at the precision of Table 9 and 256 deals. The factor `2^0.53 · 1.1` on `hardness` is under `2^0.67`, and at `T < N` the
price of the step to the grid comes on top (`FactorPrinted`). `All.Figure` puts the terms outside the maximum that are no advantages under `2⁻⁶³` at its caps, with `2¹²⁸` calls. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 290 + n.Qa / 2 ^ 204 +
    1.072 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)

/-! ## The whole factor on the lattice advantages -/
/-- The plain sum of the two advantages in `hardness`, for the same solvers, with no price for the step to the grid. -/
def advantages {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : ℝ :=
  if Γ.ρ.T = Γ.ρ.N then hardness U B else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)
/-- The lattice part of a bound: the factor `2^b`, with 0.04 bit more at `T < N` for the step to the grid (`GridCost`), on the larger of `2⁻¹⁹²` and the
advantages `x`, and on the remainder of the sampler and collisions. -/
def Numbers.onLattices (n : Numbers) (ρ : Row) (b x : ℝ) : ℝ :=
  2 ^ (if ρ.T = ρ.N then b else b + 0.04) * (max (2⁻¹ ^ 192) x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **`Closed` with its whole factor**, `2^0.55` at `T = N` and `2^0.59` at `T < N`. -/
def FactorOverCoins : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
    n.onLattices Γ.ρ 0.55 (advantages U (solver C n Qr U j A))
/-- **`ClosedPrinted` with its whole factor**, `2^0.67` at `T = N` and `2^0.71` at `T < N`. The factor of the engine, under 1.0003 at `2⁶⁴` runs, lies in
`OnWire.total`. -/
def FactorPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 290 + n.Qa / 2 ^ 204 +
    1.072 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    n.onLattices Γ.ρ 0.67 (advantages U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))

end Glaze.Game

import Ml87.Glaze.Centred.Game.Statement.Continuous
import Ml87.Glaze.Centred.Game.Statement.Shifted
-- A copy of `Glaze.Centred.Statement.Linked` at the constants of ML-DSA-87.
/-! # The centred row at `T < N`: the ends at MLWE with continuous errors

The bounds of this folder end at grid MLWE. For their solvers, the lattice terms on the grid are at most those at the problem of `Game/Statement/Continuous`. So each bound that rises with `hardness`
or with `lattices` holds at this end too, under an assumption of another form that is at least as strong. This adds no security. The solver for MLWE reads real samples exactly. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- **The two ends under a dealt key.** For each forger, the advantages on the grid are at most `1 + 2⁻¹⁴` times those at continuous errors, both under the price of the step to the grid. -/
def EndsLinked : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → hardness U B ≤ hardnessContinuous U B

namespace Generated
/-- The advantages of `lattices`, with MLWE with continuous errors in place of grid MLWE. -/
def latticesContinuous {Γ : Setting} (U : PieceSet Γ.ρ) (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  gridStep Γ.ρ ((1 + 2⁻¹ ^ 14 : ℝ) * (|continuousMlwe (narrower σ) rounding (normalForm fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 75 k.pk msg s)| +
    World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2)))
/-- **The two ends under a shifted key**, for the solver of `Shifted` and each adversary. The bounds with key generation run this solver. -/
def ShiftedLinked : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Shifter (scheme₃ Γ) _),
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → lattices U (solver' C n Qr U j A) ≤ latticesContinuous U (solver' C n Qr U j A)
end Generated

end Glaze.Game

import Refine.Glaze.Statement.InBytes
/-! # A signer answers, with proofs in the crate's bytes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (fixed lawWith)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

/-- Witness: at one row, with a sound dealer and on one drawn table, an honest signer answers a block with positive chance, for
all functions that read the table. The host does not read φ. In the proof the table is constant on the argument's points, so that openings which the
adversary makes up are accepted, and the direction is zero. -/
def ReachesInBytes : Prop := ∃ (Y : Setup) (R : ℝ) (g : Y.Tables), Y.ρ ∈ rows ∧ Y.Δ.Sound R ∧ Y.C.card < Y.ρ.T ∧ Y.Drawn g ∧
  ∀ (C : Crated Y) V (φ : Form), C.Steers → Vets g (V g (C.X g 0).H) → ∃ A : Player Y, ∃ d ∈ (fixed g Y.S.setup).support,
    ∃ z ∈ (lawWith (host ⟨φ, C.under V⟩ g fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).support,
      z.2.broke = false ∧ z.2.answered ≠ []

end Refine.Glaze.Play

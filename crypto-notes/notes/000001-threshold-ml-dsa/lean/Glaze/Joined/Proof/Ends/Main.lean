import Glaze.Centred.Game.Proof.Grid
import Glaze.Centred.Game.Proof.GridStep
import Glaze.Centred.JointTest.Proof.Ends
import Glaze.Joined.Statement.Numbers
/-! # Key-only forgery and the lattice problems -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.KeyOnly JointTest

/-- A setting of the game with one attempt for a unit, on the row `ρ`. The lemma on the deal reads its row alone. -/
def onRow (ρ : Row) : Game.Setting :=
  ⟨ρ, Rotation.spec, ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => True, fun _ _ => True, fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩, fun _ _ => .plain false 0 0, 
    fun _ _ _ _ _ => Rotation.spec.twist.map fun w => (fun _ => w, 0)⟩
theorem ends : Ends := by
  intro ρ row lt U B
  obtain ⟨split, -⟩ := JointTest.Proof.ends _ B
  refine (keyOnly_le (by positivity) (covers (Γ := onRow ρ) U row lt) B).trans (gridStep_mono ρ ((split _).trans_eq ?_))
  refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis65 (solving known B)) ?_)
  refine (PMF.map_bind ..).trans ?_
  exact congrArg _ (funext fun x => PMF.map_comp ..)
end Glaze.Game.Joined

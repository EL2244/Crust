import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedCheckNarrow
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Quorum
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable [X : MoulinMajority.Rust.Ext]

def keptH (D : Check.Dim) (W : (ℕ → Kp) × (ℕ → Fp) × Kp) (τ : Kp) (e : ℕ) : Kp :=
  D.second.H ⟨fun n => τ * W.1 n, fun p => algebraMap Fp Kp (W.2.1 p), 0⟩ (algebraMap Fp Kp (D.second.at (e + 1)))

end Refine.MoulinMajorityFull.Packed

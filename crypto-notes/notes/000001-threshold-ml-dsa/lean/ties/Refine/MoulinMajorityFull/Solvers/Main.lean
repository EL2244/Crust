import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
import Refine.MoulinMajorityFull.Main.Keys
import Refine.MoulinMajorityFull.Main.Disks
import Refine.MoulinMajorityFull.Main.Unsigned
/-! # Named circuits behind the relay: the theorems -/
namespace Refine.MoulinMajorityFull
open MoulinMajority
theorem relay_is_algorithm : RelayIsAlgorithm := Solvers.relay_is_algorithm
theorem classical_lifted : Lifted := Solvers.lifted_caps
theorem solvers_named : SolversNamed := Solvers.solvers_named
/-- The four bounds on the translated Signer, read at circuits. The premises on words and on the outside class are those of
Main.Signer. -/
theorem bound_signer_at_circuits (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) :
    ForEachVerdict fun win => BoundAtCircuits win N fun G => signerProgram (G := G) E :=
  ⟨Solvers.at_circuits (bound_signer hw E hE laws N), Solvers.at_circuits (bound_signer_keys hw E hE laws N),
    Solvers.at_circuits (bound_signer_disks hw E hE laws N), Solvers.at_circuits (bound_signer_unsigned hw E hE laws N)⟩
/-- The same for classical attackers, over the light simulator. -/
theorem bound_signer_over_light (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) :
    ForEachVerdict fun win => BoundOverLight win N fun G => signerProgram (G := G) E :=
  ⟨Solvers.over_light (bound_signer hw E hE laws N), Solvers.over_light (bound_signer_keys hw E hE laws N),
    Solvers.over_light (bound_signer_disks hw E hE laws N), Solvers.over_light (bound_signer_unsigned hw E hE laws N)⟩
end Refine.MoulinMajorityFull

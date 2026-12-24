import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
import Refine.MoulinMajorityFull.Stock.Witness.Wide
/-! # Registers for the circuits exist -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Witness
open Classical Shared.Games Moulin.Proof Common Stock

/-- At two committees of 67 of 100 there are registers for the circuits of BoundAtCircuits: against ML-KEM, and for each key against
MLWE and SelfTargetMSIS. -/
theorem coded : ∃ _ : Coding (overKem wideKit 0 finCombined (toMany wideKit)) fun _ => false, ∀ κ,
    Nonempty (Coding (overIdeal wideKit 0 finCombined (LightSimulator.deciding wide κ)) fun _ => false) ∧
    Nonempty (Coding (overIdeal wideKit 0 finCombined (LightSimulator.solving wide κ)) fun _ => true) := by
  have : Nonempty (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := ⟨([], 0, 0)⟩
  let A : Attacker wide (Named wide) := reading (Stock.idle ⟨(0 : Fin 200), fun _ => 0, [], [], []⟩)
  obtain ⟨e, caps⟩ := Solvers.lifted_caps wide _ A 0 fun _ => trivial
  have hs : Sends Move.isOra (lifted A).shadow 0 := by rw [e]; exact fun _ => trivial
  obtain ⟨ideal, -, kem, -⟩ := Solvers.solvers_named.2 wide wideKit 0 _ finCombined wide_met.2.1 (Solvers.solvers_named.1 wide wideKit 0).1
  exact (Solvers.circuit_of kem.2.1 caps hs).1.elim fun c => ⟨c, fun κ =>
    ⟨(Solvers.circuit_of (ideal κ).2.2.1.2.1 caps hs).1, (Solvers.circuit_of (ideal κ).2.2.2.2.1 caps hs).1⟩⟩

end Refine.MoulinMajorityFull.Witness

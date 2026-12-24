import Adaptive.Records.Witness.Seeds
import Adaptive.Records.Proof.Weak
/-! # Records and lasting links give ideal frames: the claims hold -/
namespace Adaptive.Records
theorem main : Claim := ⟨realizes, frugal⟩
theorem link : LinkClaim := ⟨logged, steps, lasts, thrifty⟩
theorem linkWeak : WeakClaim := ⟨lastsWeak, unopened, signs⟩
theorem seeds : Direct ∧ Seeded ∧ Wraps ∧ Posed := ⟨directly, seeded, wraps, posed⟩
theorem witnesses : Witness.Claim := Witness.witnesses
theorem linkWitnesses : Witness.LinkClaim := Witness.links
theorem seedWitness : Witness.Derived ∧ Witness.Reads := ⟨Witness.derived_holds, Witness.reads_holds⟩
end Adaptive.Records

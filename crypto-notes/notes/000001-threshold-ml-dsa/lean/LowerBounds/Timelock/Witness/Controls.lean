import LowerBounds.Timelock.Proof.Kem.Claims
import LowerBounds.Timelock.Proof.Far.Claims
/-! # Controls

Three premises are dropped in turn. Dense keys leave the bound on foreign keys empty, a wrap that holds a table of all
ciphertexts breaks the first step of the proof, and a schedule that announces one view later misses a delay. -/
namespace LowerBounds.Timelock
open Finset
open scoped Classical

/-- **Valid keys must be sparse.** If every string is a public key, as when a hash maps a view to a point of a curve,
a program with no advice and no call outputs only foreign keys, for every `Γ`. -/
theorem control_dense {K : Type} [Fintype K] (l : List K) (Γ : K ↪ K) :
    foreign (Tree.ret l : Tree K K (List K)) Γ = l.toFinset := by
  have hs : Function.Surjective Γ := Finite.injective_iff_surjective.1 Γ.injective
  ext y
  obtain ⟨x, rfl⟩ := hs y
  simp [foreign, Tree.run, Tree.calls]

namespace Kem
variable {K Rho Ct Sk : Type*} [Nonempty Rho]

/-- A run that holds the table of ciphertexts: it inverts the table at the challenge and calls the session key there. -/
noncomputable def tableRun (C : Unit → Rho ↪ Ct) (d : (Unit → Ct) × (Unit → Sk)) :
    Tree (Query K Unit Rho Ct) (Answer Unit Ct Sk) Unit :=
  .ask (.session () (Function.invFun (C ()) (d.1 ()))) fun _ => .ret ()

/-- **The wrap must not call the KEM.** A wrap that could call it with no bound on its calls could carry the table of ciphertexts, and one call
then names the sender's coins in every draw, with no secret key. -/
theorem control_table (Γ : K → Unit) (ω : Encaps Unit Rho Ct Sk × (Unit → Rho)) :
    Hit Γ (tableRun ω.1.1) ω ∧ AtMost (tableRun (K := K) (Sk := Sk) ω.1.1 (encapsulated ω)) 1 := by
  refine ⟨⟨.session () (Function.invFun (ω.1.1 ()) (ω.1.1 () (ω.2 ()))),
    by simp [tableRun, Tree.calls, encapsulated], (), ?_⟩, ⟨by norm_num, fun _ => trivial⟩⟩
  simp [coinsOf, Function.leftInverse_invFun (ω.1.1 ()).injective (ω.2 ())]
end Kem

/-- **The binary schedule has no slack.** With leads one view shorter it misses the delay 3 at the view 0. -/
theorem control_short : ¬ (Far.binSched 3 (1 / 4) 4096).ServesAt (1 / 4) 4096 0 := Far.ctl_short

end LowerBounds.Timelock

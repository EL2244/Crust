import Sylvanite.Proof.Math.Quantum.Born
import Sylvanite.Spec.Lemmas.Math.Quantum.Den
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Den
/-! Every step `kstep` of the meaning of a quantum program as a Kraus program satisfies `Sub`. -/
open ENNReal
namespace Sylvanite.Quantum
variable {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]
  {M : Reg Q} (hash : ∀ q, Comp Y RY (R q)) (g : ∀ y, σ → PMF (RY y × σ))

theorem kstep_sub (x : Op R M ⊕ Y) (s : σ) : Sub (kstep hash g x s) := by
  rcases x with (I | q) | y
  · exact I.kraus_sub.map _
  · exact .sample _ _ fun o => (Sub.apply fun ψ => (nsq_permLin _ ψ).le).map _
  · exact .coin _

end Sylvanite.Quantum

import Sylvanite.Spec.Lemmas.Math.Quantum.Born
import Sylvanite.Proof.Math.Quantum.Wp
/-!
Lemmas for the Born rule against `wp`: instruments and permutations keep the squared norm, and `Rep` holds for `apply`
and `map`.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum
variable {W : Type} [Fintype W] {α β X σ : Type} {RX : X → Type}

variable [DecidableEq W]

theorem Instr.sum_nsq (I : Instr W) (ψ : Vec W) : ∑ i, nsq (I.K i *ᵥ ψ) = nsq ψ := by
  simp only [nsq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, I.sum_sq]

theorem Instr.kraus_sub (I : Instr W) : Sub I.kraus :=
  .query _ _ (fun ψ => (I.sum_nsq ψ).le) fun _ => .pure _

omit [DecidableEq W]

namespace Rep

theorem apply (K : Lin W) (ψ φ : Ket W) (h : K ψ.1 = φ.1) :
    Rep (PMF.pure ((), φ)) (apply K) ψ.1 := fun _ _ => by rw [ex_pure, wp_apply, h]

theorem map {p : PMF (α × Ket W)} {m : KProg W α} {ψ} (h : Rep p m ψ) (g : α → β) :
    Rep (p.map fun o => (g o.1, o.2)) (g <$> m) ψ := fun f hf => by
  rw [ex_map, wp_map]; exact h _ fun a => hf _

end Rep

theorem nsq_permLin (e : Equiv.Perm W) (ψ : Vec W) : nsq (permLin e ψ) = nsq ψ :=
  nsq_comp_equiv e.symm ψ

end Sylvanite.Quantum

import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Proof.Math.Sampler.Basic
/-! Probabilities under uniform distributions on finite types. -/
open ENNReal
namespace Sylvanite.Nizk
open Privacy

variable {α β : Type}

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

theorem Pr_U_equiv (e : α ≃ β) (E : β → Prop) : Pr (U α) (fun a => E (e a)) = Pr (U β) E := by
  rw [← Pr_map, uniform_map_equiv]

theorem Pr_U_snd (E : β → Prop) : Pr (U (α × β)) (fun x => E x.2) = Pr (U β) E := by
  rw [← Pr_map, uniform_map_snd]

theorem Pr_U_fst (E : α → Prop) : Pr (U (α × β)) (fun x => E x.1) = Pr (U α) E := by
  rw [← Pr_U_equiv (Equiv.prodComm β α)]
  exact Pr_U_snd E

end Sylvanite.Nizk

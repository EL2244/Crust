import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.Run

open Finset

namespace Aggregate.Iop.Fidelity

theorem laws_limbs : Laws limbs Q.limb :=
  let h := limb_words
  ⟨fun c l _ => h.1 c l, h.2.1, fun i _ => h.2.2.1 i, fun a _ b _ => h.2.2.2.1 a b, h.2.2.2.2.1,
    h.2.2.2.2.2.1, fun a _ b _ => h.2.2.2.2.2.2 a b⟩

end Aggregate.Iop.Fidelity

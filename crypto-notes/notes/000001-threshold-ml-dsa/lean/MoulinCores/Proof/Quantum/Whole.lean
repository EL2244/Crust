import MoulinCores.Proof.Whole
import MoulinCores.Proof.Quantum.Bound
import MoulinCores.Proof.Quantum.Hosts

/-! # The steps, joined for any gains -/
namespace MoulinCores

theorem anyGains_of (h : Shows) : AnyGains :=
  anyGains h stepBeside (stepRuled oneReader goodMatrices) (stepHash fun _ _ _ ok hC => ⟨Inv.first ok hC, fun x _ _ h => Inv.step ok hC h x⟩)
    stepClose

end MoulinCores

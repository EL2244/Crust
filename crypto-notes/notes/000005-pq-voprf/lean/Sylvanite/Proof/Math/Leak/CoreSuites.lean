import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Leak.CoreSuites
import Sylvanite.Proof.Math.Leak.QClients
import Sylvanite.Proof.Math.Leak.ClientSuites
import Sylvanite.Spec.Leak.Data
/-! The client cores of the suites for the parties with the leakage of the code. -/
namespace Sylvanite.Suites
open Final Nizk
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.leak_costs (s : SuiteId) : (s.setting.SL s.shows).Costs (s.setting.XL s.shows)
    (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) (s.P.nMain + 1) 4 :=
  (s.setting.costs_leak (shows_ok ..)).weaken (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) le_rfl

protected theorem _root_.Sylvanite.SuiteId.leakCores (s : SuiteId) : s.setting.LeakCores s.shows (s.simBits - 1) :=
  ⟨shows_ok .., by cases s <;> decide, s.lens, ⟨_, by cases s <;> decide, s.leak_costs⟩, by cases s <;> decide +kernel,
    s.leak_simCore, s.leak_bindCore _, s.leak_keyCore _⟩

protected theorem _root_.Sylvanite.SuiteId.qLeakCores (s : SuiteId) {b} (hb : b ≤ Leak.qBits s.client) : s.setting.QLeakCores s.shows b :=
  have e : b ≤ s.simBits - 1 := hb.trans (by cases s <;> decide +kernel)
  ⟨shows_ok .., by cases s <;> decide, s.lens, ⟨_, by cases s <;> decide, s.leak_costs⟩, by cases s <;> decide +kernel,
    show s.key.cv ≤ 500 by cases s <;> decide +kernel, s.leak_q_simCore hb,
    fun M => Scheme.SimCore.weaken @(s.leak_q_tight M).1 fun _ _ _ _ => add_le_add (qsimFit_anti e ..) le_rfl,
    fun M => Scheme.FitCore.weaken @(s.leak_q_tight M).2 fun _ _ _ _ => qsimFit_anti e ..,
    s.leak_q_bindCore _, s.leak_q_keyCore _, fun hc => s.q_keyAll
      ((Leak.loads _ _ s.setting.costPk.verify).mono (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel))
      (Leak.keyFree _ _) hc le_rfl⟩

protected theorem _root_.Sylvanite.SuiteId.devBitsL (s : SuiteId) (hv : s.verifiable) : s.setting.DevBitsL s.shows s.e := (s.leak_devCore hv) _ _
protected theorem _root_.Sylvanite.SuiteId.qDevBitsL (s : SuiteId) (hv : s.verifiable) : s.setting.QDevBitsL s.shows s.e := (s.leak_q_devCore hv) _ _ _

end Sylvanite.Suites

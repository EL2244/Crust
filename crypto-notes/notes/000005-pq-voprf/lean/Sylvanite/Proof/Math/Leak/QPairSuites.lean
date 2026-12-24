import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.QListSuites
import Sylvanite.Proof.Math.Quantum.RedLeakSuites
import Sylvanite.Proof.Math.Quantum.Beats
import Sylvanite.Proof.Math.Cost.SampGaussSuites
/-! The reductions on lists against forgers, for each suite. -/
namespace Sylvanite.Suites
open Final QPrfL Nizk Quantum
set_option maxRecDepth 8000

protected noncomputable abbrev _root_.Sylvanite.SuiteId.thin (s : SuiteId) (hv : s.verifiable) (pk) := s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩
protected noncomputable def _root_.Sylvanite.SuiteId.pair (s : SuiteId) (hv : s.verifiable) (pk) (π : s.suite.pk.Proof) {Leak} (f : ℕ → Leak) : ((s.thin hv) pk).Pair Leak :=
  ⟨fun _ => s.D.forger f, fun _ => ((s.thin hv) pk).seekOmu s.setting π f⟩
protected noncomputable def _root_.Sylvanite.SuiteId.pairL (s : SuiteId) (hv : s.verifiable) (pk) (π : s.suite.pk.Proof) : ((s.thin hv) pk).Pair Leak.Shown :=
  ⟨fun _ => s.D.forgerL, fun _ => seekOmuT s.shows s.setting (Leak.keptLazy s.C s.cl s.key) ((s.thin hv) pk) π⟩

protected theorem _root_.Sylvanite.SuiteId.pair_holds (s : SuiteId) (hv : s.verifiable) (pk π) {Leak} (f : ℕ → Leak) :
    ((s.pair hv) pk π f).Holds s.plain s.qloss (s.D.spec.mapLeak f) s.D.good := fun M _ _ _ _ κ₁ κ₂ =>
  ⟨s.thinUnforgeable pk f M κ₁ κ₂, (s.searches pk π f M κ₁ κ₂).1⟩
protected theorem _root_.Sylvanite.SuiteId.pairL_holds (s : SuiteId) (hv : s.verifiable) (pk π) : ((s.pairL hv) pk π).Holds s.qtraced s.qloss s.D.specL s.D.good :=
  fun M _ _ _ _ κ₁ κ₂ => ⟨s.thinUnforgeableL pk M κ₁ κ₂, (s.searchesH pk π M κ₁ κ₂).1.toG⟩

end Sylvanite.Suites

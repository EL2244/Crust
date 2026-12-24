import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
import Sylvanite.Spec.Math.Final.Setting
/-! `LazyFits`, the sizes that `lazyRead` relies on, and the fact that every suite meets them. -/
namespace Sylvanite
open _root_.Sylvanite.Comp Suite Seeding Bridge Hash Nizk

namespace Final

variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {k : KeyCfg P}
/-- The sizes that `lazyRead` relies on. -/
structure LazyFits (c : ClientCfg P K) (k : KeyCfg P) : Prop where
  cl : c.B ≤ 2 ^ 64 ∧ c.l ≤ num(17 * nonceBlocks / 256) ∧ c.logN ≤ 31 ∧ c.μ ≤ 100
  pk : k.B ≤ 2 ^ 64 ∧ k.l ≤ num(17 * nonceBlocks / 256) ∧ k.logD ≤ 31

end Final

namespace Suites
open Final Nizk
protected theorem _root_.Sylvanite.SuiteId.lazyFits (s : SuiteId) : LazyFits s.cl s.key := by
  cases s <;> refine ⟨by decide +kernel, ?_⟩ <;>
    (simp only [keyCfg_P192T, keyCfg_V192, keyCfg_V192T, keyCfg_B192, KeyLayout.cfg, KeyLayout.nc_eq]; decide +kernel)

end Suites
end Sylvanite

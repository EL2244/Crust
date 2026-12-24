import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.LazyCosts
/-! Every suite meets `LazySizes`. -/
namespace Sylvanite.Suites
open Final Nizk

protected theorem _root_.Sylvanite.SuiteId.lazySizes (s : SuiteId) : LazySizes s.C s.cl s.key where
  kB := by
    cases s <;>
    · simp only [SuiteId.key, keyCfg_P192T, keyCfg_V192, keyCfg_V192T, keyCfg_B192, KeyLayout.cfg, KeyLayout.nc_eq]
      decide +kernel
  cB := by cases s <;> decide +kernel
  B := by cases s <;> decide +kernel
  n := by cases s <;> decide +kernel
  G := by cases s <;> decide +kernel
  main := by cases s <;> decide +kernel
  tries := by cases s <;> decide +kernel
  cl := by cases s <;> decide +kernel
  pk := by cases s <;> decide +kernel

end Sylvanite.Suites

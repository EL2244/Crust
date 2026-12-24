import Sylvanite.Proof.Math.Live.KeySuiteP192T
import Sylvanite.Proof.Math.Live.KeySuiteV192
import Sylvanite.Proof.Math.Live.KeySuiteV192T
import Sylvanite.Proof.Math.Live.KeySuiteB192
import Sylvanite.Proof.Math.Live.LiftSuites
/-! The rate at which the secrets of a KeyGen attempt pass (K1) and (K2). Written by tools/gen/live_merge.py. -/
open ENNReal
namespace Sylvanite.Suites
open Live

theorem P192T_keyCoins : ((568270 : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤
    Pr suite_P192T.keyCoins fun s => suite_P192T.cert s.wit ∧ s.K2 :=
  (div_le_ofReal (by norm_num)).trans (P192T_keyCoins_of (by norm_num) (by norm_num) P192T_group2)

theorem V192_keyCoins : ((666000 : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤
    Pr suite_V192.keyCoins fun s => suite_V192.cert s.wit ∧ s.K2 :=
  (div_le_ofReal (by norm_num)).trans (V192_keyCoins_of (by norm_num) (by norm_num) V192_group2)

theorem V192T_keyCoins : ((663000 : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤
    Pr suite_V192T.keyCoins fun s => suite_V192T.cert s.wit ∧ s.K2 :=
  (div_le_ofReal (by norm_num)).trans (V192T_keyCoins_of (by norm_num) (by norm_num) V192T_group2)

theorem B192_keyCoins : ((664000 : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤
    Pr suite_B192.keyCoins fun s => suite_B192.cert s.wit ∧ s.K2 :=
  (div_le_ofReal (by norm_num)).trans (B192_keyCoins_of (by norm_num) (by norm_num) B192_group2)

end Sylvanite.Suites

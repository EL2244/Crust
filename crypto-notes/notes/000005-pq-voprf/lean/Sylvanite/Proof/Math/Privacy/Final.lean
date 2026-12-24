import Sylvanite.Proof.Math.Privacy.Concrete
import Sylvanite.Proof.Math.Privacy.Suites
import Sylvanite.Proof.Math.Protocol.Instances
/-! Privacy of one Blind attempt, for the complete suites: the view hides the points within ε₁,
the norm test fails with probability at most ε₂. Written by tools/gen/privacy.py; do not edit. -/
namespace Sylvanite.Privacy
open Suites Nizk

theorem matches_P192T : Matches consts_P192T cP192T :=
  ⟨P192T_blindFits, P192T_maskFits.1, P192T_maskFits.2.1, by decide +kernel, rfl, rfl, rfl⟩

theorem privacy_P192T : ∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ 97 ∧
    suite_P192T.ViewHides (cl_P192T_ok.sim (H := consts_P192T.hashes)) cP192T.Good ε₁ ∧
    suite_P192T.ShortWhp ε₂ :=
  ⟨_, _, errors_le (by decide +kernel),
    viewHides_concrete fits_P192T matches_P192T cl_P192T_ok keyCfg_P192T rfl rfl,
    shortWhp_concrete fits_P192T matches_P192T _⟩

theorem matches_V192 : Matches consts_V192 cV192 :=
  ⟨V192_blindFits, V192_maskFits.1, V192_maskFits.2.1, by decide +kernel, rfl, rfl, rfl⟩

theorem privacy_V192 : ∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ 96 ∧
    suite_V192.ViewHides (cl_V192_ok.sim (H := consts_V192.hashes)) cV192.Good ε₁ ∧
    suite_V192.ShortWhp ε₂ :=
  ⟨_, _, errors_le (by decide +kernel),
    viewHides_concrete fits_V192 matches_V192 cl_V192_ok keyCfg_V192 rfl rfl,
    shortWhp_concrete fits_V192 matches_V192 _⟩

theorem matches_V192T : Matches consts_V192T cV192T :=
  ⟨V192T_blindFits, V192T_maskFits.1, V192T_maskFits.2.1, by decide +kernel, rfl, rfl, rfl⟩

theorem privacy_V192T : ∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ 95 ∧
    suite_V192T.ViewHides (cl_V192T_ok.sim (H := consts_V192T.hashes)) cV192T.Good ε₁ ∧
    suite_V192T.ShortWhp ε₂ :=
  ⟨_, _, errors_le (by decide +kernel),
    viewHides_concrete fits_V192T matches_V192T cl_V192T_ok keyCfg_V192T rfl rfl,
    shortWhp_concrete fits_V192T matches_V192T _⟩

theorem matches_B192 : Matches consts_B192 cB192 :=
  ⟨B192_blindFits, B192_maskFits.1, B192_maskFits.2.1, by decide +kernel, rfl, rfl, rfl⟩

theorem privacy_B192 : ∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ 94 ∧
    suite_B192.ViewHides (cl_B192_ok.sim (H := consts_B192.hashes)) cB192.Good ε₁ ∧
    suite_B192.ShortWhp ε₂ :=
  ⟨_, _, errors_le (by decide +kernel),
    viewHides_concrete fits_B192 matches_B192 cl_B192_ok keyCfg_B192 rfl rfl,
    shortWhp_concrete fits_B192 matches_B192 _⟩

end Sylvanite.Privacy

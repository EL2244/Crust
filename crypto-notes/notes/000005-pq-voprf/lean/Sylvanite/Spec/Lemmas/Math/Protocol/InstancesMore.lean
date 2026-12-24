import Sylvanite.Spec.Math.Protocol.Instances
/-! The four suites meet `BlindFits`, `Bounded`, and `Faithful` with error `2 ^ 16 · 2 ^ -256`. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk

theorem P192T_blindFits : consts_P192T.BlindFits :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem P192T_bounded : suite_P192T.Bounded consts_P192T.ladW.bound.toNat 1320 :=
  Consts.bounded _ P192T_blindFits (by rw [P192T_t_l1]; decide +kernel)
    (by rw [P192T_t_l1]; decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem P192T_faithful : seeded_P192T.Faithful (consts_P192T.coinsCl cl_P192T keyCfg_P192T)
    (consts_P192T.coinsPk cl_P192T keyCfg_P192T) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :=
  Consts.full_faithful cl_P192T_ok keyCfg_P192T_ok
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

theorem V192_blindFits : consts_V192.BlindFits :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem V192_bounded : suite_V192.Bounded consts_V192.ladW.bound.toNat 171472 :=
  Consts.bounded _ V192_blindFits (by rw [V192_t_l1]; decide +kernel)
    (by rw [V192_t_l1]; decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem V192_faithful : seeded_V192.Faithful (consts_V192.coinsCl cl_V192 keyCfg_V192)
    (consts_V192.coinsPk cl_V192 keyCfg_V192) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :=
  Consts.full_faithful cl_V192_ok keyCfg_V192_ok
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

theorem V192T_blindFits : consts_V192T.BlindFits :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem V192T_bounded : suite_V192T.Bounded consts_V192T.ladW.bound.toNat 300076 :=
  Consts.bounded _ V192T_blindFits (by rw [V192T_t_l1]; decide +kernel)
    (by rw [V192T_t_l1]; decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem V192T_faithful : seeded_V192T.Faithful (consts_V192T.coinsCl cl_V192T keyCfg_V192T)
    (consts_V192T.coinsPk cl_V192T keyCfg_V192T) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :=
  Consts.full_faithful cl_V192T_ok keyCfg_V192T_ok
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

theorem B192_blindFits : consts_B192.BlindFits :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem B192_bounded : suite_B192.Bounded consts_B192.ladW.bound.toNat 163817 :=
  Consts.bounded _ B192_blindFits (by rw [B192_t_l1]; decide +kernel)
    (by rw [B192_t_l1]; decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem B192_faithful : seeded_B192.Faithful (consts_B192.coinsCl cl_B192 keyCfg_B192)
    (consts_B192.coinsPk cl_B192 keyCfg_B192) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) :=
  Consts.full_faithful cl_B192_ok keyCfg_B192_ok
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

end Sylvanite.Suites

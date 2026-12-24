import Sylvanite.Proof.Math.Live.AttemptBlind
import Sylvanite.Proof.Math.Privacy.Final
import Sylvanite.Proof.Math.Live.KeySuites
/-! Success rates of one KeyGen and one Blind attempt. Written by tools/gen/live_rates.py; do not edit. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Live Privacy

set_option maxRecDepth 8000 in
theorem P192T_blind {T : ℕ} (hT : T ≤ 2 ^ 424) :
    suite_P192T.BlindFails T ((176 : ℕ) / 1000) ∧ suite_P192T.DummyFails T ((176 : ℕ) / 1000) :=
  blind_concrete cl_P192T_ok keyCfg_P192T fits_P192T matches_P192T rfl rfl
    (kn := ⟨⟨3174111 / 1000, 438129 / 2500000, 95297 / 100000, 1096879356561, 4000⟩, ⟨221424581 / 1000, 2018171 / 10000000, 888037 / 1000000, 1082833081739, 20000⟩, ⟨1733 / 250, 488783 / 2500000, 5639 / 6250, 1087104934498, 3000⟩, 9243 / 1000, 492874, 5⟩)
    (X₀ := 161363031933) (X₁ := 70351903813253) (u₀ := (43 / 250)) (u₁ := (201 / 1000)) (e₀ := 82347) (e₁ := 61847)
    (by decide +kernel) (by decide +kernel) hT

theorem P192T_blindFails : suite_P192T.BlindFails (2 ^ 232) ((176 : ℕ) / 1000) :=
  (P192T_blind (Nat.pow_le_pow_right two_pos (by norm_num))).1

theorem P192T_dummyFails : suite_P192T.DummyFails (2 ^ 424) ((176 : ℕ) / 1000) := (P192T_blind le_rfl).2

set_option maxRecDepth 8000 in
theorem P192T_keyRate : suite_P192T.KeyRate (2 ^ 41) ((531 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_P192T_ok cl_P192T rfl P192T_maskFits.2.2 (by decide +kernel)
    (X := 12118) (u := (18 / 125)) (e := 64832) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) P192T_keyCoins

set_option maxRecDepth 8000 in
theorem P192T_keyRateFar : suite_P192T.KeyRate (2 ^ 45) ((531 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_P192T_ok cl_P192T rfl P192T_maskFits.2.2 (by decide +kernel)
    (X := 12118) (u := (18 / 125)) (e := 64832) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) P192T_keyCoins

set_option maxRecDepth 8000 in
theorem V192_blind {T : ℕ} (hT : T ≤ 2 ^ 424) :
    suite_V192.BlindFails T ((176 : ℕ) / 1000) ∧ suite_V192.DummyFails T ((176 : ℕ) / 1000) :=
  blind_concrete cl_V192_ok keyCfg_V192 fits_V192 matches_V192 rfl rfl
    (kn := ⟨⟨935569753 / 1000, 863907 / 5000000, 479879 / 500000, 1097606431984, 2000⟩, ⟨10389207197963 / 500, 175359 / 1000000, 476339 / 500000, 1096845261441, 2000⟩, ⟨6001 / 1000, 881343 / 5000000, 950217 / 1000000, 1096548321291, 1000⟩, 686721 / 500, 49617884140, 1⟩)
    (X₀ := 39729897884819239) (X₁ := 32617411910034952848851072) (u₀ := (21 / 125)) (u₁ := (23 / 125)) (e₀ := 86241) (e₁ := 82562)
    (by decide +kernel) (by decide +kernel) hT

theorem V192_blindFails : suite_V192.BlindFails (2 ^ 232) ((176 : ℕ) / 1000) :=
  (V192_blind (Nat.pow_le_pow_right two_pos (by norm_num))).1

theorem V192_dummyFails : suite_V192.DummyFails (2 ^ 424) ((176 : ℕ) / 1000) := (V192_blind le_rfl).2

set_option maxRecDepth 8000 in
theorem V192_keyRate : suite_V192.KeyRate (2 ^ 41) ((620 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_V192_ok cl_V192 rfl V192_maskFits.2.2 (by decide +kernel)
    (X := 30231181) (u := (163 / 1000)) (e := 68332) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) V192_keyCoins

set_option maxRecDepth 8000 in
theorem V192_keyRateFar : suite_V192.KeyRate (2 ^ 45) ((620 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_V192_ok cl_V192 rfl V192_maskFits.2.2 (by decide +kernel)
    (X := 30231181) (u := (163 / 1000)) (e := 68332) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) V192_keyCoins

set_option maxRecDepth 8000 in
theorem V192T_blind {T : ℕ} (hT : T ≤ 2 ^ 424) :
    suite_V192T.BlindFails T ((177 : ℕ) / 1000) ∧ suite_V192T.DummyFails T ((177 : ℕ) / 1000) :=
  blind_concrete cl_V192T_ok keyCfg_V192T fits_V192T matches_V192T rfl rfl
    (kn := ⟨⟨33028793 / 25, 863907 / 5000000, 479879 / 500000, 1097606431984, 2000⟩, ⟨7493877191511 / 250, 544 / 3125, 956171 / 1000000, 1097237922689, 5000⟩, ⟨1089 / 200, 855679 / 5000000, 964361 / 1000000, 1098028976129, 1000⟩, 686721 / 500, 71842591761, 1⟩)
    (X₀ := 56155568961224338) (X₁ := 38149223952542360126550564) (u₀ := (79 / 500)) (u₁ := (183 / 1000)) (e₀ := 86395) (e₁ := 79999)
    (by decide +kernel) (by decide +kernel) hT

theorem V192T_blindFails : suite_V192T.BlindFails (2 ^ 232) ((177 : ℕ) / 1000) :=
  (V192T_blind (Nat.pow_le_pow_right two_pos (by norm_num))).1

theorem V192T_dummyFails : suite_V192T.DummyFails (2 ^ 424) ((177 : ℕ) / 1000) := (V192T_blind le_rfl).2

set_option maxRecDepth 8000 in
theorem V192T_keyRate : suite_V192T.KeyRate (2 ^ 41) ((617 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_V192T_ok cl_V192T rfl V192T_maskFits.2.2 (by decide +kernel)
    (X := 60461739) (u := (163 / 1000)) (e := 68335) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) V192T_keyCoins

set_option maxRecDepth 8000 in
theorem V192T_keyRateFar : suite_V192T.KeyRate (2 ^ 45) ((617 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_V192T_ok cl_V192T rfl V192T_maskFits.2.2 (by decide +kernel)
    (X := 60461739) (u := (163 / 1000)) (e := 68335) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) V192T_keyCoins

set_option maxRecDepth 8000 in
theorem B192_blind {T : ℕ} (hT : T ≤ 2 ^ 424) :
    suite_B192.BlindFails T ((174 : ℕ) / 1000) ∧ suite_B192.DummyFails T ((174 : ℕ) / 1000) :=
  blind_concrete cl_B192_ok keyCfg_B192 fits_B192 matches_B192 rfl rfl
    (kn := ⟨⟨1144353553 / 1000, 1658753 / 10000000, 489767 / 500000, 1099035010173, 2000⟩, ⟨6441342396097 / 200, 1654357 / 10000000, 490417 / 500000, 1099094571863, 2000⟩, ⟨5479 / 1000, 414453 / 2500000, 979811 / 1000000, 1099048084931, 1000⟩, 686721 / 500, 79181119942, 1⟩)
    (X₀ := 105484304728642153) (X₁ := 253161673444605202696956858) (u₀ := (129 / 1000)) (u₁ := (151 / 1000)) (e₀ := 85275) (e₁ := 81720)
    (by decide +kernel) (by decide +kernel) hT

theorem B192_blindFails : suite_B192.BlindFails (2 ^ 232) ((174 : ℕ) / 1000) :=
  (B192_blind (Nat.pow_le_pow_right two_pos (by norm_num))).1

theorem B192_dummyFails : suite_B192.DummyFails (2 ^ 424) ((174 : ℕ) / 1000) := (B192_blind le_rfl).2

set_option maxRecDepth 8000 in
theorem B192_keyRate : suite_B192.KeyRate (2 ^ 41) ((618 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_B192_ok cl_B192 rfl B192_maskFits.2.2 (by decide +kernel)
    (X := 30273051) (u := (163 / 1000)) (e := 68332) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) B192_keyCoins

set_option maxRecDepth 8000 in
theorem B192_keyRateFar : suite_B192.KeyRate (2 ^ 45) ((618 : ℕ) / 1000) :=
  keyRate_concrete keyCfg_B192_ok cl_B192 rfl B192_maskFits.2.2 (by decide +kernel)
    (X := 30273051) (u := (163 / 1000)) (e := 68332) (by decide +kernel)
    (Nat.pow_le_pow_right two_pos (by norm_num)) B192_keyCoins

end Sylvanite.Suites

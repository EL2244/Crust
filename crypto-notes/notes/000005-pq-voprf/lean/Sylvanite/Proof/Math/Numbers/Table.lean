import Sylvanite.Spec.Math.Numbers.Table
import Sylvanite.Proof.Math.Numbers.Check
import Sylvanite.Proof.Math.Privacy.Final
import Sylvanite.Proof.Math.Numbers.Session
/-! The table of bounds in params/bounds.md. Written by tools/gen/table.py; do not edit. -/
open ENNReal
namespace Sylvanite.Numbers
open Suites Nizk Privacy Math.Projection
set_option maxRecDepth 8000

def repairText : ℕ × ℕ := (2021, 2045)

theorem table_P192T : Holds consts_P192T cl_P192T keyCfg_P192T cP192T inputs_P192T shown_P192T :=
  holds_of_checks (k := ⟨389466909 / 5000000, 70602078389541626, 7961487 / 1000000⟩)
    (by constructor <;> decide +kernel) ⟨fits_P192T, matches_P192T⟩
    ⟨sound_P192T_xi, sound_P192T_w, sound_P192T_guard⟩

theorem tableLean_P192T : (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ shown_P192T.leanAtt ∧
      suite_P192T.ViewHides (cl_P192T_ok.sim (H := consts_P192T.hashes)) cP192T.Good ε₁ ∧
      suite_P192T.ShortWhp ε₂) ∧
    Simulated suite_P192T (cl_P192T_ok.sim (H := consts_P192T.hashes)) cP192T.Good shown_P192T.leanSes :=
  ⟨privacy_P192T, SuiteId.P192T.simulated⟩

theorem repair_P192T : Repair (2 ^ cl_P192T.logN) cl_P192T.l (cl_P192T.k + cl_P192T.l) cl_P192T.g repairText.1 repairText.2 ∧
    Repair (2 ^ keyCfg_P192T.logD) keyCfg_P192T.l keyCfg_P192T.dq keyCfg_P192T.g repairText.1 repairText.2 := by
  rw [Repair, Repair, Nat.choose_eq_fast_choose]; decide +kernel

theorem table_V192 : Holds consts_V192 cl_V192 keyCfg_V192 cV192 inputs_V192 shown_V192 :=
  holds_of_checks (k := ⟨12413207 / 156250, 64368429595488634, 349213 / 250000⟩)
    (by constructor <;> decide +kernel) ⟨fits_V192, matches_V192⟩
    ⟨sound_V192_xi, sound_V192_w, sound_V192_guard⟩

theorem tableLean_V192 : (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ shown_V192.leanAtt ∧
      suite_V192.ViewHides (cl_V192_ok.sim (H := consts_V192.hashes)) cV192.Good ε₁ ∧
      suite_V192.ShortWhp ε₂) ∧
    Simulated suite_V192 (cl_V192_ok.sim (H := consts_V192.hashes)) cV192.Good shown_V192.leanSes :=
  ⟨privacy_V192, SuiteId.V192.simulated⟩

theorem repair_V192 : Repair (2 ^ cl_V192.logN) cl_V192.l (cl_V192.k + cl_V192.l) cl_V192.g repairText.1 repairText.2 ∧
    Repair (2 ^ keyCfg_V192.logD) keyCfg_V192.l keyCfg_V192.dq keyCfg_V192.g repairText.1 repairText.2 := by
  rw [Repair, Repair, Nat.choose_eq_fast_choose]; decide +kernel

theorem pMax_V192 : suite_V192.SelSound (pMax consts_V192) :=
  selSound_pMax _ (by decide +kernel) (by decide +kernel) fun _ a b => (V192_fold a b).le

theorem table_V192T : Holds consts_V192T cl_V192T keyCfg_V192T cV192T inputs_V192T shown_V192T :=
  holds_of_checks (k := ⟨400759037 / 5000000, 59267573675515913, 1604019 / 1000000⟩)
    (by constructor <;> decide +kernel) ⟨fits_V192T, matches_V192T⟩
    ⟨sound_V192T_xi, sound_V192T_w, sound_V192T_guard⟩

theorem tableLean_V192T : (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ shown_V192T.leanAtt ∧
      suite_V192T.ViewHides (cl_V192T_ok.sim (H := consts_V192T.hashes)) cV192T.Good ε₁ ∧
      suite_V192T.ShortWhp ε₂) ∧
    Simulated suite_V192T (cl_V192T_ok.sim (H := consts_V192T.hashes)) cV192T.Good shown_V192T.leanSes :=
  ⟨privacy_V192T, SuiteId.V192T.simulated⟩

theorem repair_V192T : Repair (2 ^ cl_V192T.logN) cl_V192T.l (cl_V192T.k + cl_V192T.l) cl_V192T.g repairText.1 repairText.2 ∧
    Repair (2 ^ keyCfg_V192T.logD) keyCfg_V192T.l keyCfg_V192T.dq keyCfg_V192T.g repairText.1 repairText.2 := by
  rw [Repair, Repair, Nat.choose_eq_fast_choose]; decide +kernel

theorem pMax_V192T : suite_V192T.SelSound (pMax consts_V192T) :=
  selSound_pMax _ (by decide +kernel) (by decide +kernel) fun _ a b => (V192T_fold a b).le

theorem table_B192 : Holds consts_B192 cl_B192 keyCfg_B192 cB192 inputs_B192 shown_B192 :=
  holds_of_checks (k := ⟨10167339 / 125000, 60597217054205110, 55887 / 40000⟩)
    (by constructor <;> decide +kernel) ⟨fits_B192, matches_B192⟩
    ⟨sound_B192_xi, sound_B192_w, sound_B192_guard⟩

theorem tableLean_B192 : (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ shown_B192.leanAtt ∧
      suite_B192.ViewHides (cl_B192_ok.sim (H := consts_B192.hashes)) cB192.Good ε₁ ∧
      suite_B192.ShortWhp ε₂) ∧
    Simulated suite_B192 (cl_B192_ok.sim (H := consts_B192.hashes)) cB192.Good shown_B192.leanSes :=
  ⟨privacy_B192, SuiteId.B192.simulated⟩

theorem repair_B192 : Repair (2 ^ cl_B192.logN) cl_B192.l (cl_B192.k + cl_B192.l) cl_B192.g repairText.1 repairText.2 ∧
    Repair (2 ^ keyCfg_B192.logD) keyCfg_B192.l keyCfg_B192.dq keyCfg_B192.g repairText.1 repairText.2 := by
  rw [Repair, Repair, Nat.choose_eq_fast_choose]; decide +kernel

theorem pMax_B192 : suite_B192.SelSound (pMax consts_B192) :=
  selSound_pMax _ (by decide +kernel) (by decide +kernel) fun _ a b => (B192_fold a b).le

/-- The analysis thresholds. -/
def inputsText : List (String × List String) :=
  [("P192T", inputs_P192T.text), ("V192", inputs_V192.text), ("V192T", inputs_V192T.text), ("B192", inputs_B192.text)]

/-- Control: the check refuses an entry that is 0.2 bit too good. -/
example : le2 (d0N cP192T) (shown_P192T.d0 + 2) = false := by
  decide +kernel

/-- The table, row by row. -/
def tableText : List (String × List String) :=
  render [shown_P192T, shown_V192, shown_V192T, shown_B192]

end Sylvanite.Numbers

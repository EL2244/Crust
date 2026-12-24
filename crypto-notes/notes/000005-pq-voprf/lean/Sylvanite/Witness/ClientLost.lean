import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Witness.ClientNumbers
import Sylvanite.Witness.ClientPlainSuites
/-!
Lower bounds on the advantage against the clients of each suite. Weakened clients lose at the rates stated below; the
real clients meet `ShiftLost` at the inverse of `s.guesses`.
-/
open ENNReal
namespace Sylvanite.Suites
open Witness Consts Params Nizk Final
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.alive (s : SuiteId) : Alive s.seeded s.codec (8 * unit76) ((2 ^ 75 - 16 : ℕ) * unit76) ((2 ^ 65 + 16) * unit76) :=
  have e := one_sub_div (a := s.keyRate) (b := 1000 - s.keyRate) (by cases s <;> rfl)
  alive_of s.codec_inj s.faithful s.clOk.costs (KeyCfg.sys_costs s.keyOk _) s.keyRate_le s.blindRate_le s.tagFails
    (spreads_of s.privMatches s.bounded (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel))
    (by cases s <;> decide +kernel) (e ▸ pow_le_inv_two_pow (by cases s <;> decide +kernel))
    (pow_le_inv_two_pow (by cases s <;> decide +kernel))
    (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by cases s <;> decide)))
    (e.trans_le (by gcongr; cases s <;> decide))

/-- Clients that check no key proof, in verifiable suites. -/
protected theorem _root_.Sylvanite.SuiteId.uncheckedLost (s : SuiteId) (hv : s.verifiable) :
    PrivBroken (scheme s.codec (changed s.codec (checkNothing (S := s.suite)) s.suite.finalize id) s.priv.Good s.bridge)
      (1 - 1 / 2 ^ 70) :=
  unchecked_broken s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len (s.fixes hv) (byteIn_ne _)

/-- Clients whose `rnd` is any constant. -/
protected theorem _root_.Sylvanite.SuiteId.replayLost (s : SuiteId) (r) :
    PrivBroken (scheme s.codec (changed s.codec s.suite.checkKey s.suite.finalize fun _ => r) s.priv.Good s.bridge)
      (1 - 1 / 2 ^ 9) :=
  replay_broken s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len
    (fun e => byteIn_ne ⟨0, s.C.hmain⟩ (congrFun e _)) r

/-- Clients that hash a constant in place of the key id. -/
protected theorem _root_.Sylvanite.SuiteId.unboundLost (s : SuiteId) (κ) :
    PrivBroken (scheme s.codec (changed s.codec (checkUnbound (S := s.suite) κ) s.suite.finalize id) s.priv.Good s.bridge) (1 - 1 / 2 ^ 1) :=
  unbound_broken s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len (byteIn_ne ⟨0, s.C.hmain⟩) κ

/-- Clients that skip the test `y ^ l = 1`, in verifiable suites. -/
protected theorem _root_.Sylvanite.SuiteId.noRootLost (s : SuiteId) (hv : s.verifiable) :
    ShiftLost s.codec s.priv.Good s.bridge Suite.finalizeNoRoot (2 ^ s.P.nGrp)⁻¹ :=
  shiftLost s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len (s.noRoot hv)

/-- Clients that ignore the check hash. -/
protected theorem _root_.Sylvanite.SuiteId.noCheckLost (s : SuiteId) : ShiftLost s.codec s.priv.Good s.bridge finalizeNoCheck 1 :=
  shiftLost s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len s.noCheck

/-- Real clients. -/
protected theorem _root_.Sylvanite.SuiteId.shiftLost (s : SuiteId) : ShiftLost s.codec s.priv.Good s.bridge s.suite.finalize (s.guesses : ℝ≥0∞)⁻¹ :=
  shiftLost s.facts s.small_clientsuites s.alive (emptyTag _) byteIn_len s.shift

theorem small_unit : 8 * unit76 ≤ 1 / 100 :=
  (units_le (n := 8) (k := 7) (by norm_num)).trans (by gcongr; norm_num)

/-- Clients that check no key proof, in P192T. -/
theorem P192T_uncheckedLost :
    PrivBroken (scheme SuiteId.P192T.codec (changed SuiteId.P192T.codec (checkNothing (S := suite_P192T)) suite_P192T.finalize id)
      Privacy.cP192T.Good SuiteId.P192T.bridge) (7 / 10) :=
  P192T_plain_of SuiteId.P192T.alive small_unit (emptyTag _) byteIn_len fun e => byteIn_ne ⟨0, consts_P192T.hmain⟩ (congrFun e _)

end Sylvanite.Suites

import Sylvanite.Spec.Suite
import Sylvanite.Witness.MoreSimLive
import Sylvanite.Witness.ClientLost
/-!
Lower bounds on the advantage against simulation in each suite: for real clients against the exact form, which fails in
the plain suite, and for weakened clients.
-/
open ENNReal
namespace Sylvanite.Suites
open Witness Consts Params Nizk Final
set_option maxRecDepth 8000

theorem sim_n4 : (4 : ℕ) * (8 * unit76) ≤ 1 / 2 ^ 70 :=
  le_of_eq_of_le (by norm_num; ring) (units_le (n := 32) (k := 70) (by norm_num))
theorem sim_n3 : 8 * unit76 + 8 * unit76 + 8 * unit76 ≤ 1 / 2 ^ 70 :=
  le_of_eq_of_le (by norm_num; ring) (units_le (n := 24) (k := 70) (by norm_num))
theorem sim_nα : (2 ^ 75 - 16 : ℕ) * unit76 + 8 * unit76 + 8 * unit76 ≤ 1 / 2 ^ 1 :=
  le_of_eq_of_le (by norm_num; ring) (units_le (n := 2 ^ 75) (k := 1) (by norm_num))
theorem sim_nδ : 8 * unit76 + ((2 ^ 65 + 16) * unit76 + 8 * unit76) + ((2 ^ 65 + 16) * unit76 + 8 * unit76)
    ≤ 1 / 2 ^ 9 :=
  le_of_eq_of_le (by norm_num; ring) (units_le (n := 2 ^ 66 + 56) (k := 9) (by norm_num))

/-- Real clients: the server makes one of `s.guesses` guesses, and there is one in the plain suite. -/
protected theorem _root_.Sylvanite.SuiteId.exactBroken (s : SuiteId) :
    ExactBroken (scheme s.codec (attempts s.codec) s.priv.Good s.bridge) ((s.guesses : ℝ≥0∞)⁻¹ * (1 - 1 / 2 ^ 70)) :=
  have ⟨_, _, _, _, h, e⟩ := s.covers
  changed_id s.codec ▸ ExactLost.broken (T := s.setting) s.facts s.small_clientsuites s.alive
    (exactLost_root s.facts s.small_clientsuites _ s.l_gt_one h (by rw [e])) sim_n4

/-- Clients that ignore the check value. -/
protected theorem _root_.Sylvanite.SuiteId.exactNoCheck (s : SuiteId) :
    ExactBroken (scheme s.codec (changed s.codec s.suite.checkKey finalizeNoCheck id) s.priv.Good s.bridge) (1 * (1 - 1 / 2 ^ 70)) :=
  ExactLost.broken (T := s.setting) s.facts s.small_clientsuites s.alive (exactLost_noCheck s.facts s.small_clientsuites s.l_gt_one) sim_n4

/-- Clients that hash a constant in place of the key id. -/
protected theorem _root_.Sylvanite.SuiteId.simUnbound (s : SuiteId) (κ) :
    SimBroken (scheme s.codec (changed s.codec (checkUnbound (S := s.suite) κ) s.suite.finalize id) s.priv.Good s.bridge) ((1 - 1 / 2 ^ 1) / 2) :=
  simBroken_unbound (T := s.setting) s.facts s.small_clientsuites s.alive κ sim_nα

/-- Clients whose `rnd` is any constant. -/
protected theorem _root_.Sylvanite.SuiteId.simReplay (s : SuiteId) (r) :
    SimBroken (scheme s.codec (changed s.codec s.suite.checkKey s.suite.finalize fun _ => r) s.priv.Good s.bridge) ((1 - 1 / 2 ^ 9) / 2) :=
  simBroken_replay (T := s.setting) s.facts s.small_clientsuites s.alive r sim_nδ

/-- Clients that check no key proof, in verifiable suites. -/
protected theorem _root_.Sylvanite.SuiteId.simUnchecked (s : SuiteId) (hv : s.verifiable) :
    SimBroken (scheme s.codec (changed s.codec (checkNothing (S := s.suite)) s.suite.finalize id) s.priv.Good s.bridge) ((1 - 1 / 2 ^ 70) / 2) :=
  simBroken_unchecked (T := s.setting) s.facts s.small_clientsuites s.alive (s.fixes hv) sim_n3

end Sylvanite.Suites

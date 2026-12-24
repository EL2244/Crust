import Sylvanite.Proof.HeadlinePasswordsCode
import Sylvanite.Proof.Impl.Pw.PorterRules
import Sylvanite.Proof.Impl.Pw.YardQuota
import Sylvanite.Witness.PwRules
import Sylvanite.Witness.PwYardQuota
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Pw Impl Impl.Pw Quantum

/-- Where a check would be denied, a record whose key was off the web server's list at the start gives `Retired`. -/
theorem pw_porter_retired : type_of% @RulesPlay.test_retired ∧ type_of% @AccountPlay.resume_retired :=
  ⟨@RulesPlay.test_retired, @AccountPlay.resume_retired⟩

open Rules.Wit in
/-- Weaker machines lose. -/
theorem pw_porter_rules_witness : Loses unread ∧ Loses hasty ∧ Loses renamed ∧ Loses blunt ∧ Loses seizing ∧
    Loses trusting ∧
    type_of% Witness.PwYardQuota.moves_overdraw :=
  ⟨unread_loses, hasty_loses, renamed_loses, blunt_loses, seizing_loses, trusting_loses,
    Witness.PwYardQuota.moves_overdraw⟩

end Sylvanite.Headline

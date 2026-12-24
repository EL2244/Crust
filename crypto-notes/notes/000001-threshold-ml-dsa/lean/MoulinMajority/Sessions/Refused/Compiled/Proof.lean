import MoulinMajority.Sessions.Refused.Compiled.Statement
import MoulinMajority.Sessions.Refused.Proof
import MoulinMajority.Sessions.Proof.Claims
import Resets.Refused.Proof
/-! # The compilers on logs with voided commands, over the bound on the plain protocol -/
noncomputable section
namespace MoulinMajority.Sessions.Refused.Compiled.Proof
open Common Common.Threshold Resets Finset
theorem meets : Meets := fun G V Y D i s m n k x c => by
  rcases x with (_ | ⟨h, e, a⟩ | _ | _ | _) | _
  case inl.reshare =>
    have : ∀ k m, step D.level i s.1 c m k (.inl (.reshare ⟨h.key, 1, ∅, h.com.label⟩ e a)) =
        step D.level i s.1 c m k (.inl (.reshare h e a)) := by
      intro k m; unfold step; cases k <;> cases m.batch <;> rfl
    simp only [voided, this]
  all_goals rfl
theorem guarded : UnforgeableGuarded := fun G V Y D U n₀ M₀ S₀ n M level A fits c =>
  have g := Resets.guarded _ _ _ (sessions D) U faults _ G.corrupt (repeats_random (Oracle.law G))
  have r := Resets.Refused.Proof.guarded _ _ _ (sessions D) U faults _ G.corrupt (repeats_random (Oracle.law G))
  (r.1 A level).1.trans ((Refused.Proof.unforgeable G V Y D).2 n₀ M₀ S₀ n M level _ fits
    (fun x => Forms.law_calls ((g.2.2 _ A n).2 c.1 x)) fun x => Forms.sends ((g.2.2 _ A M).1 c.2 x) (Forms.unguard_static ..))
theorem sealed : UnforgeableSealed := fun G V Y D U lead n₀ M₀ S₀ n M level A fits c b =>
  have g := Resets.sealed _ _ _ (sessions D) U lead faults (Oracle.law G) G.corrupt
  have r := Resets.Refused.Proof.sealed _ _ _ (sessions D) U lead faults (Oracle.law G) G.corrupt
  le_trans (le_of_eq_of_le (by congr 2; funext x; cases x <;> rfl) (r.1 A level b).1)
    ((Refused.Proof.unforgeable G V Y D).2 n₀ M₀ S₀ n M level _ fits (fun x => Forms.law_calls (((g.2.2 _ A).1 n).2 c.1 x))
      fun x => Forms.sends (((g.2.2 _ A).1 M).1 c.2 x) (Forms.unwrap_static ..))
theorem padded : UnforgeablePadded := fun G V Y K T _ _ _ _ _ _ D U lead tell n₀ M₀ S₀ n M q q' level A fits quorum c b =>
  have t : Tells (P := sessions D) tell := fun _ _ _ _ _ _ _ => Forms.leaves_all (fun _ => ⟨fun _ => nofun, fun _ => nofun⟩) _
  have g := Resets.padded _ _ _ (sessions D) U K T lead tell faults (Oracle.law G) G.corrupt q q' quorum t
  have r := Resets.Refused.Proof.padded _ _ _ (sessions D) U K T lead tell faults (Oracle.law G) G.corrupt q q' quorum t
  (r.1 A level b).1.trans (add_le_add ((Refused.Proof.unforgeable G V Y D).2 n₀ M₀ S₀ n M level _ fits
    (fun x => Forms.law_calls ((g.2.2 _ A n).2 c.1 x)) fun x => Forms.sends ((g.2.2 _ A M).1 c.2 x) (Forms.unwrap_static ..)) le_rfl)
end MoulinMajority.Sessions.Refused.Compiled.Proof

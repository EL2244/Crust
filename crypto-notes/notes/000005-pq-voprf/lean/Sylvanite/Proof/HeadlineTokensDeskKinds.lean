import Sylvanite.Proof.Impl.Tokens.DeskKindsWit
import Sylvanite.Proof.Impl.Tokens.DeskReports
import Sylvanite.Proof.Impl.Tokens.DeskLead
/-!
The ideal token client (Spec/Tokens/Desk{Kinds,Lead}.lean), for every simulator and periods of a day or more. These are
facts on the ideal client; desk.rs has them within the bound of the observational claim, as far as steps and `look` show them.
The counts leave out open objects. They bound the number of classes, and the largest class; the issuer can make a class of one.
-/
namespace Sylvanite.Headline
open Final Tok Tok.Desk

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Λ : Keys.Lists} (F : Feed Λ) (l : Gate.Limits) (D P : ℕ) (k : Tok.Kind)

theorem tokens_desk_kinds {G RG} (Y : Simulation M G RG) (w o : ℕ) (h : 86400 ≤ P) :
    OneKey F l D P k Y w o ∧ Anonymous F l D P k Y ∧ Crowds F l D P k Y ∧ Counted F l D P k Y ∧ Lasts F l D P k Y ∧
      OneTry F l D P k Y ∧ Forgets F l D P k Y ∧ Expires F l D P k Y :=
  ⟨oneKey h, anonymous h, crowds h, kinds_counted h, lasts h, oneTry h, forgets h, expires⟩

theorem tokens_desk_reports {Leak Dev} (ok code) (one : Dev) (short) :
    Reports F l D P k (simulation l D P k ok code one short M Leak) ∧ Posts F l D P k (simulation l D P k ok code one short M Leak) :=
  ⟨reports, posts⟩

theorem tokens_desk_lead (h : 86400 ≤ P) : Finite Mem ∧ StartReads P ∧ StartBlind D P ∧ OpensBlind D P ∧ GoBlind F l D P k ∧ LeadShows P :=
  ⟨mem_finite, startReads, startBlind h, opensBlind h, goBlind, leadShows h⟩

/-- Two clients with settings that desk.rs accepts are served in a run, for the next period, with a toy list, any file and a toy simulator. -/
theorem tokens_desk_served : open KindsWit in ∃ s a a', Reached feed lim 0 86400 K (sim M) s ∧ s.1.clients 0 = some (C, a) ∧
    s.1.clients 1 = some (C, a') ∧ (∀ n ∈ [0, 1], Served feed lim 0 86400 K (sim M) n 0 (era 86400 s.1.now.1 + 1) s) ∧ C.cells.length = 1 ∧
    (s.1.issued 1).isSome ∧ sylvanite_tokens.desk.roomy C = .ok true ∧ sylvanite_tokens.accept.config_ok C = .ok true := KindsWit.served M

end Sylvanite.Headline

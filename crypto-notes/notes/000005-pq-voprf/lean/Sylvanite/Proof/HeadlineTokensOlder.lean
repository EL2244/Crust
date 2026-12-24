import Sylvanite.Witness.Tokens.Older
/-!
The keys under which clients show tokens (Proof/Defs/Tokens/Older.lean), without assumptions on the OPRF, and the schedule of
the client (Spec/Tokens/Client.lean). Consistency of the lists (`Keys.Common`) is a hypothesis.
-/
namespace Sylvanite.Headline
open Tok Impl.Tok

/-- Stored tokens name the key of their request, and are shown in the period after it only. -/
theorem tokens_shown_under : Runs.Carried ∧ Runs.ShownUnder ∧ Runs.Keeps := ⟨Cl.carried, Cl.shown_under, Cl.keeps⟩

/-- One key for all tokens of a type that are shown in a period. -/
theorem tokens_one_shown : Runs.OneShown := Cl.one_shown

/-- Challenges touch the wallet only, once for each object; a refill makes one try for each cell and period,
and leaves the wallet alone until it has posted. -/
theorem tokens_schedule : Runs.Silent ∧ Runs.OncePerVisit ∧ Runs.OncePerPeriod :=
  ⟨Cl.rust_silent, Cl.rust_oncePerVisit, Cl.rust_oncePerPeriod⟩

end Sylvanite.Headline

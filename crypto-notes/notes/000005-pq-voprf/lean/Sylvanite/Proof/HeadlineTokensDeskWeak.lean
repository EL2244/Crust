import Sylvanite.Witness.TokDesk.Wins
import Sylvanite.Witness.TokDesk.Tie
import Sylvanite.Witness.TokDesk.RunsE
import Sylvanite.Witness.TokDesk.Defaults
/-!
Witnesses for the games of Spec/Tokens/Desk*.lean. `game μ` (Witness/TokDesk/{Box,Play}.lean) is the face of Desk.lean for a
client `μ` of one family: the rules of desk.rs and the model of machine.rs with switches, records, tokens with nonces, and an
OPRF that blinds perfectly. The constants are the real ones: a day, a week's window, 300 and 3600 seconds, leads 0 and 600,
two cells, V192, a list with two keys. All runs start blank.

Limits. The weakened clients are variants of the Lean model, not translations of code.
No run here is on translated code or set against the bound, which is 0 for the toy OPRF. The list
never changes and keys are stored unsealed, so attacks through versions of lists, timing and untranslated code have no machine. An exchange is
granted by the state that `look` shows, which for `sticky` omits the lease. `fetching` shows one step; `unbarred` and `tardy` have
a run, and no statement on simulators. No client here wins `spread`. Simulators in `Unlike` have coins and no oracle.
-/
namespace Sylvanite.Headline
open Tok Tok.Desk Tok.Desk.Weak

/-- 23 weakened clients lose the exchange, one fetches at a challenge, and no simulator hides any of them; one shows a token
that was on its way when all was forgotten. -/
theorem tokens_desk_weak : (∀ μ ∈ [demanding, keyGated, countGated, tagged, repeating, oneShelf, keeping, hasty, locked, sticky, timeless,
      opening, thrifty, punctual, loyal, dateless, unleased, eager, clocked, cramped, telling, twice, bare'], Loses μ ∧ Unlike μ) ∧
    LosesOne telling ∧ Unlike fetching ∧ Sure unbarred (last (.header [])) (bare unbarredRun) :=
  ⟨fun μ h => ⟨weak_lose μ h, (weak_lose μ h).unlike⟩, loses_one telling_one, fetching_unlike, sure unbarred_run⟩

/-- The last step of each attack is a token, a request or a fetch in one world; the attack on `sticky` needs the flaw; without a
deadline a token is shown an hour late, where the client itself gives up. -/
theorem tokens_desk_seen : (∀ x ∈ attacks, (holds outward (swapped x.1 false x.2) || holds outward (swapped x.1 true x.2)) = true) ∧
    shapeCheck noLease stickyRun = false ∧
    Sure tardy (last (.header [])) (bare tardyRun) ∧ Sure plain (last (.fail .store)) (bare tardyRun).dropLast :=
  ⟨attacks_outward, sticky_control, sure tardy_run, sure tardy_plain⟩

/-- The game admits the default settings of each type, with or without a MAC key, and the translated `desk::open` accepts them. -/
theorem tokens_desk_defaults : type_of% @usual_fits ∧ type_of% @usual_admitted ∧ type_of% @usual_opened :=
  ⟨@usual_fits, @usual_admitted, @usual_opened⟩

/-- The client itself: clients with different pasts are exchanged in all three ways, and show and fetch tokens; each part of
`Mem` is needed in the tests; each bit of a race shows; nothing is stored after forgetting. -/
theorem tokens_desk_runs : Consistent feed 600 day K fine 604800 0 ∧ SureSwap plain granted after ∧ SureOne plain picked' alone ∧
    (∀ μ ∈ [noTried, noKept, noLease, noNext, noNow, noLead], Loses μ) ∧ LosesOne noTried ∧ LosesOne noKept ∧
    (∀ x ∈ overlaps, Sure plain (ends x.2.1) (bare (x.1 0)) ∧ Sure plain (ends x.2.2) (bare (x.1 1))) ∧
    Sure plain (ends (some (.fail .empty))) (bare (forgetRun 3).dropLast) :=
  ⟨consistent, sure_swap after_run, sure_one alone_run, masked_lose.1, loses_one tried_one, loses_one kept_one,
    fun x h => (overlap_run x h).imp sure sure, sure forget_run⟩

/-- The member without a flaw is `coarse` over the simulator of Proof/Defs/Tokens/IndGame.lean and the ideal client, and loses no game. -/
theorem tokens_desk_plain : type_of% @tie ∧ type_of% @plain_ideal ∧ type_of% @plain_swap ∧ type_of% @plain_single ∧ type_of% @plain_spread :=
  ⟨@tie, @plain_ideal, @plain_swap, @plain_single, @plain_spread⟩

/-- So it loses neither game. -/
theorem tokens_desk_keeps : ¬ Loses plain ∧ ¬ LosesOne plain :=
  ⟨fun ⟨A, c, h⟩ => by simp [plain_swap A c (by decide), Final.gap] at h, fun ⟨A, c, h⟩ => by simp [plain_single A c (by decide), Final.gap] at h⟩

end Sylvanite.Headline

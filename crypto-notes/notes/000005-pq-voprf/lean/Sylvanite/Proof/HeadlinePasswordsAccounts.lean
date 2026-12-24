import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.PasswordsAccounts
import Sylvanite.Proof.HeadlinePasswordsRogueQ
import Sylvanite.Proof.Math.Passwords.AccountVeiled
import Sylvanite.Proof.Math.Passwords.AccountMarks
import Sylvanite.Proof.Math.Passwords.AccountMoreInst
import Sylvanite.Proof.Math.Passwords.AccountMoreSlipInst
import Sylvanite.Proof.Impl.Pw.AccountJoined
import Sylvanite.Witness.PwAccountProbe
import Sylvanite.Witness.PwAccountLeak
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Harden Pw.Account Impl Impl.Pw Impl.Code ENNReal
set_option maxRecDepth 8000

section
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Pw.Shape)

theorem pw_accounts (s : SuiteId) (ht : s.tagged) :
    Veiled (s.D.played f hard) shape (freePlain s.plain 0) (rogueWork (2 ^ 31) (2 ^ 42)) (accountErr romErr) := by
  have z (n : Count) : n.told 0 = n := by simp [Count.told]
  simp only [freePlain, z]
  exact veiled_of .rom (crowded_rom f hard shape s ht) (slips_rom f hard shape s ht)

theorem pw_q_accounts (M : Quantum.Reg Final.Bytes) (s : SuiteId) (ht : s.tagged) :
    Veiled (s.D.played f hard) shape (qfreeOprf M s.plain false) (rogueWork 57 (2 ^ 47)) (accountErr qromErr) :=
  veiled_of (slicesQ M) (crowded_qrom f hard shape M s ht) (slips_qrom f hard shape M s)

/-- How many kinds of accounts a window tells apart, and what a new password adds. -/
theorem pw_accounts_kinds (M : Model Final.Bytes Pw.H) : (∀ r, Unsplit (M := M) (Leak := Leak) shape r) ∧
    Unmarked (M := M) (Leak := Leak) shape ∧ Told := ⟨unsplit shape, unmarked shape, told⟩

/-- The two games are those of Spec/Ind on the OPRF's clients. -/
theorem pw_accounts_games {M} (S : Scheme Final.Bytes Pw.H Leak) (A) :
    (clients shape).game.play S hard (reads A) = S.withClients ⊤ ((clients shape).play (onClients (M := M) hard) A) ∧
    (actor shape).game.play S hard (reads A) = S.withClients ⊤ (((actor shape).simulator (onClients hard)).play A) :=
  ⟨(clients shape).play_cli hard S (clients_linear shape) (clients_client shape) (clients_client_ask shape) A,
    (actor shape).play_cli hard S (actor_linear shape) (actor_client shape) (actor_ask_client shape) A⟩
end

/-- Weakened machines lose on a toy scheme, those without a lasting decoy in the game of WebProbe; accounts with other
histories are level; each item shows. -/
theorem pw_accounts_witness : type_of% @Wit.pw_account_wins ∧ type_of% @Wit.stepWith_same ∧ type_of% @Wit.level ∧
    type_of% @Wit.histories_level ∧ type_of% @Wit.items_show ∧ type_of% @Wit.try_shows ∧ type_of% @Wit.move_barred :=
  ⟨@Wit.pw_account_wins, @Wit.stepWith_same, @Wit.level, @Wit.histories_level, @Wit.items_show, @Wit.try_shows,
    @Wit.move_barred⟩

/-- The game on code/pw/src/porter.rs is the specification's, with oversized calls refused, and never crashes. Every
password and answer below `2 ^ 32` bytes and every 64-bit result of the ledger is an input of that game. -/
theorem pw_accounts_same : type_of% @AccountPlay.account_code ∧ type_of% @AccountPlay.inputs_onto :=
  ⟨@AccountPlay.account_code, @AccountPlay.inputs_onto⟩

variable (g : Given)

theorem pw_accounts_code (s : SuiteId) (ht : s.tagged) :
    AccountPlay.OnCode (g.on s) .rom (freePlain s.plain 0) (rogueWork (2 ^ 31) (2 ^ 42)) (accountErr romErr) :=
  AccountPlay.onCode (g.on s) _ (pw_accounts noAttempt g.hard _ s ht)

theorem pw_q_accounts_code (M : Quantum.Reg Final.Bytes) (s : SuiteId) (ht : s.tagged) :
    AccountPlay.OnCode (g.on s) (slicesQ M) (qfreeOprf M s.plain false) (rogueWork 57 (2 ^ 47)) (accountErr qromErr) :=
  AccountPlay.onCode (g.on s) _ (pw_q_accounts noAttempt g.hard _ M s ht)

end Sylvanite.Headline

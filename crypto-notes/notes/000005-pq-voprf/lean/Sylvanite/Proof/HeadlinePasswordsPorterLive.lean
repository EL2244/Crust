import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.Sure.YardSuites
import Sylvanite.Proof.Math.Passwords.Sure.YardUses
import Sylvanite.Proof.Impl.Pw.YardStorySuites
import Sylvanite.Proof.Impl.Pw.YardLive
import Sylvanite.Proof.HeadlinePasswordsPorterRaid
import Sylvanite.Witness.PwYardLive
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Yard Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable [Raid.Channel]

section
open YardPlay (SureOnCode sureOnCode)
variable (g : Given) (M : Reg Final.Bytes) {rate : sylvanite_pw.quota.Rate} (u : ℕ) {t₀ t₁ : ℕ}
  (W : Window (rateV rate, rateV rate) t₀ t₁)
include W

protected theorem _root_.Sylvanite.SuiteId.porter_sure_code (s : SuiteId) (ht : s.tagged) : let o := s.D.plainOprf Code.noAttempt g.hard s.plain
    SureOnCode (g.on s) .rom false rate u t₀ t₁ o (fun b => romErr b.calls (Raid.raidWork (2 ^ 31) (2 ^ 42) b)) o :=
  sureOnCode _ _ (fun _ _ => eye_fair _ _ _ _) (s.sure Code.noAttempt g.hard _ u W ht)

protected theorem _root_.Sylvanite.SuiteId.porter_open_sure_code (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let o := s.D.verOprf Code.noAttempt g.hard s.plain
    SureOnCode (g.on s) .rom true rate u t₀ t₁ o (fun b => romErr b.calls (Raid.raidWork (2 ^ 31) (2 ^ 42) b))
      (o.cap (units 1 (rateV rate) u t₀ t₁)) :=
  sureOnCode _ _ (fun _ _ => eye_fair _ _ _ _) (s.sureV Code.noAttempt g.hard _ u W ht hv)

end

/-- Keeping the ledgers for an adversary within a budget stays within that budget. -/
theorem pw_porter_covers {Leak α} {M : Model Final.Bytes H} (o : Oprf M Leak) (r u t₀ t₁ b T)
    (A : Adv M Leak (Timed Yard.Op u t₀ t₁) (·.1.Ans) α) (h : o.Covers (Yard.Op.weights.timed u t₀ t₁) b T A) :
    o.Covers Yard.Op.weights b T ((keeper r u t₀ t₁).adv A) :=
  (Oprf.Caps.refl (fun _ _ _ => []) o 0).covers keeper_light h

omit [Raid.Channel] in
/-- Without faults of the host, the desk of `keeper` is the ledger of Spec/Passwords/Limit. -/
theorem pw_porter_ledger : type_of% @ledger_cell := @ledger_cell

omit [Raid.Channel] in
open Witness.PwYardLive in
/-- Runs on toy hosts: a story meets every step that is due, and the clauses fire. -/
theorem pw_porter_sure_witness : type_of% @story_due ∧ type_of% @drift_fails ∧ type_of% @given_firm ∧ type_of% @snubbed ∧
    type_of% @live_runs ∧ type_of% @machine_clauses :=
  ⟨@story_due, @drift_fails, @given_firm, @snubbed, @live_runs, @machine_clauses⟩

end Sylvanite.Headline

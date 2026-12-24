import Refine.RimeEarned.Statement.GroupsRun
import Refine.RimeEarned.Statement.Signer
import Rust.RimeEarnedGroups.Funs
/-! # The claims on the five rounds and their coordinator

Each claim says that the call returns on all incoming bytes, and it fixes the whole result. One case has a premise: a reply
that passes the tests of round 3 must fix streams that hold enough values in range. Runs have private fields, so the claims say
that relations exist which the first calls set up and each step keeps. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.groups
open Fips204 (Bytes)
namespace Refine.RimeEarned.Groups
section
variable [rime_earned.Ext] (φ : Fns)
/-- The end of a run shows its name and party, the string under the keyed tag, and the signature. -/
def Shows (x : run.Certified) (c : Certified) : Prop := run.Certified.impl.kid x ⦃ (bytes ·.val = c.kid) ⦄ ∧
  run.Certified.party x ⦃ (·.val = c.i) ⦄ ∧ run.Certified.release x ⦃ (Same · c.signature) ⦄ ∧ ∀ host, run.Certified.impl.string x host
    ⦃ (Gives (fun y b => run.Kept.bytes y ⦃ (bytes ·.val = b) ⦄) · (c.filed φ (bytes host.val))) ⦄
def Follows (R : run.KeyGen → Run → Prop) : run.Next → Run × Bytes ⊕ Certified → Prop
  | .Round x v, .inl y => R x y.1 ∧ Same v y.2
  | .Certified x, .inr c => Shows φ x c
  | _, _ => False
/-- A party. Draws by rejection have no bound on their tries, so round 3 has this premise. -/
structure RunClaims (R : run.KeyGen → Run → Prop) : Prop where
  start : ∀ s (d : Slice U8) (count : U32) fresh, run.KeyGen.start s d count fresh
    ⦃ (Gives (Sends R) · (Run.start φ (bytes s.val) (bytes d.val) count.val (bytes fresh.val))) ⦄
  reply : ∀ x u (b : Slice U8), R x u → (u.round = 2 → u.tests (bytes b.val) = .ok () → (u.tossed (bytes b.val)).Ends) →
    run.KeyGen.reply x b ⦃ (Gives (Follows φ R) · (u.reply φ (bytes b.val))) ⦄
/-- The coordinator. A refusal leaves it as it was. -/
structure RelayClaims (R : public.Relay → Description → List Bytes → Prop) : Prop where
  new : ∀ d : Slice U8, public.Relay.new d ⦃ (Gives (R · · []) · (forRuns φ (bytes d.val))) ⦄
  round : ∀ x d seen (v : Slice (alloc.vec.Vec U8)), R x d seen → public.Relay.round x v ⦃ r x' =>
    Gives (fun out y => owned out.val = y.2 ∧ R x' d (seen ++ [y.1])) r (d.relay seen (owned v.val)) ∧ ∀ e, r = .Err e → x' = x ⦄
  record : ∀ x d seen, R x d seen → public.Relay.record x ⦃ (Gives (fun r y => Same r.1 y.1 ∧ bytes r.2.val = y.2) · (d.relayed seen)) ⦄
end
/-- The five rounds at a party. -/
def Runs : Prop := ∀ [rime_earned.Ext] φ, Computes φ → ∃ R, RunClaims φ R
/-- The coordinator of the five rounds. -/
def Relays : Prop := ∀ [rime_earned.Ext] φ, Computes φ → ∃ R, RelayClaims φ R
end Refine.RimeEarned.Groups

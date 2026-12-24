import Refine.RimeEarned.Statement.Groups
import Refine.RimeEarned.Statement.Signer
import Rust.RimeEarnedGroups.Funs
/-! # The claims on the keys on small groups

Each claim says that the call returns on all incoming bytes, and it fixes the whole result, where a signer is read by IsSigner. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.groups
open Fips204 (Bytes)
namespace Refine.RimeEarned.Groups
/-- The key of the dealer that a use names. -/
def dealerOf : describe.Use → Option Bytes | .Runs => none | .Deal vk => some (bytes vk.val)
section
variable [rime_earned.Ext] (φ : Fns)
/-- Descriptions, the loads and the groups of both uses. A caller describes fewer than 2^16 parties. -/
structure LoadClaims : Prop where
  dealer : ∀ s, describe.dealer_key s ⦃ (Gives Same · (dealerKey φ (bytes s.val))) ⦄
  enrol : ∀ s, describe.enrol s ⦃ (Gives Same · (enrol φ (bytes s.val))) ⦄
  written : ∀ x ρ use (serial : U64) (keys : Slice (alloc.vec.Vec U8)), IsRow x ρ → keys.length < 2 ^ 16 →
    describe.describe x use serial keys ⦃ (Same · (written ρ (dealerOf use) serial.val (owned keys.val))) ⦄
  named : ∀ d : Slice U8, describe.description_id d ⦃ (bytes ·.val = didOf (bytes d.val)) ⦄
  dealtLoad : ∀ (d b : Slice U8) kid (i : U16) host, deal.load d kid i b host
    ⦃ (Gives IsSigner · (dealtLoad φ (bytes d.val) (bytes kid.val) i.val (bytes b.val) (bytes host.val))) ⦄
  dealtGroup : ∀ (d b : Slice U8) kid,
    deal.group d kid b ⦃ (Gives IsGroup · (dealtGroup φ (bytes d.val) (bytes kid.val) (bytes b.val))) ⦄
  runLoad : ∀ (d b cert : Slice U8) kid (i : U16) host, public.load d kid i b host cert
    ⦃ (Gives IsSigner · (runLoad φ (bytes d.val) (bytes kid.val) i.val (bytes b.val) (bytes host.val) (bytes cert.val))) ⦄
  runGroup : ∀ (d b cert : Slice U8) kid,
    public.group d kid b cert ⦃ (Gives IsGroup · (runGroup φ (bytes d.val) (bytes kid.val) (bytes b.val) (bytes cert.val))) ⦄
end
/-- Descriptions, records and the loads, whose signers a session can read. -/
def Loads : Prop := ∀ [rime_earned.Ext] φ, Computes φ → LoadClaims φ
end Refine.RimeEarned.Groups

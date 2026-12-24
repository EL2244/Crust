import Refine.RimeEarned.Statement.Calls
import Refine.RimeEarned.Statement.Host
import Rust.RimeEarnedHost.Funs
/-! # The claims on the calls of the sample host

Each claim says that the call returns on all incoming bytes, under 2^31 of them in a request, and it fixes the whole result: the reply or the kind of refusal, and
the host after the call. A host has private fields, so the claims say that a relation exists which the first call sets up and each
further call keeps. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped
open Fips204 (Bytes)
namespace Refine.RimeEarned
variable [rime_earned.Ext] (φ : Fns)

/-- The call gives the result and the host that the specification gives. -/
def Leaves {α β : Type} (H : host.Host → Host → Prop) (P : α → β → Prop) (r : Res α) (y : host.Host) (s : Except Why β × Host) : Prop :=
  Gives P r s.1 ∧ H y s.2
/-- The calls on a host y that stands for h. A list has fewer than 2^30 items before a call adds one, also where
the limits of the host bound it, and bytes that are hashed have a length below 2^31. -/
structure HostClaims (M : process.Process → Process → Prop) (H : host.Host → Host → Prop) (y : host.Host) (h : Host) : Prop where
  shows : host.Host.impl.process y ⦃ (M · h.proc) ⦄ ∧ host.Host.impl.ended y ⦃ (· = h.ended) ⦄ ∧
    ∀ account, y.sessions account ⦃ (·.val = h.sessions (bytes account.val)) ⦄
  takeUp : ∀ x a (date : U64), IsSigner x a → h.proc.keys.length < 2 ^ 30 →
    y.take_up x date ⦃ b y' => b = (h.takeUp a date.val).1 ∧ H y' (h.takeUp a date.val).2 ⦄
  «admit» : ∀ account, h.proc.accounts.length < 2 ^ 30 →
    y.admit account ⦃ r y' => Leaves H (· = ·) r y' (h.admit (bytes account.val)) ⦄
  grant : ∀ account gid (n : U64), h.proc.keys.length < 2 ^ 30 →
    y.grant account gid n ⦃ r y' => Leaves H (· = ·) r y' (h.grant (bytes account.val) (bytes gid.val) n.val) ⦄
  install : ∀ account gid (b : Slice U8), y.install account gid b
    ⦃ r y' => Leaves H (bytes ·.val = ·) r y' (h.install φ (bytes account.val) (bytes gid.val) (bytes b.val)) ⦄
  approveMessage : ∀ gid (ctx msg : Slice U8), h.messages.length < 2 ^ 30 →
    y.approve_message gid ctx msg ⦃ (H · (h.approveMessage (bytes gid.val) (bytes ctx.val) (bytes msg.val))) ⦄
  withdrawMessage : ∀ gid (ctx msg : Slice U8), ctx.length + msg.length < 2 ^ 31 →
    y.withdraw_message gid ctx msg ⦃ (H · (h.withdrawMessage φ (bytes gid.val) (bytes ctx.val) (bytes msg.val))) ⦄
  approveSet : ∀ gid (set : U64), h.sets.length < 2 ^ 30 → y.approve_set gid set ⦃ (H · (h.approveSet (bytes gid.val) set.val)) ⦄
  withdrawSet : ∀ gid (set : U64), y.withdraw_set gid set ⦃ (H · (h.withdrawSet (bytes gid.val) set.val)) ⦄
  expire : ∀ account cm, y.expire account cm ⦃ (H · (h.expire (bytes account.val) (bytes cm.val))) ⦄
  sweep : ∀ before : U64, y.sweep before ⦃ (H · (h.sweep before.val)) ⦄
  request : ∀ account fresh (now : U64) (b : Slice U8), h.slots.length < 2 ^ 30 → b.length < 2 ^ 31 → y.request account fresh now b
    ⦃ r y' => Leaves H Same r y' (h.request φ (bytes account.val) (bytes fresh.val) now.val (bytes b.val)) ⦄
end Refine.RimeEarned

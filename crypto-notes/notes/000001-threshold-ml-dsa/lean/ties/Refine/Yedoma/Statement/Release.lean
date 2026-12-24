import Refine.Yedoma.Statement.Party
import Rust.YedomaRelease.Funs
/-! # The call that tells a release

A holder's word on a release in section 8 of specs/yedoma.md reads the commitment hash under which it has sent Release. sign_and_tell
signs as sign does, and gives this hash beside the answer. No claim says that such a hash begins a signature, or what the caller does with it. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Common (Bytes)
variable [X : Engine]

/-- The run on which Holder.sign reaches its step send for the message m: after Start, after the sum of the MACs of approval, or after the reply to a round. -/
inductive Holder.Sends (h : Holder) (m : Slice U8) : Flight → Prop
  | start {r places locks f} : kindOf (bytes m.val) = .ok 0 →
    readStart h.p h.me h.close.pool h.approved (bytes m.val) = .ok (r, places, locks) → h.close.open r places = some (.ok f) → ¬ f.asks → Sends h m f
  | summed {f} : kindOf (bytes m.val) = .ok 1 → h.flight = some f → f.asks → Sends h m { f with asks := false }
  | reply {f g} : kindOf (bytes m.val) = .ok 1 → h.flight = some f → ¬ f.asks → h.advance f (slice m.val.tail) = some (.ok g) → Sends h m g
/-- The message that the holder forms is Release, on an attempt with the commitment hash ct. -/
def Holder.Releases (h : Holder) (m : Slice U8) (ct : Bytes) : Prop :=
  ∃ f, h.Sends m f ∧ f.script.stage = .release ∧ ∃ t ∈ f.script.tries[f.script.current]?, ct = t.cTilde.take 48

namespace Release
/-- The answer without what is told. -/
def answer {α β : Type} : Outcome (α × β) → Outcome α
  | .Ok x => .Ok x.1
  | .Err e => .Err e
/-- **On each state and all bytes on which sign returns, sign_and_tell gives the same answer or refusal and the same state.** Where the step of
the specification answers, it tells a hash exactly if this answer is Release and the run holds its present attempt, and then the hash kept for this attempt. A refusal tells nothing. -/
def Claim : Prop := Words64 → ∀ [Engine] (c : party.Party) (a : Option party.Approval) (m : Slice U8),
  (∀ r c', party.Party.sign c a m = .ok (r, c') → party.release.Party.sign_and_tell c a m ⦃ r' c'' => answer r' = r ∧ c'' = c' ⦄) ∧
  ∀ h, IsHolder c h → h.Fixed → ∀ out h', h.sign (a.map .of) m = some (.ok out, h') → party.release.Party.sign_and_tell c a m ⦃ r _ =>
    ∃ v told, r = .Ok (v, told) ∧ ∀ ct, told.map (bytes ·.val) = some ct ↔ h.Releases m ct ⦄
end Release

end Refine.Yedoma

import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Proof.Channel.Base
import Refine.MoulinHelped.Proof.Coordinator.Reads
import Refine.MoulinHelped.Proof.Coordinator.Unfolds
import Refine.MoulinHelped.Proof.Prepare.Program
import Refine.MoulinHelped.Statement.Coordinator
open Common MoulinHelped MoulinHelped.ByteBlame
/-! # What the coordinator keeps of the rounds before the commit point -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinHelped.Task G) (i : Party G) (parts : List Bytes)

/-- The rounds h have passed, each with its reply, and the steps of party i go on as k on the link l after the reply r. -/
inductive Chain : ByteBlame.RoundLog G → EarlyRest G → Link G → Broadcast G → Prop
  | start : Chain [] (fun _ _ => afterFirst t i) (Here.begin i t parts).l {}
  | next {h k l r m v l' h' r' a s k'} : Chain h k l r → (∀ j ∈ t.partyList, Parted l j (m j)) →
      earlyRound X key l h r (z l.n) m = .reply v l' h' r' a → (l.n = 2 → Served a t.audits t.candidates 0) → k r' r'.list = .send s k' → Chain h' k' l' r'
/-- One more round has come in, and its reply has not left. l is the link before that reply or after it. -/
def Failed (l : Link G) (h : ByteBlame.RoundLog G) : Prop := ∃ h₀ k l₀ r m, Chain X key z t i parts h₀ k l₀ r ∧ (∀ j ∈ t.partyList, Parted l₀ j (m j)) ∧
  2 ≤ l₀.n ∧ l₀.n < (if t.slots = 0 then 16 else 17) ∧ let v := viewOn l₀ h₀ m (wordAt X key l₀ h₀ r (z l₀.n) m)
  h = h₀ ++ [(l₀, m, v, (tookAt X l₀ v).2.1)] ∧ (l = l₀ ∨ l = (tookAt X l₀ v).1)
/-- The entries in field n of round e, by place. -/
def column (h : ByteBlame.RoundLog G) (e : ℕ) (n : Link G → ℕ) : List Bytes := h[e]?.elim [] fun y => t.partyList.map fun j => entryOf (y.2.1 j) (n y.1)
/-- The coordinator holds the task, the key and what it keeps of the messages of the rounds h. -/
structure Logged (s : coordinator.Preparing prepare.Either) (h : ByteBlame.RoundLog G) : Prop where
  task : BatchTaskIs s.task t parts
  onKey : Moulin.PublicKeyIs s.on.key key.rho (X.ora (.a key.rho)) key.t
  strings : ∀ n, z n = (s.strings.val[n - 1]?.map (bytes ·.val)).getD []
  nonces : owned s.nonces.val = column t h 0 fun _ => 0
  seeds : owned s.seeds.val = column t h 0 fun _ => 1
  commitments : owned s.commitments.val = column t h 1 fun l => l.fields.length - 2
  digests : s.digests.val.map (·.val.map (bytes ·.val)) = h.map fun y => t.partyList.map fun j => List.ofFn (digestOf X (untagged (y.2.1 j)))
def Replied (s : coordinator.Preparing prepare.Either) (h : ByteBlame.RoundLog G) : Prop :=
  List.Forall₂ (fun out (y : Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G) => ReplyIs t out y.2.2.1) s.replies.val h
/-- The state in which the coordinator identifies. Its follower's channel still names the session. -/
structure Discloses (s : coordinator.Preparing prepare.Either) (l : Link G) (h : ByteBlame.RoundLog G) : Prop extends Logged X key z t parts s h where
  failed : Failed X key z t i parts l h
  replied : Replied t s h.dropLast
  session : bytes s.follower.early.ch.session.val = l.sid
end Refine.Helped.Coordinator

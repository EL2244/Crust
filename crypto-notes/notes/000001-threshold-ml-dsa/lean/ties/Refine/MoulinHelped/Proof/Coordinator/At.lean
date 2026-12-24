import Refine.MoulinHelped.Proof.Coordinator.Log
import Refine.MoulinHelped.Proof.Coordinator.Online
import Refine.MoulinHelped.Proof.Packed.Coordinator
import Refine.MoulinHelped.Proof.Prepare.Follows
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The coordinator's state in a batch -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinHelped.Task G) (i : Party G) (parts : List Bytes)
  (AtF : Batcher → Here G → Course G → Prop)

abbrev Preparer := coordinator.Preparing prepare.Either
/-- What the coordinator has computed from the rounds h: the sum of the rounded masks, and its part of a packed batch. -/
structure Keeps (s : Preparer) (h : ByteBlame.RoundLog G) : Prop where
  rounded : 3 ≤ h.length → HoldsQ s.rounded.val (2816 * t.candidates) (ofQ ((typed t h).roundingSum t))
  coordinator : if t.slots = 0 then s.desk.layout = none ∧ s.desk.nonces.val = [] else Packed.CoordinatorIs s.desk t (typed t h)
/-- The follower H has taken the replies of the rounds h, and stands on the link l. -/
structure Beside (H : Here G) (l : Link G) (h : ByteBlame.RoundLog G) : Prop where (link : Alike l H.l) (past : H.past = (h.map (·.2.2.2)).reverse)
/-- What holds from the commit point on, where h lists the rounds up to it. -/
structure Past17 (s : Preparer) (h : ByteBlame.RoundLog G) : Prop extends Keeps t s h where
  task : BatchTaskIs s.task t parts
  onKey : Moulin.PublicKeyIs s.on.key key.rho (X.ora (.a key.rho)) key.t
  replies : s.replies.val = []
  digests : 16 ≤ s.digests.val.length
  rounds : 16 ≤ h.length
  audit : AuditIs s.follower.early.audit t (h[2]?.elim {} (·.2.2.2))
def wordOf (h : ByteBlame.RoundLog G) : Vals := h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)
/-- A packed batch tells no part of a nonce. -/
def Untold (κ : PrepResult G) : Prop := t.slots ≠ 0 → ∀ τ x, κ.revealed τ = some x → x = 0
def CoordinatorAt (s : Preparer) : Stand G → Prop
  | .early k l h r => s.ended = false ∧ s.due.val = [] ∧ Chain X key z t i parts h k l r ∧ ∃ H, Beside H l h ∧
      (AtF s.follower H (.early k) ∧ Logged X key z t parts s h ∧ Keeps t s h ∧ Replied t s h ∨
        ∃ κ, (∀ c x, k c x = .done κ) ∧ AtF s.follower H (.locked κ) ∧ Past17 X key t parts s h)
  | .late m k l due pub => s.ended = false ∧ ∃ H κ h, Past17 X key t parts s h ∧ (pub = known t h κ ∧ Untold t κ) ∧ Alike l H.l ∧ l.party = i ∧ (l.live = 0 ∧ l.fast = false) ∧
      (if t.slots = 0 then 4 else 7) ≤ H.past.length ∧
      (H.reply (if t.slots = 0 then 4 else 7)).word = wordOf t h ∧
      (AtF s.follower H (.spread κ) ∧ due = none ∧ s.due.val = [] ∧ .send m k = openMaskedKey t.afterCommit i key (wordOf t h) κ.revealed ∨
        AtF s.follower H (.listed κ) ∧ DueIs t.afterCommit [(false, t.groups 2816)] (bytes s.due.val) due ∧ m.lists ∧ ¬ m.spread ∧ m.echo ≠ ∅ ∧
          ∀ l c x a, fit G.point t.afterCommit.parties t.f x = some a → (settled X l (k c x) {}).1 = .done (poolOf X t key (wordOf t h) κ a))
  | .discloses l h => s.ended = true ∧ Discloses X key z t i parts s l h ∧ ∀ y ∈ h[3]?, h.length = 4 → falseSeeds X y.1 (h.take 3) y.2.1 = []
  | .ended => s.ended = true ∧ ((∃ l h, Discloses X key z t i parts s l h) ∨
      BatchTaskIs s.task t parts ∧ s.digests.val.length ≠ s.replies.val.length + 1 ∧ s.replies.val.length < 64)
/-- The state after a turn, once round has noted whether the batch goes on. -/
def noted {τ : Type} (r : Turned Preparer τ) : Turned Preparer τ := (r.1, { r.2 with ended := !(r.1 matches .Ok (.Reply _)) })
/-- What each lemma on a turn takes: the batch, its least party, and the follower. -/
structure Setting (at' : ℕ → Party G) : Prop where
  (batch : ∃ K, t = .batch t.parties key K) (sound : Sound t) (least : (t.holders.sort (· ≤ ·)).head? = some i) (follows : Follows X .follower key t parts AtF)
  (committee : Plan.Committee G key.committee #(G.members key.committee) (G.minBatch key.committee) at') (strings : ∀ n, n = 1 ∨ n = 2 → (z n).length = 64)
theorem Setting.holds {X key z t i parts AtF at'} (S : Setting (G := G) X key z t i parts AtF at') : i ∈ t.holders :=
  (mem_sort _).1 (List.mem_of_head? S.least)
/-- The coordinator's batch after the last reply, on the link of the deposit. -/
abbrev ReadyAt (b : sign.Batch) (l : Link G) (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) : Prop :=
  CoordinatorReady X t.partyList b l p pub ∧ l.task.committee = key.committee ∧ l.n = 19 ∧ l.attempts = 0 ∧ l.fast = false ∧
    l.task.partyList ⊆ t.partyList ∧ l.task.signers = t.signers
end Refine.Helped.Coordinator

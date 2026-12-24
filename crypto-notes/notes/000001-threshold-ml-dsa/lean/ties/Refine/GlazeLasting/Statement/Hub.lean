import Refine.GlazeLasting.Statement.Desk
import Refine.GlazeLasting.Statement.Request
import Refine.GlazeLasting.Statement.Check
/-! # The calls of the coordinator compute the text

No call panics, on any messages and replies. The replies to a block have under 2^32 bytes each. -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (F Words64 Holds Vec cshake ip text)
open Fips204 (expandA pkDecode real)
open Mldsa (used)
open GlazeJoined (Desk Setting Replies PicksOk deskOf head pickOf setting steer zeros)
open MoulinUnaided.Wire (GatherIs calls encode)
open Pool (Ask RequestIs)

def course (a : Ask) : Course := ⟨a.fields, a.rounds, a.plan.handOut a.set.length⟩
section
variable [Ext]
/-- The coordinator p of the pool a holds h. An open round has the fields of its number. -/
structure HubIs (p : coordinator.Pool) (a : Ask) (h : Hub) : Prop where
  request : RequestIs p.request a
  channel : ChanIs p.channel h.ch ∧ h.ch.parties = ⟨false, a.indices, 0⟩ ∧ ¬ h.ch.party
  gather : Option.Rel GatherIs p.gather h.gather ∧ ∀ g ∈ h.gather, g.fields = a.fields h.round ∧ g.parties = h.ch.parties ∧ h.round < a.rounds ∧ h.last = []
  round : p.round.val = h.round
  last : Holds p.last.val h.last
/-- **The coordinator of a pool.** -/
class Pools : Prop where
  new : ∀ {q a}, RequestIs q a → coordinator.Pool.new q ⦃ p y =>
    HubIs p a (.start (course a) (a.channel cshake 0 (fun _ => []) false)) ∧ text y = encode (a.task cshake) ⦄
  take : ∀ {p a h} (j : Usize) (y : Slice U8), HubIs p a h → p.take j y ⦃ r p' =>
    outcome id r = (h.take j.val (bytes y.val)).1 ∧ HubIs p' a (h.take j.val (bytes y.val)).2 ⦄
  close : ∀ {p a h}, HubIs p a h → p.close ⦃ r p' => outcome (owned ·.val) r = (h.close calls (course a)).1 ∧ HubIs p' a (h.close calls (course a)).2 ⦄
  reads : ∀ {p a h}, HubIs p a h → p.ready ⦃ b => b = h.gather.isNone ⦄ ∧
    p.public ⦃ r => (bytes r.sid.val, bytes r.last.val, nats r.set.val, r.blocks.val) = (h.ch.sid, zeros 64, a.set, a.L.blocks) ⦄

def blockOf (b : coordinator.Block) : Block := ⟨deskOf b.inner, owned b.proofs.val⟩
def Short (x : Replies) : Prop := ∀ y ∈ x.val, y.length < 2 ^ 32
/-- The states of a block on the group g. -/
inductive Kept (g : glaze_joined.keys.Group) (Γ : Setting) : coordinator.Block → Prop
  | new {p n x b} : coordinator.Block.new g p n x = .ok (some b) → Kept g Γ b
  | seeds {b M x r} : Kept g Γ b → M.length < 2 ^ 32 → x.length < 2 ^ 32 → b.take_seeds M x = .ok r → Kept g Γ r.2
  | picks {b x r} : Kept g Γ b → PicksOk Γ x → b.score_request x = .ok r → Kept g Γ r.2
  | scores {b x r} : Kept g Γ b → Short x → b.take_scores x = .ok r → Kept g Γ r.2
  | weighed {b p a h x r} : Kept g Γ b → HubIs p a h → Short x → b.weigh_request p x = .ok r → Kept g Γ r.2
/-- **The coordinator of a block**, on a built group and beside the coordinator of any pool. A block whose number is not below the pool's count of blocks reads no last opening. No call compares the sid, the set or the attempts of this pool with those of the block. -/
def Blocks : Prop := ∀ g A Φ, Built g A Φ → let Γ := setting g A Φ
  (∀ p n, coordinator.commit_request p n ⦃ r => text r = head (bytes p.sid.val) n.val ⦄) ∧
  (∀ p n x, coordinator.Block.new g p n x ⦃ r => r.map blockOf =
    if p.set.length = Γ.signers then (Desk.start cshake Γ (bytes p.sid.val) (nats p.set.val) n.val (owned x.val)).map (⟨·, []⟩) else none ⦄) ∧
  ∀ b, Kept g Γ b → let B := blockOf b
    b.reveal_request ⦃ r => text r = B.d.revealRequest cshake ⦄ ∧
    (∀ (M : Slice U8) (x : Replies), M.length < 2 ^ 32 → x.length < 2 ^ 32 → let y := B.d.takeSeeds cshake Γ (bytes M.val) (owned x.val)
      b.take_seeds M x ⦃ r b' => r = y.1 ∧ blockOf b' = { B with d := y.2 } ⦄) ∧
    (∀ k, b.steer k ⦃ r => r.map pickOf = B.d.pick cshake Γ k.val ⦄) ∧
    (∀ x, PicksOk Γ x → let y := B.d.scoreRequest Γ (x.val.map (·.map pickOf))
      b.score_request x ⦃ r b' => text r = y.1 ∧ blockOf b' = { B with d := y.2 } ⦄) ∧
    (∀ k n, b.prove_request k n ⦃ r => text r = B.proveRequest k.val n.val ⦄) ∧
    (∀ x, b.open_request x ⦃ r => r.map text = B.openRequest (owned x.val) ⦄) ∧
    (∀ p a h, HubIs p a h → let read := if B.d.block < a.L.blocks then h.last else []
      b.passing p ⦃ r => nats r.val = B.passing Γ read ⦄ ∧ b.call p ⦃ r => r.map (·.val) = B.call Γ read ⦄) ∧
    ∀ x, Short x → let y := B.d.takeScores Γ (owned x.val)
      b.take_scores x ⦃ r b' => r = y.1 ∧ blockOf b' = { B with d := y.2 } ⦄ ∧
      (∀ k, b.combine k x ⦃ r => r.map text = B.d.combine Γ A (text g.public.pk) (g.centre.map (·.val.map ip)) k.val (owned x.val) ⦄) ∧
      ∀ p a h, HubIs p a h → let w := B.weighRequest (5 * a.L.squares) a.tossed (owned x.val)
        b.weigh_request p x ⦃ r b' => r.map text = w.map (·.1) ∧ blockOf b' = { B with proofs := w.elim B.proofs (·.2) } ⦄ ∧
        b.answer_requests p x ⦃ r => r.map (owned ·.val) = B.answerRequests Γ (Check.size a.plan.lanes) a.tossed (owned x.val) ⦄
/-- **FIPS 204 rejects no signature that combine gives** on a pick of steer for the message M, whatever the parties sent, if A is the matrix
of the public key. Verify has no value if a sampler passes its bound. -/
def Accepted : Prop := ∀ g A Φ, Built g A Φ → let Γ := setting g A Φ; let pk := text g.public.pk
  A ∈ expandA Γ.S.P real used (pkDecode Γ.S.P pk).1 → ∀ b, Kept g Γ b → ∀ (k : Usize) x σ M cells,
    (blockOf b).d.picks[k.val]?.join = steer Γ.S Φ (Γ.mu M) cells Γ.signers → Short x → b.combine k x = .ok (some σ) →
    ∀ v ∈ Fips204.verify Γ.S.P real used pk M (text σ) [], v = some true

end
def PoolClaim : Prop := ∀ [Ext] [Pool.Requests] [Session.Base], Words64 → Pools
def BlockClaim : Prop := ∀ [Ext] [Check.Sized], Words64 → Blocks ∧ Accepted

end Refine.GlazeLasting.Desk

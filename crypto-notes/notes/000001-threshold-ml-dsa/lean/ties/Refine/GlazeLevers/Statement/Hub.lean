import Refine.GlazeLevers.Statement.Desk
import Refine.GlazeLasting.Statement.Hub
import Refine.GlazeLevers.Statement.Pool
import Refine.GlazeLevers.Statement.Check
/-! # The calls of the coordinator compute the text

No call panics, on any messages and replies of under 2^32 bytes each. -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open GlazeLasting (Built ChanIs outcome)
open GlazeSamples (Block Beside.Laws)
open Glaze (F Words64 Canon Holds Vec cshake fp ip text)
open Fips204 (expandA pkDecode real)
open Mldsa (used)
open GlazeJoined (Desk Setting Replies PicksOk deskOf head pickOf setting steer zeros)
open MoulinUnaided.Wire (GatherIs Holding calls encode)
open GlazeLevers.Pool (Ask RequestIs)
open GlazeLasting.Desk (Short)

section
variable [Ext]
/-- The count of messages that the open round has taken. -/
def heard (a : Ask) (h : Hub) : ℕ := a.set.length - h.gather.elim 0 (·.owing.length)
/-- The coordinator p of the pool a holds h. No round is open or closed once all blocks are ready. -/
structure HubIs (p : coordinator.Pool) (a : Ask) (h : Hub) : Prop where
  request : RequestIs p.request a
  channel : ChanIs p.channel h.ch ∧ h.ch.parties = ⟨false, a.indices, 0⟩ ∧ ¬ h.ch.party ∧ (h.closed ≠ none ∨ h.round ≠ 0 → h.ch.task = none)
  round : p.round.val = h.round
  chain : ChainIs p.chain h.chain ∧ h.chain.Fits a.L ∧ h.chain.round = h.round - a.multiply ∧ (h.chain.round = 0 → h.chain = .start a.L a.ahead)
  gather : Option.Rel GatherIs p.gather h.gather ∧ ∀ g ∈ h.gather, g.fields = a.fields h.round ∧ g.parties = h.ch.parties ∧ h.closed = none ∧
    (a.stage h.round = .chain → h.values.length = h.chain.values a.L)
  sums : Option.Rel (SumsAre · a.plan a.set.length · (heard a h)) p.sums h.sums ∧ (h.sums ≠ none → h.gather ≠ none ∧ h.round = 1)
  carries : Option.Rel (CarriesAre · a.plan a.set.length · (heard a h)) p.carries h.carries ∧ (h.carries ≠ none ↔ h.gather ≠ none ∧ h.round = a.multiply)
  values : Holding p.values.val h.values
  frames : p.frames.val.map (owned ·.val) = h.frames ∧ h.frames.length = a.set.length ∧ ∀ x ∈ h.frames, x.length = a.set.length ∧ ∀ m ∈ x, m.length < 2 ^ 32
  closed : p.closed.map (fun x => (owned x.1.val, owned x.2.val)) = h.closed ∧
    ∀ x ∈ h.closed, x.1.length = a.set.length ∧ x.2.length = a.set.length ∧ (∀ y ∈ x.1, y.length ≤ if a.stage h.round = .chain then 2 ^ 30 else 2 ^ 62) ∧
      ∀ y ∈ x.2, y.length ≤ 2 ^ 40
  busy : h.gather ≠ none ∨ h.closed ≠ none → ¬ h.Over
  last : List.Forall₂ (Option.Rel fun x y => Canon x ∧ fp x = y) p.last.val h.last ∧ h.last.length = a.L.coins
/-- **The coordinator of a pool**, on messages under 2^32 bytes. -/
class Pools : Prop where
  new : ∀ {q a}, RequestIs q a → coordinator.Pool.new q ⦃ p y => HubIs p a (.start a (a.channel cshake 0 (fun _ => []) false)) ∧ text y = encode (a.task cshake) ⦄
  take : ∀ {p a h} (j : Usize) (y : Slice U8), HubIs p a h → y.length < 2 ^ 32 → p.take j y ⦃ r p' =>
    outcome id r = (h.take a j.val (bytes y.val)).1 ∧ HubIs p' a (h.take a j.val (bytes y.val)).2 ⦄
  close : ∀ {p a h}, HubIs p a h → p.close ⦃ r p' => outcome id r = (h.close calls a).1 ∧ HubIs p' a (h.close calls a).2 ⦄
  replies : ∀ {p a h} word, HubIs p a h → p.replies word ⦃ r p' => outcome (owned ·.val) r = (h.replies a word).1 ∧ HubIs p' a (h.replies a word).2 ⦄
  reads : ∀ {p a h}, HubIs p a h → p.waiting ⦃ b => b = h.closed.isSome ⦄ ∧ p.takes_word ⦃ b => b = true ↔ h.TakesWord a ⦄ ∧ p.idle ⦃ b => b = true ↔ h.Idle ⦄ ∧
    p.over ⦃ b => b = true ↔ h.Over ⦄ ∧ (∀ n, p.ready n ⦃ b => b = true ↔ h.Ready a n.val ⦄) ∧
    p.public ⦃ r => (bytes r.sid.val, bytes r.last.val, nats r.set.val, r.blocks.val) = (h.ch.sid, zeros 64, a.set, a.L.blocks) ⦄

def blockOf (b : coordinator.Block) : Block := ⟨deskOf b.inner, b.proofs.val.map fun x => (text x.listed, owned x.handed.val)⟩
/-- The states of a block on the group g. -/
inductive Kept (g : glaze_joined.keys.Group) (Γ : Setting) : coordinator.Block → Prop
  | new {p n x b} : coordinator.Block.new g p n x = .ok (some b) → Kept g Γ b
  | seeds {b M x r} : Kept g Γ b → M.length < 2 ^ 32 → x.length < 2 ^ 32 → b.take_seeds M x = .ok r → Kept g Γ r.2
  | picks {b x r} : Kept g Γ b → PicksOk Γ x → b.score_request x = .ok r → Kept g Γ r.2
  | scores {b x r} : Kept g Γ b → Short x → b.take_scores x = .ok r → Kept g Γ r.2
  | weighed {b p a h x r} : Kept g Γ b → HubIs p a h → Short x → b.weigh_request p x = .ok r → Kept g Γ r.2
/-- **The coordinator of a block**, on a built group and beside the coordinator of any pool. No call compares the sid or the set of this pool with those of the block. -/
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
    (∀ p a h, HubIs p a h → b.passing p ⦃ r => nats r.val = passing Γ B a h ⦄ ∧ b.call p ⦃ r => r.map (·.val) = call Γ B a h ⦄) ∧
    ∀ x, Short x → let y := B.d.takeScores Γ (owned x.val)
      b.take_scores x ⦃ r b' => r = y.1 ∧ blockOf b' = { B with d := y.2 } ⦄ ∧
      (∀ k, b.combine k x ⦃ r => r.map text = B.d.combine Γ A (text g.public.pk) (g.centre.map (·.val.map ip)) k.val (owned x.val) ⦄) ∧
      b.answer_requests x ⦃ r => r.map (owned ·.val) = B.answerRequests Γ (owned x.val) ⦄ ∧
      ∀ p a h, HubIs p a h → let w := B.weighRequest Γ (5 * a.L.squares) (a.listed Γ.per) (owned x.val)
        b.weigh_request p x ⦃ r b' => r.map text = w.map (·.1) ∧ blockOf b' = { B with proofs := w.elim B.proofs (·.2) } ⦄
/-- **FIPS 204 rejects no signature that combine gives** on a pick of steer for the message M, whatever the parties sent, if A is the matrix
of the public key. Verify has no value if a sampler passes its bound. -/
def Accepted : Prop := ∀ g A Φ, Built g A Φ → let Γ := setting g A Φ; let pk := text g.public.pk
  A ∈ expandA Γ.S.P real used (pkDecode Γ.S.P pk).1 → ∀ b, Kept g Γ b → ∀ (k : Usize) x σ M cells,
    (blockOf b).d.picks[k.val]?.join = steer Γ.S Φ (Γ.mu M) cells Γ.signers → Short x → b.combine k x = .ok (some σ) →
    ∀ v ∈ Fips204.verify Γ.S.P real used pk M (text σ) [], v = some true

end
def PoolClaim : Prop := ∀ [Ext] [Pool.Requests] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Beside.Laws], Words64 → Pools
def BlockClaim : Prop := ∀ [Ext] [Check.Sized] [Pool.Requests] [Lanes.Laws] [Pools] [Beside.Laws], Words64 → Blocks ∧ Accepted

end Refine.GlazeLevers.Desk

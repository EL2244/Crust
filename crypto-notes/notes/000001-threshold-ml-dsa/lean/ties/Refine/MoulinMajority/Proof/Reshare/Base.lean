import Refine.MoulinMajority.Proof.Channel.Send
import Refine.MoulinMajority.Proof.Reshare.Flow
import Refine.MoulinMajority.Proof.Task.Start
open Common MoulinMajority
/-! # How a party of resharing is read -/
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- What stays fixed in a session: the old parties, the key, the new committee and its bytes, the seed of the party's
ML-KEM key, and the share of an old party. -/
structure Fixed (G : Setup) where (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (new : Bytes) (kem : Dig) (share : Vals)
abbrev Fixed.t (p : Fixed G) : MoulinMajority.Task G := .reshare p.S p.key p.ρ
/-- What holds in each round. -/
structure Base (role : Role) (p : Fixed G) (early : Bool) (s : reshare.Reshare) (H : Here G) : Prop where
  t : H.l.task = p.t
  ch : ChannelIs role early 0 s.ch H
  task : TaskIs s.task H.l.task H.l.parts
  plain : H.l.start = 0 ∧ H.l.attempts = 0
  next : CommitteeIs (G := G) s.next.committee p.ρ p.new ∧ PublicKeyIs s.next.key p.key.rho (X.ora (.a p.key.rho)) p.key.t
  who : role = .live ∨ role = .follower ∧ H.l.party ∈ H.l.task.receivers
  named : role = .live → H.l.n ≠ 0 → H.Named X
  keys : role = .live → ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.l.n ≠ 0 ∨ j ∉ greeted H.l.task H.l.party → (H.keys j).length = 64
  own : role = .live → H.l.party ∈ H.l.task.receivers → H.keys H.l.party = []
/-- The party has sent its message and waits. -/
structure Waiting' (role : Role) (p : Fixed G) (early : Bool) (s : reshare.Reshare) (H : Here G) : Prop where
  (base : Base X role p early s H) (flies : Flies role H) (waits : Waits X role s.ch H) (back : H.ReadsBack X) (spread : H.spread = false)
/-- Points that stand under a condition. -/
def Under (c : Prop) (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) (n : ℕ × ℕ) (v : Vals) : Prop := if c then HoldsBoth x n v else Bare x

variable {X} {role : Role} {p : Fixed G} {early : Bool} {s : reshare.Reshare} {H : Here G}
theorem fields_eq {l : Link G} (ht : l.task = p.t) (h0 : l.attempts = 0) : l.fields = ([[.nonces, .ciphertexts l.task.partyList l.task.receiverList, .ciphertexts l.task.receiverList (partyList l.task)],
    [.deal false, .deal true], [.echo "dealt" (partyList l.task) (partyList l.task)], [.sum l.task.partyList [(false, 2960), (true, 1312)]],
    [.echo "coin" l.task.partyList (partyList l.task) [(false, 16), (true, 32)]], [.echo "rows" (partyList l.task) l.task.receiverList [(false, 16), (true, 32)]],
    [.echo "stored" l.task.receiverList l.task.receiverList]] : List (List (MoulinMajority.Field G))).getD l.n [] := by
  rw [Link.fields, if_pos h0, ht]; rfl
namespace Base
variable (h : Base X role p early s H)
include h
theorem sound : Sound H.l.task := h.ch.group.sound
theorem attempts : H.l.task.attempts = 0 := by rw [h.t]; rfl
theorem k : H.l.task.slots = 0 := by rw [h.t]; rfl
theorem dealers : H.l.task.dealers = H.l.task.partyList := by rw [h.t]; rfl
theorem apart {j : Party G} (a : j ∈ H.l.task.parties) : j ∉ H.l.task.receivers := fun b => disjoint_left.1 (disjoint_old_new h.sound.task) a b
theorem new_ne : H.l.task.receivers ≠ ∅ := by
  have := h.sound.task; rw [h.t] at this ⊢
  exact fun e => (new_eq_empty this).1 e _ _ _ rfl
theorem live_of_old (a : H.l.party ∈ H.l.task.parties) : role = .live := h.who.elim id fun b => absurd b.2 (h.apart a)
theorem live (a : role ≠ .follower) : role = .live := h.who.elim id fun b => absurd b.1 a
theorem side : H.l.party ∈ H.l.task.parties ∨ H.l.party ∈ H.l.task.receivers := mem_partiesOf.1 h.ch.member
theorem parties (b : Bool) : H.l.task.holders b = if b then H.l.task.receiverList else H.l.task.partyList := by
  cases b
  · exact h.dealers
  · simp only [Task.holders, if_true, if_neg h.new_ne]; rfl
theorem keyed (a : role = .live) (hn : H.l.n ≠ 0) : H.Keyed := fun j hj ne e => by
  have := h.keys a j hj ne (.inl hn); rw [e] at this; cases this
theorem round : s.ch.round.val = H.l.n + 1 := by have := h.ch.round; rw [h.plain.1] at this; exact this
theorem deal (b : Bool) {d : deal.Deal} (hk : d.kept = b) (hc : nats d.counts.val = if b then [2960, 1312] else [32, 64]) : DealIs d H.l.task b := by
  have w := width_facts h.sound
  have c : H.l.task.plan.count H.l.task b = if b then (2960, 1312) else (32, 64) := by rw [h.t]; rfl
  refine ⟨hk, by rw [hc, c]; cases b <;> rfl, fun a => ?_, h.k⟩
  rw [side_dealings, c]
  exact (Packed.per_le_self _ _ w.2.1).trans (by cases a <;> cases b <;> simp [Moulin.side])
/-- Another state of the code with the same channel, task and key. -/
theorem congr {s' : reshare.Reshare} {e : Bool} (hc : ChannelIs role e 0 s'.ch H) (ht : s'.task = s.task)
    (h1 : s'.next.committee = s.next.committee) (h2 : s'.next.key = s.next.key) : Base X role p e s' H :=
  ⟨h.t, hc, ht ▸ h.task, h.plain, by rw [h1, h2]; exact h.next, h.who, h.named, h.keys, h.own⟩
theorem passed : Base X role p early s (Reshare.passed H) :=
  ⟨h.t, h.ch.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl, h.task, h.plain, h.next, h.who,
    fun a b => (h.named a b).congr rfl rfl rfl rfl rfl rfl, h.keys, h.own⟩
/-- The state after a reply past the first. -/
theorem after (hn : H.l.n ≠ 0) {x : Cut G} {common : Bytes} {c : channel.Channel}
    (hc : ChannelIs role early 0 c { H with l := H.linkAt X x common }) (o : Host) :
    Base X role p early { s with ch := c } (H.afterAt X o x common) := by
  have k := (took_afterAt X H o x common)
  have e : (H.afterAt X o x common).l.parts = H.l.parts ∧ (H.afterAt X o x common).l.start = H.l.start ∧
    (H.afterAt X o x common).l.attempts = H.l.attempts := by rw [k.link]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨k.t.trans h.t, hc.afterAt hn o, by rw [k.t, e.1]; exact h.task, by rw [e.2.1, e.2.2]; exact h.plain, h.next,
    by rw [k.t, k.party]; exact h.who, fun a _ => (h.named a hn).afterAt hn o, fun a j hj ne _ => ?_, fun a b => ?_⟩
  · rw [k.t] at hj; rw [k.party] at ne; rw [(k.kept hn).2.1]; exact h.keys a j hj ne (.inl hn)
  · rw [k.t, k.party] at b; rw [(k.kept hn).2.1, k.party]; exact h.own a b
/-- The message leaves, and the party waits. -/
theorem send {b : Message G} {echo : Finset (Party G)} {lists : Bool} {step : MoulinMajority.Step} (hs : step = .other ∨ step = .commit) (hn : H.l.n < 7)
    (he : ∀ f ∈ H.l.fields, isTagged f → H.l.n ≠ 0 ∧ ∀ j ∈ f.senders H.l.task, j ∈ echo)
    (hz : role ≠ .follower → (H.sending b echo lists false step).Sized X) (hb : (H.sending b echo lists false step).ReadsBack X) {m}
    (hm : MessageIs X role (H.sending b echo lists false step) b m) : channel.Channel.send (X := X.ext) s.ch m ⦃ r =>
      bytes r.1.val = sentAt X role (H.sending b echo lists false step) b ∧
      Waiting' X role p early { s with ch := r.2 } (H.sending b echo lists false step) ⦄ := by
  have f : (H.sending b echo lists false step).l.fields = H.l.fields := by rcases hs with rfl | rfl <;> rfl
  have fl : Flies role (H.sending b echo lists false step) := by
    refine ⟨roundOk_session h.sound h.plain.2, fun a ⟨g, hg, t⟩ => ?_, fun g hg t j hj => ?_, fun _ w x hw => ?_⟩
    · rw [f] at hg; exact ⟨(he g hg t).1, h.keyed a (he g hg t).1⟩
    · rw [f] at hg
      refine (he g hg t).2 j ?_
      cases g <;> first | exact List.mem_of_mem_filter hj | cases t
    · have := ((roundOk_session h.sound h.plain.2).spread w x (f ▸ hw)).1
      exact absurd this h.new_ne
  have c := h.ch.sending b echo lists false step
  refine spec_mono (c.send_spec fl hz hm) fun r ⟨r1, r2⟩ => ⟨r1, ⟨h.t, r2 ▸ c.fields _ _, h.task, h.plain, h.next, h.who,
    fun a n => (h.named a n).congr rfl rfl rfl rfl rfl rfl, h.keys, h.own⟩, fl, ⟨by rw [r2]; exact hm, ?_⟩, hb, rfl⟩
  rw [f, fields_eq h.t h.plain.2]
  generalize H.l.n = n at hn
  interval_cases n <;> simp
end Base
theorem sent_getD (H : Here G) (b : Message G) : (if H.Sends then some (H.messageAt X b) else none).getD [] = sentAt X .live H b := by
  split_ifs with a
  · rfl
  · show [] = H.messageAt X b
    rw [Here.messageAt, List.filter_eq_nil_iff.2 fun f hf u => a ⟨f, hf, of_decide_eq_true u⟩]; rfl
end Refine.Moulin.Reshare

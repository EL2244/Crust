import Refine.MoulinHelpedSealed.Keys.Inner.Land
open Common MoulinMajority MoulinHelped
/-! # From the message of a round to its result -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y v : Bytes} {e : Bool}
  {s s1 : keygen.KeyGen} {H : Here G} {a : Array U8 64#usize} {sid : Dig} {keep : OutputShares} {ch : channel.Channel}

variable (X ρ y) in
/-- The session inside stands past the commit point, before the tag test. -/
def LateIn (sid : Dig) (keep : OutputShares) (s : keygen.KeyGen) (H : Here G) (k : Key.Rest G) : Prop :=
  Key.Waiting' X .live (bare s) H ∧ LateAt X .live ρ y sid keep (bare s) H k
variable (X) in
def SendsIn (H : Here G) (b : MoulinHelped.Message G) (At : keygen.KeyGen → Prop) (r : Key.Turned) : Prop :=
  ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = H.messageAt X b ∧ H.Sized X ∧ At r.2
variable (X kem ρ y) in
def EarlyIn' (H : Here G) (f : PreCommit G (PrepResult G)) (r : Key.Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why)
  | .send S k => (S.step = if H.l.n = 22 then .commit else .other) ∧ SendsIn X (H.sent' S) (S.body H.own) (EarlyIn X kem ρ y · (H.sent' S) k) r
  | .done κ => let b := (moveSent H).body (keepAt κ H); let H' := (passed H).sending b ∅ false false .other
    SendsIn X H' b (LateIn X ρ y (H.reply 1).sid (keepAt κ H) · H' (after24 H.l.task H.l.party (H.reply 1).sid)) r
  | _ => False
variable (X ρ y) in
def LateIn' (sid : Dig) (keep : OutputShares) (H : Here G) (f : PostCommit G Unit) (r : Key.Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why)
  | .send S k => let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
    S.step = .other ∧ SendsIn X H' (S.body keep) (LateIn X ρ y sid keep · H' k) r
  | _ => False
theorem after_rehash (H : Here G) (o x z u v) : rehash ((rehash H u).afterAt X o x z) v = rehash (H.afterAt X o x z) v := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, n⟩⟩ := H
  cases n <;> rfl
theorem message_rehash {b m} (h : MessageIs X .live H b m) (v : Bytes) : MessageIs X .live (rehash H v) b m :=
  ⟨h.fields.imp fun _ _ f => FieldIs.rehash f v, h.entries⟩
theorem flies_rehash (h : Flies .live H) (v : Bytes) : Flies .live (rehash H v) := ⟨RoundOk.rehash h.ok v, h.keyed, h.echoes, h.spread⟩
theorem staged_rehash (h : Key.Staged X .live H) (v : Bytes) : Key.Staged X .live (rehash H v) := ⟨flies_rehash h.flies v, h.sized, h.more, h.back, h.fields⟩
theorem late_rehash {k} (h : LateAt X .live ρ y sid keep (viewed s a) H k) (ev : bytes s.ch.view.val = v) : LateAt X .live ρ y sid keep (bare s) (rehash H v) k :=
  ⟨⟨h.runs, h.laid, ChannelIs.rehash h.ch ev, h.task, h.attempts, h.past, h.named, h.committee,
    ⟨h.kept.tied, h.kept.gram, h.kept.bits, h.kept.masks, h.kept.masksQ, h.kept.seeds, h.kept.extra⟩, h.keys⟩, h.stage⟩
theorem late_viewed {k} (h : LateAt X .live ρ y sid keep (bare s) H k) : LateAt X .live ρ y sid keep (viewed s s.ch.view) H k := h
/-- The message leaves, whatever list the channel holds. -/
theorem send_shut {m : Key.Message} (hc : ChannelIs .live e 0 (bareCh ch) H) (hm : MessageIs X .live H H.l.last m) (f : Key.Staged X .live H) :
    channel.Channel.send (X := X.ext) ch m ⦃ z => bytes z.1.val = H.messageAt X H.l.last ∧ bareCh z.2 = { bareCh ch with fields := m.1, listed := m.2 } ⦄ :=
  transfer (send_bare (E := X.ext) ch m) (hc.send_spec f.flies (fun _ => f.sized) hm)
theorem waiting_of {m : Key.Message} {c} (hm : MessageIs X .live H H.l.last m) (f : Key.Staged X .live H) (st : H.l.start = 0)
    (u : bareCh c = { bareCh s.ch with fields := m.1, listed := m.2 }) : Key.Waiting' X .live (bare { s with ch := c }) H :=
  ⟨by show Waits X .live (bareCh c) H; rw [u]; exact ⟨hm, f.fields⟩, f.flies, f.back, st⟩
theorem early_send (K : Checks X .live C) {c f m} (g : Key.EarlyGoes X .live kem C ρ y c H f (.Ok m, viewed s1 a)) (n0 : H.l.n ≠ 0)
    (ev : bytes s1.ch.view.val = v) :
    channel.Channel.send (X := X.ext) s1.ch m ⦃ z => EarlyIn' X kem ρ y (rehash H v) f (.Ok (.Send z.1), { s1 with ch := z.2 }) ⦄ := by
  obtain ⟨-, -, q⟩ := g
  cases f with
  | send S k =>
    obtain ⟨_, ⟨⟩, st, hm, sg, d⟩ := q
    have ea : bytes a.val = H.l.digest := d.ch.view n0
    have hc : ChannelIs .live (keyed H.l.n) 0 (bareCh s1.ch) (rehash (H.sent' S) v) := ChannelIs.rehash d.ch ev
    refine spec_mono (send_shut hc (message_rehash hm v) (staged_rehash sg v)) fun ⟨w, c2⟩ ⟨u1, u2⟩ =>
      ⟨st, w, rfl, u1, sg.sized, waiting_of (s := s1) (message_rehash hm v) (staged_rehash sg v) d.start u2, ?_, C, a, K, ?_⟩
    · show ChannelIs _ _ _ (bareCh c2) _
      rw [u2]; exact hc.fields ..
    · show EarlyAt X .live kem C ρ y { viewed s1 a with ch := { bareCh c2 with view := a } } (rehash (H.sent' S) (bytes a.val)) k
      rw [u2, ea]; exact d.sent m.1 m.2
  | fail => cases q.1
  | _ => exact q.elim
theorem early_stop {c f b} (g : Key.EarlyGoes X .live kem C ρ y c H f (.Err b, viewed s1 a)) :
    EarlyIn' X kem ρ y (rehash H v) f (.Err b, s1) := by
  obtain ⟨-, -, q⟩ := g
  cases f with
  | fail => obtain rfl : b = _ := core.result.Result.Err.inj q.1; rfl
  | send S k => obtain ⟨_, ⟨⟩, -⟩ := q
  | _ => exact q.elim
theorem late_send {s0 f m} (g : LateGoes X .live ρ y sid keep s0 H f (.Ok m, viewed s1 a)) (st : H.l.start = 0)
    (ev : bytes s1.ch.view.val = v) :
    channel.Channel.send (X := X.ext) s1.ch m ⦃ z => LateIn' X ρ y sid keep (rehash H v) f (.Ok (.Send z.1), { s1 with ch := z.2 }) ⦄ := by
  obtain ⟨-, q⟩ := g
  cases f with
  | send S k =>
    obtain ⟨_, ⟨⟩, st', hm, sg, d⟩ := q
    have d' := late_rehash d ev
    refine spec_mono (send_shut d'.ch (message_rehash hm v) (staged_rehash sg v)) fun ⟨w, c2⟩ ⟨u1, u2⟩ =>
      ⟨st', w, rfl, u1, sg.sized, waiting_of (s := s1) (message_rehash hm v) (staged_rehash sg v) st u2, ?_⟩
    show LateAt X .live ρ y sid keep { bare s1 with ch := bareCh c2 } _ k
    rw [u2]; exact d'.sent m.1 m.2
  | fail => cases q
  | _ => exact q.elim
theorem late_stop {s0 f b} (g : LateGoes X .live ρ y sid keep s0 H f (.Err b, viewed s1 a)) :
    LateIn' X ρ y sid keep (rehash H v) f (.Err b, s1) := by
  obtain ⟨-, q⟩ := g
  cases f with
  | fail => obtain rfl : b = _ := core.result.Result.Err.inj q; rfl
  | send S k => obtain ⟨_, ⟨⟩, -⟩ := q
  | _ => exact q.elim
end Refine.Helped.ShutKey

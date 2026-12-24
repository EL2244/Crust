import Refine.MoulinHelped.Proof.Short.Send
open Common MoulinMajority MoulinHelped
/-! # A short phase of the code beside the steps of the model -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded LiveIs chosen liveOf rel_get)
variable {G : Setup} (X : Tables) (role : Role) (pub : ℕ → ℕ → Fq) (H0 : Here G) (keep o : OutputShares) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)

/-- The state in which the message of m has left, on the shares o. The follower adds no pad. -/
def sentAs (H : Here G) (m : Outgoing G OutputShares) : Here G :=
  let H := H.turned X m.step; let y := (m.body o).sum + if role = .follower then 0 else H.padsAt X
  { H with l := { H.l with last := { sum := if m.holds H.full then m.shown y else 0 } }, full := if m.holds H.full then y else H.full,
           passed := decide (m.holds H.full), echo := m.echo, lists := m.lists, spread := m.spread }
theorem sentAs_live (H : Here G) (m : Outgoing G OutputShares) : sentAs X .live (additiveShares H.l.task H.l.party keep) H m = H.briefing X m keep := by
  have e : (H.turned X m.step).l.task = H.l.task ∧ (H.turned X m.step).l.party = H.l.party := ⟨rfl, rfl⟩
  simp only [sentAs, Here.briefing, e, reduceCtorEq, if_false]
/-- The state H lies r replies into a short phase on the batch that ended in H0. -/
structure InShort (r : ℕ) (H : Here G) : Prop where
  (t : H.l.task = H0.l.task) (party : H.l.party = H0.l.party) (rid : H.l.sid = H0.l.sid) (keys : H.keys = H0.keys) (start : H.l.start = H0.l.n)
  (n : H.l.n = H0.l.n + r) (attempts : H.l.attempts = ts.length) (live : H.l.live ≤ 32) (brief : H.l.fast = true)
/-- The counts of values in message r + 1. -/
def sizeAt (live r : ℕ) : ℕ × ℕ :=
  [(0, 1536 * ts.length), (1 * live, 8 * live), (4 * live, 8 * #H0.l.task.signers * live), (1280 * live, 0 * live)].getD r (0, 0)
/-- The challenges on the opened w. -/
abbrev picked (w : Vals) : ℕ → Option Pick := Sign.pickAt X H0.l.task.row p.A mu (digits p ts w)
/-- The attempts l have their challenges. -/
structure Lives (w : Vals) (l : List ℕ) (s : short.Short) (H : Here G) : Prop where
  (eq : l = liveOf ts (picked X H0 p ts mu w)) (ne : l ≠ []) (count : H.l.live = l.length)
  (all : List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w (picked X H0 p ts mu w)) s.live.val l) (drained : ∀ a ∈ s.waiting.val, a = none)
/-- What the phase s holds while it waits for reply r + 1, and what the steps do with that reply. -/
inductive Stands (w : Vals) (s : short.Short) (H : Here G) : ℕ → Rest G → Prop
  | one : WaitingIs role H0.l.task keep o pub (Sign.imageIn p ts) s.waiting.val ts → s.live.val = [] → nats s.numbers.val = ts →
      H.asked.map (·.val) = ts → H.masked = p.maskedKey →
      Stands w s H 0 (after1 H0.l.task (placeAs role H0) p ts mu)
  | two {l} : Lives X role pub H0 keep o p ts mu w l s H → H.l.picks.length / 256 = l.length → Stands w s H 1 (after2 H0.l.task (placeAs role H0) l (chosen (picked X H0 p ts mu w)))
  | three {l x} : Lives X role pub H0 keep o p ts mu w l s H → Stands w s H 2 (after3 H0.l.task (placeAs role H0) l (chosen (picked X H0 p ts mu w)) x)
/-- The channel of s waits in the state H for the reply to message r + 1, which s keeps in full. -/
structure Sent' (r : ℕ) (s : short.Short) (H : Here G) : Prop where
  (ch : ChannelIs role false 0 s.ch H) (waits : Waits X role s.ch H) (flies : Flies role H) (digest : bytes s.mu.val = mu)
  (quiet : H.lists = false) (asked : Sign.Asked ts) (phase : InShort H0 ts r H) (last : Both s.last (sizeAt H0 ts H.l.live r) H.full)
  (fields : H.l.fields = [.sum (H0.l.task.signers.sort (· ≤ ·)) (formOf (sizeAt H0 ts H.l.live r))]) (context : bytes s.context.val = H.context)
/-- The phase s waits for reply r + 1 in the state H, and the steps go on as k. From the first reply on, w is the opened w. -/
structure ShortAt (r : ℕ) (w : Vals) (s : short.Short) (H : Here G) (k : Rest G) : Prop extends Sent' X role H0 ts mu r s H where
  stands : Stands X role pub H0 keep o p ts mu w s H r k
/-- The phase belongs to the batch that ended in H0. -/
def Belongs (s : short.Short) : Prop := bytes s.ch.session.val = H0.l.sid ∧
  s.ch.me.val = if role = .follower then (partyList H0.l.task).length else placeOf H0.l.task H0.l.party
/-- The phase holds no attempt, guard or message. -/
def Wiped (s : short.Short) : Prop := s.live.val = [] ∧ (∀ a ∈ s.waiting.val, a = none) ∧
  alloc.vec.Vec.val s.last.1 = [] ∧ alloc.vec.Vec.val s.last.2 = []
/-- After the last message a signer has ended, and the follower holds the live attempts. -/
def Final (w : Vals) (s : short.Short) (H : Here G) : Prop := Belongs role H0 s ∧
  if role = .follower then Sent' X role H0 ts mu 3 s H ∧ ∃ l, Lives X role pub H0 keep o p ts mu w l s H else Closed s.ch ∧ Wiped s
/-- The result of a round, where the steps go on as f from the state H. -/
def Goes (r : ℕ) (w : Vals) (H : Here G) (f : PostCommit G Unit) (e : core.result.Result (moulin_majority.Step Bool) Abort × short.Short) : Prop := match f with
  | .fail => (∃ v, e.1 = .Ok (.Done true v) ∧ v.val = []) ∧ Belongs role H0 e.2 ∧ Closed e.2.ch ∧ e.2.live.val = [] ∧ Wiped e.2
  | .done _ | .ask .. => False
  | .send m k => let H' := sentAs X role o H m
    ∃ v, bytes v.val = sentAt X role H' H'.l.last ∧
      if H'.IsLast then e.1 = .Ok (.Done H'.passed v) ∧ Final X role pub H0 keep o p ts mu w e.2 H'
      else e.1 = .Ok (.Send v) ∧ ShortAt X role pub H0 keep o p ts mu r w e.2 H' k
/-- The steps with their call for challenges answered. -/
def answered : PostCommit G Unit → PostCommit G Unit
  | .ask (.offsets r A mu wt) k => k (Sign.pickAt X r A mu wt)
  | f => f
/-- The channel of s took the reply y, with the pieces x, and holds the state after it. -/
structure Took (s : short.Short) (H : Here G) (y : Slice U8) (h : Host) (x : Cut G) (common : Bytes) (d : wire.Landed) (c : channel.Channel) : Prop where
  take : channel.Channel.take (X := X.ext) s.ch y = ok (.Ok d, c)
  landed : LandedIs role H.l d x common
  ch : ChannelIs role false 0 c (H.afterAt X h x common)
  closed : Closed c

variable {X role pub H0 keep o p ts mu} {H : Here G} {r : ℕ} {b : deposit.Ready} {s : short.Short}
theorem InShort.sent (h : InShort H0 ts r H) (m) : InShort H0 ts r (sentAs X role o H m) :=
  ⟨h.t, h.party, h.rid, h.keys, h.start, h.n, h.attempts, by
    show (H.staged m.step).l.live ≤ 32
    cases m.step <;> first | exact h.live | exact List.countP_le_length.trans (by simp), h.brief⟩
theorem InShort.after (h : InShort H0 ts r H) (hn : 3 ≤ H0.l.n) (a x common) : let H' := H.afterAt X a x common
    InShort H0 ts (r + 1) H' ∧ H'.l.live = H.l.live ∧ H'.full = H.full := by
  have n0 : ¬ H.l.n = 0 := by rw [h.n]; omega
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg n0, Here.linkAt, Here.ridAt]
  exacts [h.t, h.party, h.rid, h.keys, h.start, by rw [h.n]; omega, h.attempts, h.live, h.brief]
/-- The context of the next round, after a reply. -/
theorem context_after (hn : H.l.n ≠ 0) (a x common) : let H' := H.afterAt X a x common; let w := (H.landingAt X x common).r.sum
    (∀ c, H'.contextAt X (.testValue c) = hashed X "mask" [H.context, factsOf (ofP H.masked) H.asked w (.testValue c), common]) ∧
    (∀ c, H'.contextAt X (.accept c) = hashed X "mask" [H.context, H.l.later w common, common]) ∧
    ∀ c, H'.contextAt X (.release c) = hashed X "mask" [H.context, H.l.later w common, common] := by
  intro H' w
  have e : (H.landingAt X x common).n = H.l.n := rfl
  have a1 : H'.past = (H.landingAt X x common).r :: H.past ∧ H'.context = H.context ∧ H'.masked = H.masked ∧ H'.asked = H.asked := by
    simp only [H', Here.afterAt, Here.tailAt, e, if_neg hn, and_self]
  have a2 : H'.lastCommon = common := by
    rw [Here.lastCommon, a1.1]
    show (common.map (·.val)).map _ = _
    rw [List.map_map]; exact (List.map_congr_left fun z _ => Fin.ext (Nat.mod_eq_of_lt z.2)).trans (List.map_id _)
  have a3 : ({ H'.l with n := H'.l.n - 1 } : Link G).later w common = H.l.later w common := by
    simp only [H', Here.afterAt, Here.tailAt, e, if_neg hn, Here.linkAt, Link.later, Nat.add_sub_cancel]
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> simp only [Here.contextAt, a1, a2, List.headD_cons, hashed]
  exacts [rfl, congrArg (fun z => List.ofFn (X.hashOf "mask" [H.context, z, common])) a3, congrArg (fun z => List.ofFn (X.hashOf "mask" [H.context, z, common])) a3]
theorem InShort.ne (h : InShort H0 ts r H) (hn : 3 ≤ H0.l.n) : H.l.n ≠ 0 := by rw [h.n]; omega
theorem InShort.belongs {e k} (h : InShort H0 ts r H) (hn : 3 ≤ H0.l.n) (hc : ChannelIs role e k s.ch H) : Belongs role H0 s :=
  ⟨(hc.session (h.ne hn)).trans h.rid, by rw [hc.me, h.t, h.party]⟩
theorem InShort.round {c : channel.Channel} {e} (h : InShort H0 ts r H) (hc : ChannelIs role e 0 c H) : c.round.val = r + 1 := by
  have := hc.round; rw [h.n, h.start] at this; omega
theorem InShort.fields (h : InShort H0 ts r H) (hb : Signer role b H0 keep o p) (ha : Sign.Asked ts) (r4 : r < 4) (hl : r ≠ 0 → H.l.live ≠ 0) :
    H.l.fields = [.sum (H0.l.task.signers.sort (· ≤ ·)) (formOf (sizeAt H0 ts H.l.live r))] := by
  have := ha.pos; have := hb.count.2.1
  rw [Link.fields, if_neg (h.attempts ▸ ha.pos), h.brief, h.t, h.attempts, h.n, h.start, Nat.add_sub_cancel_left]
  match r, r4, hl with
  | 0, _, _ => simp [fastRounds, sizeAt, formOf, *]
  | 1, _, hl | 2, _, hl | 3, _, hl => have := hl (by decide); simp [fastRounds, sizeAt, formOf, this, hb.some.ne_empty]
theorem InShort.last {S F} (h : InShort H0 ts r H) (fs : H.l.fields = [.sum S F]) : H.IsLast ↔ r = 3 := by
  simp [Here.IsLast, fs, h.brief, h.n, h.start]
theorem belongs_eq (h : Belongs role H0 s) (hb : Signer role b H0 keep o p) : short.Short.belongs s b = ok true := by
  have e1 : b.batch.ch.session = s.ch.session := Aeneas.Std.Array.ext _ _ (bytes_inj.1 ((hb.ch.session (by have := hb.past; show H0.l.n ≠ 0; omega)).trans h.1.symm))
  have e2 : b.batch.ch.me = s.ch.me := UScalar.eq_of_val_eq (hb.ch.me.trans h.2.symm)
  simp [short.Short.belongs, short.Short.spends, Rust.array_eq, e1, e2, hb.lives]
/-- send gives the message of a row of values and leaves the channel waiting. -/
theorem send_row (hb : Signer role b H0 keep o p) (ha : Sign.Asked ts) (ph : InShort H0 ts r H) (r4 : r < 4) (hc : ChannelIs role false 0 s.ch H)
    (hu : bytes s.mu.val = mu) (l n x step own holds) (hx : bytes s.context.val = H.contextAt X step) (pads : Bool) (hp : pads = decide (holds H.full)) {both} {v : Vals}
    (hv : Both both (n.1 * l.length, n.2 * l.length) v) (ev : v = if pads then inRow l n (x o) else 0) :
    let H' := sentAs X role o H (rowSent l n x step own holds)
    sizeAt H0 ts H'.l.live r = (n.1 * l.length, n.2 * l.length) → (r ≠ 0 → H'.l.live ≠ 0) →
    (∀ k < n.2 * l.length, own k ↔ r = 2 ∧ k % #H0.l.task.signers = placeAs role H0) →
    short.Short.send (X := X.ext) s b both pads ⦃ e => bytes e.1.val = sentAt X role H' H'.l.last ∧ ∃ c full, e.2 = { s with ch := c, last := full } ∧
      ChannelIs role false 0 c H' ∧ (pads → Sent' X role H0 ts mu r e.2 H') ⦄ := by
  intro H' sz lv ho
  have ph' : InShort H0 ts r H' := ph.sent _
  have hc' : ChannelIs role false 0 s.ch H' := hc.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  have fs := ph'.fields hb ha r4 lv
  have := ha.le; have := ph'.live; have := hb.count.2.2
  have fl : Flies role H' := ⟨roundOk_short hc'.group.sound (ph'.t ▸ hb.plain.2.1) (ph'.attempts ▸ ha.pos) ph'.brief ⟨by rw [ph'.attempts]; omega, by omega⟩,
    fun _ u => by simp [fs, isTagged] at u, fun f u => by simp [fs] at u; simp [u, isTagged], fun _ _ _ u => by simp [fs] at u⟩
  have small : (sizeAt H0 ts H'.l.live r).1 ≤ 2 ^ 21 ∧ (sizeAt H0 ts H'.l.live r).2 ≤ 2 ^ 21 := by
    have : 8 * #H0.l.task.signers * H'.l.live ≤ 8 * 128 * 32 := Nat.mul_le_mul (by omega) ‹_›
    match r, r4 with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [sizeAt, List.getD_cons_succ, List.getD_cons_zero]; omega
  have pd : H'.padsAt X = (H.turned X step).padsAt X := rfl
  refine spec_mono (send_spec hb hc' ph'.t ph'.party hx fl ph'.keys small fs (sz ▸ hv) pads rfl fun nf => ?_)
    fun e ⟨e1, c, full, e2, e3, e4, e5⟩ => ⟨e1, c, full, e2, e3, fun u => ?_⟩
  · rw [sz, ph'.round hc', ev, pd]
    by_cases u : holds H.full
    · have e : H'.l.last.sum = (rowSent l n x step own holds).shown (inRow l n (x o) + (H.turned X step).padsAt X) :=
        (if_pos u).trans (congrArg _ (congrArg _ (if_neg nf)))
      simp only [e, hp, u, nf, decide_true, ne_eq, not_false_eq_true, and_self, if_true, rowSent, cut]
      exact ⟨fun k hk => if_pos hk, fun k hk => (if_pos hk).trans (if_congr ((ho k hk).trans (by omega)) rfl rfl)⟩
    · simp [show H'.l.last.sum = 0 from if_neg u, hp, u]
  · have hh : holds H.full := by simpa [hp] using u
    have e : H'.full = inRow l n (x o) + if role = .follower then 0 else (H.turned X step).padsAt X := if_pos hh
    rw [e2]
    refine ⟨e3, e4, fl, hu, rfl, ha, ph', ?_, fs, hx⟩
    rw [e]; rw [ev, pd] at e5
    by_cases nf : role = .follower <;> simpa [u, nf] using e5
end Refine.Helped.Short

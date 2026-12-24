import Refine.MoulinHelped.Proof.Channel.Send
import Refine.MoulinHelped.Proof.Sign.Flow
import Refine.MoulinHelped.Proof.Sign.Ready
open Common MoulinMajority MoulinHelped
/-! # An online phase of the code beside the steps of the model -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) (role : Role) (pub : ℕ → ℕ → Fq) (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)

/-- The request names rising attempts below 32. -/
structure Asked (ts : List ℕ) : Prop where (ne : ts ≠ []) (rises : ts.Pairwise (· < ·)) (low : ∀ τ ∈ ts, τ < 32)
/-- The state H lies r replies into a phase on the batch that ended in H0. -/
structure InPhase (r : ℕ) (H : Here G) : Prop where
  (t : H.l.task = H0.l.task) (party : H.l.party = H0.l.party) (rid : H.l.sid = H0.l.sid) (keys : H.keys = H0.keys) (start : H.l.start = H0.l.n)
  (n : H.l.n = H0.l.n + r) (attempts : H.l.attempts = ts.length) (live : H.l.live ≤ 32) (long : H.l.fast = false)
/-- The challenges on the digits wt. -/
abbrev picked (wt : ℕ → Option Digits) : ℕ → Option Pick := pickAt X H0.l.task.row p.A mu wt
/-- What the phase s holds while it waits for reply r + 1, and what the steps do with that reply. -/
inductive Holds (wt : ℕ → Option Digits) (s : sign.Signing) (H : Here G) : ℕ → Rest G → Prop
  | one : LiveIs role keep pub (imageIn p ts) s.live.val ts → s.picks.val = [] → H.spread = false →
      Holds wt s H 0 (after1 H0.l.task H0.l.party p ts mu)
  | two : LiveIs role keep pub (imageIn p ts) s.live.val ts → s.picks.val = [] → H.spread = true →
      (role ≠ .follower → HoldsQ s.own.val (H0.l.task.groups (1536 * ts.length)) (H.l.last.entry H.l.party) ∧
        H.l.last.entry H.l.party = cut (0, H0.l.task.groups (1536 * ts.length)) (H.l.last.entry H.l.party)) →
      Holds wt s H 1 (after2 H0.l.task H0.l.party p ts mu)
  | three : LiveIs role keep pub (imageIn p ts) s.live.val ts → s.picks.val = [] → H.spread = false →
      Holds wt s H 2 (after3 H0.l.task H0.l.party p ts mu)
  | four {l} : l = liveOf ts (picked X H0 p mu wt) → l ≠ [] → LiveIs role keep pub (imageIn p ts) s.live.val l →
      PicksAre p.A wt (picked X H0 p mu wt) s.picks.val l → H.spread = false → H.l.live = l.length →
      Holds wt s H 3 (after4 H0.l.task H0.l.party l (chosen (picked X H0 p mu wt)))
  | five {l} : l = liveOf ts (picked X H0 p mu wt) → l ≠ [] → LiveIs role keep pub (imageIn p ts) s.live.val l →
      PicksAre p.A wt (picked X H0 p mu wt) s.picks.val l → H.spread = false → H.l.live = l.length →
      Holds wt s H 4 (after5 H0.l.task l (chosen (picked X H0 p mu wt)))
/-- The channel of s waits in the state H. -/
structure Waiting' (s : sign.Signing) (H : Here G) : Prop where
  (ch : ChannelIs role false 0 s.ch H) (waits : Waits X role s.ch H) (flies : Flies role H) (digest : bytes s.mu.val = mu)
/-- The phase s waits for reply r + 1 in the state H, and the steps go on as k. -/
structure SignAt (r : ℕ) (wt : ℕ → Option Digits) (s : sign.Signing) (H : Here G) (k : Rest G) : Prop
    extends Waiting' X role mu s H where
  (back : role = .live → H.ReadsBack X) (asked : Asked ts) (phase : InPhase H0 ts r H) (holds : Holds X role pub H0 keep p ts mu wt s H r k)
/-- The phase belongs to the batch that ended in H0. -/
def Belongs (s : sign.Signing) : Prop := bytes s.ch.session.val = H0.l.sid ∧
  s.ch.me.val = if role = .follower then (partyList H0.l.task).length else placeOf H0.l.task H0.l.party
/-- After the last message a party has ended, and a follower holds the accepted attempts. -/
def Final (wt : ℕ → Option Digits) (taken : List ℕ) (s : sign.Signing) (H : Here G) : Prop :=
  Belongs role H0 s ∧ if role = .follower then Waiting' X role mu s H ∧ taken.length ≤ 32 ∧
    H.l.fields = [.toCoordinator H0.l.task.partyList [(true, 1280 * taken.length)]] ∧ LiveIs role keep pub (imageIn p ts) s.live.val taken ∧
    PicksAre p.A wt (picked X H0 p mu wt) s.picks.val taken else Closed s.ch
/-- The result of a round, where the steps go on as f from the state H. -/
def Goes (r : ℕ) (wt : ℕ → Option Digits) (taken : List ℕ) (H : Here G) (f : PostCommit G Bool)
    (e : core.result.Result (moulin_majority.Step Unit) Abort × sign.Signing) : Prop := match f with
  | .fail => e.1 = .Err .Inconsistent ∧ Belongs role H0 e.2 ∧ Closed e.2.ch
  | .done b => b = false ∧ (∃ v, e.1 = .Ok (.Done () v) ∧ v.val = []) ∧ Belongs role H0 e.2 ∧ Closed e.2.ch ∧ e.2.live.val = []
  | .ask .. => False
  | .send m k => let H' := H.sending (m.body keep) m.echo m.lists m.spread m.step
    ∃ v, bytes v.val = sentAt X role H' (m.body keep) ∧ ¬ (m.step matches .commit) ∧
      if H'.IsLast then e.1 = .Ok (.Done () v) ∧ Final X role pub H0 keep p ts mu wt taken e.2 H'
      else e.1 = .Ok (.Send v) ∧ SignAt X role pub H0 keep p ts mu r wt e.2 H' k
/-- The steps with their call for challenges answered. -/
def answered : PostCommit G Bool → PostCommit G Bool
  | .ask (.offsets r A mu wt) k => k (pickAt X r A mu wt)
  | f => f
/-- The digits and the accepted attempts after reply r + 1, whose listed values are l. -/
def digitsAfter (r : ℕ) (wt : ℕ → Option Digits) (l : Party G → Vals) : ℕ → Option Digits :=
  if r = 2 then (fit G.point H0.l.task.parties H0.l.task.f l).elim wt (digitsOf H0.l.task p ts) else wt
def takenAfter (wt : ℕ → Option Digits) (l : Party G → Vals) : List ℕ :=
  (fit G.point H0.l.task.parties H0.l.task.f l).elim [] fun a => takenOf (liveOf ts (picked X H0 p mu wt)) (a 0)
/-- The channel of s took the reply y, with the pieces x, and holds the state after it. -/
structure Took (s : sign.Signing) (H : Here G) (y : Slice U8) (o : Host) (x : Cut G) (common : Bytes) (d : wire.Landed)
    (c : channel.Channel) : Prop where
  take : channel.Channel.take (X := X.ext) s.ch y = ok (.Ok d, c)
  landed : LandedIs role H.l d x common
  ch : ChannelIs role false 0 c (H.afterAt X o x common)
  closed : Closed c

variable {X role pub H0 keep p ts mu} {H : Here G} {r : ℕ} {b : sign.Batch}
theorem req_true (a : Abort) : moulin_majority.require true a = ok (.Ok ()) := rfl
theorem req_false (a : Abort) : moulin_majority.require false a = ok (.Err a) := rfl
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
theorem try_err {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
theorem try_back (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem Asked.nodup (h : Asked ts) : ts.Nodup := h.rises.imp ne_of_lt
theorem Asked.le (h : Asked ts) : ts.length ≤ 32 := by
  simpa using (List.subperm_of_subset h.nodup fun τ hτ => List.mem_range.2 (h.low τ hτ)).length_le
theorem Asked.pos (h : Asked ts) : ts.length ≠ 0 := by simpa using h.ne
theorem Loaded.plain (h : Loaded role b H0 keep p) : H0.l.task.slots = 0 ∧ H0.l.task.receivers = ∅ ∧ H0.l.task.attempts ≤ 32 ∧ H0.l.task.attempts ≠ 0 ∧
    ¬ (H0.l.task matches .keygen _) := by
  have ok := h.ch.group.sound.task
  obtain ⟨S, K, T, e⟩ := h.task
  change H0.l.task.Ok at ok
  rw [e] at ok ⊢
  have : 4 ≤ K := ok.2.2.2.1
  exact ⟨rfl, rfl, ok.2.2.2.2.1, show K ≠ 0 by omega, by simp⟩
theorem Loaded.old (h : Loaded role b H0 keep p) : H0.l.party ∈ H0.l.task.parties := by
  have := mem_partiesOf.1 h.ch.member
  change H0.l.party ∈ H0.l.task.parties ∨ H0.l.party ∈ H0.l.task.receivers at this
  rw [h.plain.2.1] at this; simpa using this
theorem Loaded.of_eq {p'} (h : Loaded role b H0 keep p') (e1 : p'.key = p.key) (e2 : p'.A = p.A) (e3 : p'.maskedKey = p.maskedKey) :
    Loaded role b H0 keep p :=
  ⟨h.ch, e1 ▸ h.task, h.past, h.keyed, e1 ▸ e2 ▸ h.key, e2 ▸ h.table, h.params, e3 ▸ h.difference, h.gram, h.s1⟩
theorem InPhase.fields (h : InPhase H0 ts r H) (ha : Asked ts) :
    H.l.fields = (onlineRounds H0.l.task ts.length H.l.live H.l.taken).getD r [] := by
  rw [Link.fields, if_neg (h.attempts ▸ ha.pos), h.long, h.t, h.attempts, h.n, h.start, Nat.add_sub_cancel_left]; rfl
theorem InPhase.sending (h : InPhase H0 ts r H) (y e a s step) : InPhase H0 ts r (H.sending y e a s step) :=
  ⟨h.t, h.party, h.rid, h.keys, h.start, h.n, h.attempts, by
    show (H.staged step).l.live ≤ 32
    cases step <;> first | exact h.live | exact List.countP_le_length.trans (by simp), by cases step <;> exact h.long⟩
theorem InPhase.afterAt (h : InPhase H0 ts r H) (hn : 3 ≤ H0.l.n) (o x common) : InPhase H0 ts (r + 1) (H.afterAt X o x common) := by
  have n0 : ¬ H.l.n = 0 := by rw [h.n]; omega
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg n0, Here.linkAt, Here.ridAt]
  exacts [h.t, h.party, h.rid, h.keys, h.start, by rw [h.n]; omega, h.attempts, h.live, h.long]
theorem afterAt_parts (hn : H.l.n ≠ 0) (o x common) : let H' := H.afterAt X o x common
    H'.l.live = H.l.live ∧ H'.past.head? = some (H.landingAt X x common).r ∧
      H'.l.taken = (fit G.point H.l.task.parties H.l.task.f (H.landingAt X x common).r.list).elim 0 fun c =>
        (List.range H.l.live).countP fun n => (c 0 n).1 = 1 := by
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg hn, Here.linkAt]
  rfl
theorem InPhase.belongs {s : sign.Signing} {e k} (h : InPhase H0 ts r H) (hn : 3 ≤ H0.l.n) (hc : ChannelIs role e k s.ch H) :
    Belongs role H0 s := ⟨(hc.session (by rw [h.n]; omega)).trans h.rid, by rw [hc.me, h.t, h.party]⟩
theorem InPhase.round {c : channel.Channel} {e} (h : InPhase H0 ts r H) (hc : ChannelIs role e 0 c H) : c.round.val = r + 1 := by
  have := hc.round; rw [h.n, h.start] at this; omega
/-- The fields of a phase meet what the lemmas on the wire ask. -/
theorem InPhase.ok (h : InPhase H0 ts r H) (hb : Loaded role b H0 keep p) (ha : Asked ts) (ht : r = 5 → H.l.taken ≤ 32) : RoundOk H.l := by
  have s : Sound H.l.task := h.t ▸ hb.ch.group.sound
  have := ha.le; have := h.live; have := h.attempts
  have one (l : Link G) (e : l.task = H.l.task) (e' : l.attempts = H.l.attempts) (e'' : l.live = H.l.live) (u : l.taken ≤ 32) (v : l.fast = false) : RoundOk l :=
    roundOk_online (e ▸ s) (by rw [e, h.t]; exact hb.plain.2.1) (by rw [e, h.t]; exact hb.plain.1) (by rw [e', h.attempts]; exact ha.pos)
      v ⟨by omega, by omega, by omega⟩
  by_cases c : r = 5
  · exact one _ rfl rfl rfl (ht c) h.long
  · have u := one { H.l with taken := 0 } rfl rfl rfl (by simp) h.long
    have e : ({ H.l with taken := 0 } : Link G).fields = H.l.fields := by
      have h' : InPhase H0 ts r { H with l := { H.l with taken := 0 } } := ⟨h.t, h.party, h.rid, h.keys, h.start, h.n, h.attempts, h.live, h.long⟩
      rw [h.fields ha]; refine (h'.fields ha).trans ?_
      match r, c with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      | r + 6, _ => rfl
    exact ⟨⟨s, e ▸ u.few, e ▸ u.senders, e ▸ u.targets, e ▸ u.small⟩, e ▸ u.nodup, e ▸ u.once, e ▸ u.spread, e ▸ u.sums, e ▸ u.rounds⟩
theorem Loaded.holders (h : Loaded role b H0 keep p) : H0.l.task.holders.sort (· ≤ ·) = H0.l.task.partyList := by
  obtain ⟨S, K, T, e⟩ := h.task
  rw [e]; rfl
/-- A message of the phase whose echo comes from all parties of the set. -/
theorem InPhase.flies (h : InPhase H0 ts r H) (hb : Loaded role b H0 keep p) (ha : Asked ts) (ht : r = 5 → H.l.taken ≤ 32)
    (he : r = 5 ∨ H.echo = H0.l.task.parties) (hs : role = .live → ∀ w x, .batched w x ∈ H.l.fields → ∀ j ∈ H.l.task.parties,
      H.l.last.entry j = codeword H.l.task.f (cut (span x) H.l.last.toCoordinator) (G.point j)) : Flies role H := by
  refine ⟨h.ok hb ha ht, fun u _ => ⟨by have := hb.past; rw [h.n]; omega, ?_⟩, fun f hf tg j hj => ?_, hs⟩
  · rw [Here.Keyed, h.t, h.party, h.keys]; exact hb.keyed u
  · rw [h.fields ha] at hf
    rw [h.t] at hj
    match r, he with
    | 0, he | 1, he | 2, he | 3, he | 4, he =>
      obtain rfl := List.mem_singleton.1 hf
      rw [he.resolve_left (by decide)]
      exact mem_olds.1 (List.mem_of_mem_filter hj)
    | 5, _ => obtain rfl := List.mem_singleton.1 hf; cases tg
    | r + 6, _ => cases hf
end Refine.Helped.Sign

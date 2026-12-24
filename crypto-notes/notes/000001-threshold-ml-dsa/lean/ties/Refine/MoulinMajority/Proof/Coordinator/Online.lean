import Refine.MoulinMajority.Proof.Channel.Take
import Refine.MoulinMajority.Proof.Coordinator.Short
import Refine.MoulinMajority.Proof.Coordinator.Turn
import Refine.MoulinMajority.Proof.Sign.Round
open Common Refine.Moulin.Plan MoulinMajority MoulinMajority.ByteBlame
/-! # The coordinator's online phases -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Moulin.Sign
variable {G : Setup} (X : Tables)

/-- The coordinator's ready batch: the follower's, with the public parts pub, on a task whose parties were S. -/
def CoordinatorReady (S : List (Party G)) (b : sign.Batch) (l : Link G) (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) : Prop :=
  ∃ H keep, Sign.ReadyAs .follower (fun τ => nth (pub τ)) b H keep p ∧ Alike l H.l ∧ p.A = X.ora (.a p.key.rho) ∧
    (∀ j ∈ S, j ∈ G.members l.task.committee) ∧ S.Nodup ∧ S ≠ []
section
variable (S : List (Party G)) (pub : ℕ → ℕ → Fq) (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)
/-- The field of round r + 1 of a phase, and the form of its values. -/
def formAt (t : MoulinMajority.Task G) (n live taken : ℕ) : ℕ → Form
  | 0 => [] | 1 => [(true, 1536 * n)] | 2 => [(true, t.groups (1536 * n))] | 3 | 4 => [(false, live)] | _ => [(true, 1280 * taken)]
/-- The coordinator s waits in round r + 1 on the link l, after the step c, and its follower waits in the state H. -/
structure Waiting (r : ℕ) (wt : ℕ → Option Digits) (H : Here G) (s : coordinator.Online) (c : Outgoing G OutputShares) (l : Link G) (due : Option Vals)
    (seen : Seen) : Prop extends Waiting' X .follower mu s.follower H where
  (asked : Sign.Asked ts) (phase : InPhase H0 ts r H) (t : l.task = H0.l.task) (party : l.party = H0.l.party) (n : l.n = H0.l.n + r) (start : l.start = H0.l.n)
  (attempts : l.attempts = ts.length) (live : 3 ≤ r → l.live = H.l.live) (taken : r = 5 → l.taken = H.l.taken ∧ l.taken ≤ 32)
  (set : SetIs s.set.deref H0.l.task S) (echo : c.echo = if r = 5 then ∅ else H0.l.task.parties) (spread : c.spread = decide (r = 1))
  (lists : c.lists = decide (r ≠ 0 ∧ r ≠ 5)) (due : DueIs l.task (formAt l.task l.attempts l.live l.taken r) (bytes s.due.val) due)
  (seen : 3 ≤ r → seen.digits = wt ∧ seen.picks = picked X H0 p mu wt)
/-- Where the coordinator stands in a phase, but for its mark of the end. -/
def Core (s : coordinator.Online) : Phase G → Prop
  | .ended => True
  | .waits c k l due seen accept => ∃ r wt H, Waiting X S H0 p ts mu r wt H s c l due seen ∧
    ((∃ k', SignAt X .follower pub H0 keep p ts mu r wt s.follower H k' ∧ k = fun a b => failing (k' a b)) ∨
      r = 5 ∧ Final X .follower pub H0 keep p ts mu wt (takenOf (liveOf ts (picked X H0 p mu wt)) accept) s.follower H)
def Stands (s : coordinator.Online) (x : Phase G) : Prop := Core X S pub H0 keep p ts mu s x ∧ s.ended = (x matches .ended)
variable {X S pub H0 keep p ts mu} {r : ℕ} {wt H s c l due seen} {b : sign.Batch}
theorem Waiting.near (h : Waiting X S H0 p ts mu r wt H s c l due seen) (r5 : r ≤ 5) : Near l H.l := by
  refine ⟨h.t.trans h.phase.t.symm, h.party.trans h.phase.party.symm, h.n.trans h.phase.n.symm, h.start.trans h.phase.start.symm,
    h.attempts.trans h.phase.attempts.symm, ?_⟩
  rw [h.phase.fields h.asked, Link.fields, if_neg (h.attempts ▸ h.asked.pos), h.t, h.attempts, h.n, h.start, Nat.add_sub_cancel_left]
  interval_cases r
  exacts [rfl, rfl, rfl, by rw [h.live le_rfl]; rfl, by rw [h.live (by omega)]; rfl, by rw [(h.taken rfl).1]; rfl]
theorem Waiting.front (h : Waiting X S H0 p ts mu r wt H s c l due seen) (hb : Loaded .follower b H0 keep p) (r5 : r ≤ 5) :
    ∃ f, Front s S l f (formAt l.task l.attempts l.live l.taken r) c due H.l.picks ∧ Short l ∧ (routeOf f = .Tell ↔ r = 5) ∧
      (r ≠ 1 → ∀ z, keptOf l.task f z = []) ∧ (r = 1 → f = .batched "w" (true, 1536 * l.attempts)) ∧ (r ≠ 1 → r ≠ 5 → isListed f) := by
  have N := h.near r5
  have e : l.fields = (onlineRounds l.task l.attempts l.live l.taken).getD r [] := by
    rw [Link.fields, if_neg (h.attempts ▸ h.asked.pos), h.n, h.start, Nat.add_sub_cancel_left]
  have ne : H0.l.task.parties ≠ ∅ := ne_empty_of_mem hb.old
  have := h.asked.le; have := h.attempts; have := groups_le l.task (1536 * l.attempts); have := h.phase.live
  have one {f} (u : Single l f (formAt l.task l.attempts l.live l.taken r) c) : Front s S l f (formAt l.task l.attempts l.live l.taken r) c due H.l.picks :=
    ⟨N.ok h.flies.ok, u, N.t ▸ h.ch.group, by
      have := h.waits.1.fields
      unfold FieldsAre at this ⊢
      exact (show ({ l with picks := H.l.picks } : Link G).fields = _ from N.fields) ▸ this.imp fun _ _ a => a.congr N.t rfl (.inl N.n),
      h.t ▸ h.set, h.due⟩
  have h1 := h.echo; have h2 := h.spread; have h3 := h.lists; have h4 := h.live; have h5 := h.taken
  interval_cases r <;> refine ⟨_, one ⟨e, rfl, rfl, fun j => by simp [valueForm, Field.entry, formAt], by simp [formAt], ?_, by simp [formAt, h1, h3],
    by simp [h1, h2, ne]⟩, short_of (N.ok h.flies.ok) (by rw [e]; simp [onlineRounds, weightOf, bulk] <;> omega), by simp [routeOf], by first | exact fun _ _ => rfl | exact fun c => absurd rfl c, by simp, by simp [isListed]⟩ <;>
    simp only [formAt, List.forall_mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true] <;> omega
theorem holds_lt {s H k} (h : Sign.Holds X .follower pub H0 keep p ts mu wt s H r k) : r ≤ 4 := by cases h <;> omega
theorem holds_blind {s H k} (h : Sign.Holds X .follower pub H0 keep p ts mu wt s H r k) (a a' v) : k a v = k a' v := by cases h <;> rfl
theorem holds_plain {s H k} (h : Sign.Holds X .follower pub H0 keep p ts mu wt s H r k) (e : r ≠ 1) : H.spread = false := by
  cases h <;> first | assumption | exact absurd rfl e
theorem holds_busy {s H k} (h : Sign.Holds X .follower pub H0 keep p ts mu wt s H r k) (ha : Sign.Asked ts) : s.live.val ≠ [] := by
  have busy {l} (a : LiveIs .follower keep pub (imageIn p ts) s.live.val l) (e : l ≠ []) : s.live.val ≠ [] :=
    fun c => e (List.length_eq_zero_iff.1 (a.length_eq.symm.trans (congrArg _ c)))
  cases h <;> first | exact busy ‹_› ha.ne | exact busy ‹_› ‹_›
theorem last_iff (h : InPhase H0 ts r H) (hb : Loaded .follower b H0 keep p) (ha : Sign.Asked ts) (r5 : r ≤ 5) : H.IsLast ↔ r = 5 := by
  have e := h.fields ha
  interval_cases r <;> simp [Here.IsLast, e, onlineRounds, h.party, h.attempts, ha.ne, mem_olds.2 hb.old]
theorem goes_send {taken H1 m k e} (g : Goes X .follower pub H0 keep p ts mu r wt taken H1 (.send m k) e) (hb : Loaded .follower b H0 keep p)
    (ha : Sign.Asked ts) (ph : InPhase H0 ts r H1) (r5 : r ≤ 5) (busy : r = 5 → taken ≠ []) :
    let H2 := H1.sending (m.body keep) m.echo m.lists m.spread m.step
    (∃ u, e.1 = .Ok u) ∧ e.2.live.val ≠ [] ∧ Waiting' X .follower mu e.2 H2 ∧
      (SignAt X .follower pub H0 keep p ts mu r wt e.2 H2 k ∨ r = 5 ∧ Final X .follower pub H0 keep p ts mu wt taken e.2 H2) := by
  obtain ⟨v, -, -, g⟩ := g
  split_ifs at g with c
  · have r5 := (last_iff (ph.sending ..) hb ha r5).1 c
    have u := g.2.2
    rw [if_pos rfl] at u
    exact ⟨⟨_, g.1⟩, fun c => busy r5 (List.length_eq_zero_iff.1 (u.2.2.2.1.length_eq.symm.trans (congrArg _ c))), u.1, .inr ⟨r5, g.2⟩⟩
  · exact ⟨⟨_, g.1⟩, holds_busy g.2.holds ha, g.2.toWaiting', .inl g.2⟩
theorem lively_parts (l : Link G) (m : Outgoing G OutputShares) : let l' := lively l m
    l'.task = l.task ∧ l'.party = l.party ∧ l'.n = l.n ∧ l'.start = l.start ∧ l'.attempts = l.attempts ∧ l'.taken = l.taken := by
  unfold lively; split <;> simp
/-- A round before the last gives the reply, and the follower takes it. -/
theorem next_round {k f w a} (h : Waiting X S H0 p ts mu r wt H s c l due seen) (hb : Loaded .follower b H0 keep p)
    (hs : SignAt X .follower pub H0 keep p ts mu r wt s.follower H k)
    (hf : Front s S l f (formAt l.task l.attempts l.live l.taken r) c due H.l.picks) (sh : Short l) (h1 : r ≠ 1 → ∀ z, keptOf l.task f z = [])
    (h2 : r = 1 → f = .batched "w" (true, 1536 * l.attempts)) (h3 : r ≠ 1 → isListed f) {c₀ : wire.Field} (hc : c₀.route ≠ .Tell)
    {fields : alloc.vec.Vec wire.Field} (ef : fields.val = s.follower.ch.fields.val) {cuts : alloc.vec.Vec wire.Cut}
    (hm : CutsAre l cuts.val (cutAll l w)) (values) {kept : alloc.vec.Vec U8}
    (ea : fit G.point l.task.parties l.task.f (fun j => MoulinMajority.unpack (formAt l.task l.attempts l.live l.taken r) (entryOf (cutAll l w j) 0)) = some a)
    (ca : cut (Form.span (formAt l.task l.attempts l.live l.taken r)) (a 0) = a 0) (hk : bytes kept.val = keptOf l.task f (a 0)) :
    rest (X := X.ext) s b c₀ fields cuts values kept ⦃ e =>
      let z := if c.lists ∨ c.echo = ∅ then a 0 else 0; let v := ByteBlame.formReply l (cutAll l w) []; let y := tookAt X l v
      let l' := { y.1 with taken := (List.range l.live).countP fun n => (z n).1 = 1 }
      match settled X l' (failing (k y.2.1 (if c.spread then fun j => codeword l.task.f
          (MoulinMajority.unpack (formAt l.task l.attempts l.live l.taken r) (entryOf (cutAll l w j) 0)) (G.point l.party) else y.2.1.list))) seen with
      | (.send c' k', seen) => Replies (Core X S pub H0 keep p ts mu) l.task v (.waits c' k' (lively l' c') (if c.spread then z else none) seen z) e
      | _ => ∃ none' out, e.1 = .Ok (.Done none' out) ∧ none'.val = [] ∧ ReplyIs l.task out v ⦄ := by
  have r4 := holds_lt hs.holds; have N := h.near (by omega); have past := hb.past; have one := hf.single
  have h0 : l.fields[0]? = some f := by rw [one.fields]; rfl
  have nw : ∀ f' ∈ l.fields, routeOf f' ≠ .Word ∧ ∀ e, f' ≠ .packed e := by
    have := one.valued; rw [one.fields, List.forall_mem_singleton]; cases f <;> simp_all [isValued, routeOf]
  have wf : WordFits l [] := fun f' a e => absurd e (nw f' a).1
  have pt : ∀ j ∈ partyList l.task, Parted l j (cutAll l w j) := fun j hj => (hm.at hj).2.1
  obtain ⟨hx, lc, -⟩ := formed_cuts hf.ok sh pt wf 0 l.party
  have fe := formedAll_eq (m := cutAll l w) one.caps [] 0
  rw [fe] at hx lc
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hx
  replace hx : l.cut (ByteBlame.formReply l (cutAll l w) []).common ((ByteBlame.formReply l (cutAll l w) []).own l.party) = some x := hx
  have lists (u : r ≠ 1) : fit G.point H0.l.task.parties H0.l.task.f (tookAt X l (ByteBlame.formReply l (cutAll l w) [])).2.1.list = some a := by
    rw [← h.t, ← ea]
    refine fit_same fun j hj => ?_
    have hj := one.senders ▸ mem_olds.2 hj
    simp only [tookAt, hx, Option.getD_some]
    refine (list_eq hf.ok hx (by rfl) _ _ _ (List.mem_of_getElem? h0) (h3 u) hj).trans ?_
    rw [formed_bytes hf.ok pt wf (fe ▸ hx) h0 (h3 u) hj, ← one.form j]
    have := h3 u; have := one.valued
    cases f <;> first | rfl | simp_all [isListed]
  have land : (H.landingAt X x (ByteBlame.formReply l (cutAll l w) []).common).r.list = (tookAt X l (ByteBlame.formReply l (cutAll l w) [])).2.1.list := by
    simp only [tookAt, hx, Option.getD_some, Here.landingAt, Link.common, Here.linkAt, N.t]
  unfold rest
  rw [route_eq, bind_tc_ok, if_neg (by simpa using hc)]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (reply_spec (l := { l with picks := H.l.picks }) (m := cutAll l w) (word := []) (given := 0)
    (Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hf.ok) (by rw [deref_val, ef]; exact hf.fields) hf.group (by rw [deref_val]; exact hm)
    (fun ⟨f', a, e⟩ => absurd e (nw f' a).1) fun e a => absurd rfl ((nw _ a).2 e)) fun out ho => ?_
  replace ho : ReplyIs l.task out (ByteBlame.formReply l (cutAll l w) []) := fe ▸ ho
  generalize ByteBlame.formReply l (cutAll l w) [] = v at *
  refine spec_bind (shared_spec out (by rwa [← bytes_length, ho.1]) hf.ok.sound.max) fun y hy => ?_
  have n0 : H.l.n ≠ 0 := by rw [h.phase.n]; omega
  obtain ⟨⟨d, ch⟩, et, tk, cl, -⟩ := spec_imp_exists (h.ch.take_spec h.flies h.waits n0 y.deref)
  rw [deref_val, hy, ho.1] at tk
  rw [N.cut] at hx
  simp only [Takes, ((cut_isSome ..).1 (Option.isSome_iff_exists.2 ⟨x, hx⟩)).1, true_and, if_true] at tk
  obtain ⟨d, rfl, tk⟩ := tk
  have took : Took X .follower s.follower H y.deref ⟨0, 0, 0⟩ x v.common d ch := ⟨et, (tk _ _ hx).1, (tk _ _ hx).2.afterAt n0 _, cl⟩
  set lst := if c.spread then fun j => codeword l.task.f (MoulinMajority.unpack (formAt l.task l.attempts l.live l.taken r) (entryOf (cutAll l w j) 0)) (G.point l.party)
    else (tookAt X l v).2.1.list with el
  refine spec_bind (round_took hs hb took (l := lst) ?_) ?_
  · rw [el, h.spread]
    split
    · rw [if_pos (by simp [‹_ ∧ _›.2]), ← h.t]; exact fit_symbols ea _
    · rename_i u
      replace u : r ≠ 1 := fun c => u ⟨rfl, c⟩
      rw [if_neg (by simpa using u), ← land]; simp only [Here.landingAt, holds_plain hs.holds u]; rfl
  rintro ⟨e, s'⟩ g
  rw [holds_blind hs.holds _ (tookAt X l v).2.1] at g
  have ph := h.phase.afterAt (X := X) past ⟨0, 0, 0⟩ x v.common
  obtain ⟨a1, -, a3⟩ := afterAt_parts (X := X) n0 ⟨0, 0, 0⟩ x v.common
  have flies {m k' wt' taken seen' z due'} {l' : Link G} (g : Goes X .follower pub H0 keep p ts mu (r + 1) wt' taken (H.afterAt X ⟨0, 0, 0⟩ x v.common)
      (.send m k') (e, s')) (busy : r + 1 = 5 → taken ≠ [] ∧ taken = takenOf (liveOf ts (picked X H0 p mu wt')) z)
      (e1 : l'.task = l.task ∧ l'.party = l.party ∧ l'.n = l.n + 1 ∧ l'.start = l.start ∧ l'.attempts = l.attempts)
      (e2 : let H2 := (H.afterAt X ⟨0, 0, 0⟩ x v.common).sending (m.body keep) m.echo m.lists m.spread m.step
        (3 ≤ r + 1 → (lively l' m).live = H2.l.live) ∧ (r + 1 = 5 → l'.taken = H2.l.taken ∧ l'.taken ≤ 32))
      (e3 : (m.echo = if r + 1 = 5 then ∅ else H0.l.task.parties) ∧ m.spread = decide (r + 1 = 1) ∧ m.lists = decide (r + 1 ≠ 0 ∧ r + 1 ≠ 5))
      (e4 : ∀ live taken, DueIs l.task (formAt l.task l.attempts live taken (r + 1)) (bytes kept.val) due')
      (e5 : 3 ≤ r + 1 → seen'.digits = wt' ∧ seen'.picks = picked X H0 p mu wt') :
      (match e with
        | .Ok _ => do
          let n ← coordinator.Online.live { s with follower := s', due := kept }
          if n = 0#usize then ok (.Ok (.Done (alloc.vec.Vec.new _) out), { s with follower := s', due := kept })
          else ok (.Ok (.Reply out), { s with follower := s', due := kept })
        | .Err a => ok (.Err (.Abort a), { s with follower := s', due := kept }) :
          Result (Turned coordinator.Online (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃
        Replies (Core X S pub H0 keep p ts mu) l.task v (.waits m (fun a b => failing (k' a b)) (lively l' m) due' seen' z) ⦄ := by
    obtain ⟨⟨u, rfl⟩, g1, g2, g3⟩ := goes_send g hb h.asked ph (by omega) fun c => (busy c).1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := lively_parts l' m
    simp only [coordinator.Online.live, sign.Signing.impl.live, bind_tc_ok]
    rw [if_neg fun c => g1 (List.length_eq_zero_iff.1 (by simpa using congrArg (·.val) c))]
    refine (spec_ok _).2 ⟨out, rfl, ho, r + 1, wt', _, ⟨g2, h.asked, ph.sending .., by rw [b1, e1.1, h.t], by rw [b2, e1.2.1, h.party],
      by rw [b3, e1.2.2.1, h.n]; rfl, by rw [b4, e1.2.2.2.1, h.start], by rw [b5, e1.2.2.2.2, h.attempts], e2.1, b6 ▸ e2.2, h.set, e3.1, e3.2.1, e3.2.2,
      by rw [b1, b5, e1.1, e1.2.2.2.2]; exact e4 _ _, e5⟩, ?_⟩
    rcases g3 with a | a
    exacts [.inl ⟨_, a, rfl⟩, .inr ⟨a.1, (busy a.1).2 ▸ a.2⟩]
  have ends {wt' taken} (g : Goes X .follower pub H0 keep p ts mu (r + 1) wt' taken (H.afterAt X ⟨0, 0, 0⟩ x v.common) (.done false) (e, s')) :
      (match e with
        | .Ok _ => do
          let n ← coordinator.Online.live { s with follower := s', due := kept }
          if n = 0#usize then ok (.Ok (.Done (alloc.vec.Vec.new _) out), { s with follower := s', due := kept })
          else ok (.Ok (.Reply out), { s with follower := s', due := kept })
        | .Err a => ok (.Err (.Abort a), { s with follower := s', due := kept }) :
          Result (Turned coordinator.Online (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃
        e => ∃ none' out, e.1 = .Ok (.Done none' out) ∧ none'.val = [] ∧ ReplyIs l.task out v ⦄ := by
    obtain ⟨-, ⟨u, rfl, -⟩, -, -, g⟩ := g
    simp only [coordinator.Online.live, sign.Signing.impl.live, bind_tc_ok]
    rw [if_pos (UScalar.eq_of_val_eq (by simpa using g))]
    exact (spec_ok _).2 ⟨_, _, rfl, rfl, ho⟩
  have old := hb.old; have e1 := h.echo; have e2 := h.spread; have e3 := h.lists; have ne : H0.l.task.parties ≠ ∅ := ne_empty_of_mem old
  have hh := hs.holds
  simp only [uncurry_apply_pair]
  cases hh with
  | one =>
    simp only [e2, e3, after1, failing, PartySteps.bind, settled, answered] at g ⊢
    exact flies g (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp) ⟨rfl, rfl, rfl⟩ (fun _ _ => by simpa [DueIs, h1] using hk) (by simp)
  | two =>
    obtain ⟨o, eo⟩ := Option.isSome_iff_exists.1 (show (fit G.point H0.l.task.parties H0.l.task.f lst).isSome by
      rw [el, e2, ← h.t]; exact fit_symbols ea _)
    simp only [e2, e3, after2, eo, Option.elim, failing, PartySteps.bind, settled, answered] at g ⊢
    refine flies g (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp) ⟨rfl, rfl, by simp [Sign.listSent, old]⟩ (fun _ _ => ?_) (by simp)
    have gb := (groups_bounds l.task (1536 * l.attempts)).2; have := h.attempts; have := h.asked.pos
    replace ca : cut (0, 1536 * l.attempts) (a 0) = a 0 := ca
    refine ⟨_, rfl, fun c => ?_, by rw [hk, h2 rfl]; simp [keptOf], fun e => ?_⟩
    · rw [show l.task.groups (1536 * l.attempts) = 0 from c] at gb; omega
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, Nat.reduceEqDiff, and_self, decide_true, true_or, if_true]
      rw [← ca]; exact (symbols_cut ..).symm
  | three =>
    have ea' : fit G.point H0.l.task.parties H0.l.task.f lst = some a := by rw [el, e2]; exact lists (by decide)
    simp only [e2, e3, after3, ea', Option.elim, failing, PartySteps.bind, settled, answered, answer_picks, digitsAfter, if_true, fourth] at g ⊢
    by_cases u : liveOf ts (pickAt X H0.l.task.row p.A mu (digitsOf H0.l.task p ts a)) = []
    · rw [if_pos u] at g ⊢; exact ends g
    · rw [if_neg u] at g ⊢
      exact flies g (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨fun _ => rfl, by simp⟩ ⟨rfl, rfl, by simp [Sign.listSent, old]⟩
        (fun _ _ => by simpa [DueIs, h1] using hk) fun _ => ⟨rfl, rfl⟩
  | four el' =>
    have ea' : fit G.point H0.l.task.parties H0.l.task.f lst = some a := by rw [el, e2]; exact lists (by decide)
    simp only [e2, e3, after4, ea', Option.elim, failing, PartySteps.bind, settled, answered] at g ⊢
    exact flies g (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨fun _ => (h.live le_rfl).trans a1.symm, by simp⟩ ⟨rfl, rfl, by simp [Sign.listSent, old]⟩
      (fun _ _ => by simpa [DueIs, h1] using hk) fun _ => h.seen le_rfl
  | five el' =>
    subst el'
    have ea' : fit G.point H0.l.task.parties H0.l.task.f lst = some a := by rw [el, e2]; exact lists (by decide)
    simp only [e2, e3, after5, ea', Option.elim, failing, takenAfter] at g ⊢
    by_cases u : takenOf (liveOf ts (picked X H0 p mu wt)) (a 0) = []
    · rw [if_pos u] at g ⊢; exact ends g
    · rw [if_neg u] at g ⊢
      have lv := h.live (by omega); have := h.phase.live
      refine flies g (fun _ => ⟨u, by simp [digitsAfter]⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨fun _ => lv.trans a1.symm, fun _ => ⟨?_, ?_⟩⟩
        ⟨rfl, rfl, rfl⟩ (fun _ _ => by simpa [DueIs, h1] using hk) fun _ => h.seen (by omega)
      · refine .symm (a3.trans ?_)
        rw [land, h.phase.t, lists (by decide), lv]; rfl
      · exact List.countP_le_length.trans (by simp; omega)
/-- The last round gives the signatures. -/
theorem last_round {m accept} {pub : ℕ → Vec 5 Fq} (h : Waiting X S H0 p ts (muAt X p m) 5 wt H s c l due seen) (hb : Loaded .follower b H0 keep p)
    (hf : Final X .follower (fun τ => nth (pub τ)) H0 keep p ts (muAt X p m) wt (takenOf (liveOf ts (picked X H0 p (muAt X p m) wt)) accept) s.follower H)
    {c₀ : wire.Field} (hc : c₀.route = .Tell) (fields cuts) {values kept : alloc.vec.Vec U8} {z : Vals}
    (hv : bytes values.val = MoulinMajority.pack (formAt l.task l.attempts l.live l.taken 5) z) (hz : cut (Form.span (formAt l.task l.attempts l.live l.taken 5)) z = z) :
    rest (X := X.ext) s b c₀ fields cuts values kept ⦃ e => ∃ v out, e.1 = .Ok (.Done v out) ∧
      owned v.val = signatures (G := G) X p pub ts m seen accept z ∧ out.common.val = [] ∧ out.private.val = [] ⦄ := by
  obtain ⟨-, hf⟩ := hf
  rw [if_pos rfl] at hf
  obtain ⟨-, h32, e, hl, hp⟩ := hf
  have tk : l.taken = (takenOf (liveOf ts (picked X H0 p (muAt X p m) wt)) accept).length := by
    rw [h.phase.fields h.asked] at e
    have := (h.taken rfl).1
    simp only [onlineRounds, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, Field.toCoordinator.injEq, Prod.mk.injEq] at e; omega
  have mx := hb.ch.group.sound.max
  have lv : values.val.length = Form.size [(true, 1280 * l.taken)] := by rw [← bytes_length, hv, Byte.pack_length]; rfl
  have sz := size_le_six [(true, 1280 * l.taken)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sz
  unfold rest
  rw [route_eq, bind_tc_ok, if_pos (by simp [hc]), close_eq, bind_tc_ok]
  refine spec_bind (side_q.read_spec values.deref (by rwa [deref_val]) (by rw [deref_val]; omega)) fun v hv' => ?_
  rw [deref_val, hv, show formAt l.task l.attempts l.live l.taken 5 = [(true, 1280 * l.taken)] from rfl, Byte.unpack_pack] at hv'
  rw [show cut (Form.span [(true, 1280 * l.taken)]) z = z from hz, tk] at hv'
  refine spec_bind (signatures_spec (X := X.ext) hb (s := { s.follower with ch := _ }) hl hp h32 (opened := v.deref)
    (by rw [deref_val]; exact holdsQ_tab.1 (holdsIn_q.1 hv'))) fun u hu => ?_
  simp only [wire.Reply.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine (spec_ok _).2 ⟨_, _, rfl, ?_, rfl, rfl⟩
  obtain ⟨s1, s2⟩ := h.seen (by omega)
  rw [signatures_eq X p pub ts m (fun τ y e => pickAt_ball X (s2 ▸ e)), s1, s2]
  exact hu.trans (by rw [h.digest]; rfl)
/-- A turn is a round of the statement, but for the mark of the end. -/
theorem turn_spec {at' ρ} (R : Committee G ρ #(G.members ρ) (G.threshold ρ) at') (hρ : H0.l.task.committee = ρ) {m accept k ms w} {pub : ℕ → Vec 5 Fq}
    (h : Core X S (fun τ => nth (pub τ)) H0 keep p ts (muAt X p m) s (.waits c k l due seen accept)) (hb : Loaded .follower b H0 keep p)
    (hw : Hears H0.l.task ms w) : coordinator.Online.turn (X := X.ext) s b ms ⦃ e =>
      PhaseRound X at' (Core X S (fun τ => nth (pub τ)) H0 keep p ts (muAt X p m)) S p pub ts m w e (.waits c k l due seen accept) ⦄ := by
  obtain ⟨r, wt, H, h, hk⟩ := h
  have r5 : r ≤ 5 := hk.elim (fun ⟨_, a, _⟩ => (holds_lt a.holds).trans (by decide)) fun a => a.1.le
  obtain ⟨f, hf, sh, f1, f2, f3, f4⟩ := h.front hb r5
  refine hf.turn X (h.t ▸ hw) (fun y Y s' hy e => ?_) fun e c₀ fields cuts values kept a hc ef hm names ea hv ca hkept => ?_
  · have u : Finds at' (Core X S (fun τ => nth (pub τ)) H0 keep p ts (muAt X p m)) .ended l.task Y ((.Err (.Found y), s') :
        Turned coordinator.Online (alloc.vec.Vec (alloc.vec.Vec U8))) := ⟨y, rfl, hy at' (by rw [h.t, hρ]; exact R), trivial⟩
    by_cases c' : (formal l w S).Nonempty
    · rw [if_pos c'] at e; simp only [PhaseRound, if_pos c']; exact e ▸ u
    · rw [if_neg c'] at e; simp only [PhaseRound, if_neg c', e]; exact u
  have lr := hf.single.round X due w
  dsimp only at lr
  rw [if_neg fun c => names (let ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ c; ⟨j, (List.mem_filter.1 hj).imp_right of_decide_eq_true⟩), ea] at lr
  simp only [PhaseRound, if_neg e, lr]
  rcases hk with ⟨k', hs, rfl⟩ | ⟨rfl, hs⟩
  · have r4 := holds_lt hs.holds
    have ne : c.echo ≠ ∅ := by rw [h.echo, if_neg (by omega)]; exact ne_empty_of_mem hb.old
    refine spec_mono (next_round h hb hs hf sh f2 f3 (fun u => f4 u (by omega)) (hc.route ▸ fun u => by have := f1.1 u; omega) ef hm values
      ea ca hkept) fun e he => ?_
    rw [if_neg ne]
    dsimp only at he ⊢
    split at he <;> rename_i u
    · simp only [u]; exact he
    · split
      · exact absurd ‹_› (u _ _ _)
      · obtain ⟨_, _, a1, a2, a3⟩ := he; exact ⟨_, _, a1, a2, a3, trivial⟩
  · have ee : c.echo = ∅ := h.echo
    refine spec_mono (last_round h hb hs (hc.route.trans (f1.2 rfl)) fields cuts hv ca) fun e ⟨v, out, a1, a2, a3, a4⟩ => ?_
    simp only [ee, or_true, if_true]
    exact ⟨v, out, a1, a2, a3, a4, trivial⟩
/-- The mark of the end is set just when the turn gave no reply. -/
theorem marked {at' m k accept w} {pub : ℕ → Vec 5 Fq} {At : coordinator.Online → Phase G → Prop} (hA : ∀ s x e, At s x → At { s with ended := e } x)
    {e : Turned coordinator.Online (alloc.vec.Vec (alloc.vec.Vec U8))} (h : PhaseRound X at' At S p pub ts m w e (.waits c k l due seen accept)) :
    PhaseRound X at' (fun s x => At s x ∧ s.ended = (x matches .ended)) S p pub ts m w
      (e.1, { e.2 with ended := !(e.1 matches .Ok (.Reply _)) }) (.waits c k l due seen accept) := by
  obtain ⟨e, s⟩ := e
  unfold PhaseRound at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · obtain ⟨y, rfl, a, u⟩ := h; exact ⟨y, rfl, a, hA _ _ _ u, rfl⟩
  split at h
  · obtain ⟨y, rfl, a, u⟩ := h; exact ⟨y, rfl, a, hA _ _ _ u, rfl⟩
  · obtain ⟨v, out, rfl, a1, a2, a3, u⟩ := h; exact ⟨v, out, rfl, a1, a2, a3, hA _ _ _ u, rfl⟩
  split at h
  · obtain ⟨out, rfl, a, u⟩ := h; exact ⟨out, rfl, a, hA _ _ _ u, rfl⟩
  · obtain ⟨v, out, rfl, a1, a2, u⟩ := h; exact ⟨v, out, rfl, a1, a2, hA _ _ _ u, rfl⟩
theorem core_mark (s x e) (h : Core X S pub H0 keep p ts mu s x) : Core X S pub H0 keep p ts mu { s with ended := e } x := by
  cases x
  · obtain ⟨r, wt, H, h, k⟩ := h; exact ⟨r, wt, H, { h with }, k⟩
  · trivial
/-- A follower's batch serves each state with the same link. -/
theorem loaded_alike {H' keep' p'} (h : Loaded .follower b H' keep' p') (h0 : 3 ≤ H0.l.n) (a : Alike l H0.l) (a' : Alike l H'.l)
    (e1 : p'.key = p.key) (e2 : p'.A = p.A) (e3 : p'.maskedKey = p.maskedKey) : Loaded .follower b H0 keep p := by
  have t : H0.l.task = H'.l.task := a.t.trans a'.t.symm
  have c := h.ch
  exact Loaded.of_eq ⟨⟨t ▸ c.group, by rw [show (rested H0).l.party = _ from a.party.trans a'.party.symm]; exact t ▸ c.member, t ▸ c.me,
    fun _ => (c.session (by have := h.past; show H'.l.n ≠ 0; omega)).trans (a'.rid.trans a.rid.symm),
    fun _ => (c.view (by have := h.past; show H'.l.n ≠ 0; omega)).trans (a'.dg.trans a.dg.symm),
    by have := c.round; have := a.n.trans a'.n.symm; simp only [rested] at *; omega, c.small, c.keys, nofun, fun u => absurd rfl u,
    c.erased, c.tail⟩, t ▸ h.task, h0, nofun, h.key, h.table, t ▸ h.params, h.difference, fun u => absurd rfl u,
    fun u => absurd rfl u⟩ e1 e2 e3
end
theorem counted_same {ns : List ℕ} {v : List U8} (h : ∀ τ ∈ ns, τ < 32) (e : counted ns = counted (nats v)) : ns = nats v := by
  rw [← counted_back ns h, e, counted_nats, List.tail_cons]
  simp [bytes, nats, Function.comp_def]
theorem phases {at' : ℕ → Party G} {ρ : ℕ} (R : Committee G ρ #(G.members ρ) (G.threshold ρ) at') (S : List (Party G)) :
    Phases X at' S fun b l p pub => CoordinatorReady X S b l p pub ∧ l.task.committee = ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro b l p pub ⟨⟨H, keep, h, a, -⟩, -⟩
    exact a.t ▸ left_spec h
  · rintro b l p pub set ts m ⟨⟨H, keep, h, a, hA, hS, nd, ne⟩, hρ⟩ hset hts hm
    have lr := h.toLoaded.rid_length
    have req := request_spec h.toLoaded ts m (by omega) (by omega) (kind := (Std.Array.empty U8).to_slice) rfl
    have short {v : alloc.vec.Vec U8} (e : bytes v.val = encode [H.l.sid, counted (nats ts.val), bytes m.val]) : v.deref.val.length < 2 ^ 60 := by
      rw [deref_val, ← bytes_length, e, counted_nats]; simp [encode_form, le, lr]
      have : (8 * m.val.length).log2 < 64 := lt_of_not_ge fun c => by
        have := (Nat.le_log2 (by rintro e; rw [e] at c; simp at c)).1 c; omega
      have := Nat.log2_le_self (8 * (ts.val.length + 1)); omega
    dsimp only
    split_ifs with c
    · refine ⟨Stands X S (fun τ => nth (pub τ)) H keep p (nats ts.val) (muAt X p (bytes m.val)), ?_, ?_, ?_⟩
      · unfold coordinator.Online.start
        simp only [Std.lift, bind_tc_ok]
        refine spec_bind req fun v ev => spec_bind (sign_spec h v.deref m (short ev) (by omega)) ?_
        rintro ⟨r, b'⟩ u
        rw [if_neg c.1] at u
        replace u := u.1
        have ad : Admits H p (bytes v.deref.val) (bytes m.val) (nats ts.val) := ⟨by rwa [deref_val], c.2⟩
        obtain ⟨s, y, rfl, -, h', hs⟩ := u _ ad
        simp only [uncurry_apply_pair, try_ok, bind_tc_ok, coordinator.Online.on, LawfulMonad.bind_assoc]
        refine spec_bind (to_vec_any _ (fun _ => rfl) set) fun st es => (spec_ok _).2 ⟨_, _, rfl, a.rid ▸ ev, ⟨⟨H, keep, h', a, hA, hS, nd, ne⟩, hρ⟩,
          { echo := l.task.parties }, _, by rw [signing_eq, settled, answer_spend]; rfl, ⟨0, _, _, ⟨hs.toWaiting', hs.asked, hs.phase, a.t.symm, a.party.symm,
            a.n.symm, a.n.symm, rfl, by simp, by simp, ⟨by rw [deref_val, es, hset], a.t ▸ hS, nd, ne, h.toLoaded.plain.2.1⟩, by simp [a.t], rfl, rfl,
            rfl, by simp⟩, .inl ⟨_, hs, by rw [a.t, a.party]⟩⟩, rfl⟩
      · rintro s x b' p' ms w ⟨hx, he⟩ ⟨⟨H', keep', h', a', -⟩, -⟩ e1 e2 e3 hw
        have hb := loaded_alike (keep := keep) h'.toLoaded h.past a a' e1 e2 e3
        unfold coordinator.Online.round
        cases x with
        | ended => rw [if_pos he]; exact (spec_ok _).2 ⟨rfl, trivial, he⟩
        | waits c k l₁ due seen accept =>
          obtain ⟨r, wt, H₁, hw', -⟩ := id hx
          rw [if_neg (by simp [he]), belongs_eq (hw'.phase.belongs h.past hw'.ch) hb, bind_tc_ok, if_pos rfl]
          refine spec_bind (turn_spec R (a.t ▸ hρ) hx hb (a.t ▸ hw)) ?_
          rintro ⟨e, s'⟩ g
          replace g := marked core_mark g
          rcases e with (_ | _) | _ <;> simp only [uncurry_apply_pair, bind_tc_ok] <;> exact (spec_ok _).2 g
      · rintro s x b' l' p' pub' ms ⟨hx, he⟩ ⟨⟨H', keep', h', a', -⟩, -⟩ ne
        unfold coordinator.Online.round
        cases x with
        | ended => rw [if_pos he]; exact (spec_ok _).2 rfl
        | waits c k l₁ due seen accept =>
          obtain ⟨r, wt, H₁, hw', -⟩ := id hx
          have bl := (hw'.phase.belongs h.past hw'.ch).1
          have own := h'.toLoaded.ch.session (by have := h'.toLoaded.past; show H'.l.n ≠ 0; omega)
          have : sign.Signing.belongs s.follower b' = ok false := by
            have : b'.ch.session ≠ s.follower.ch.session := fun c => ne (by rw [← a'.rid, ← a.rid]; exact own.symm.trans (c ▸ bl))
            simp [sign.Signing.belongs, Rust.array_eq, this]
          rw [if_neg (by simp [he]), this, bind_tc_ok, if_neg (by simp)]; exact (spec_ok _).2 rfl
    · unfold coordinator.Online.start
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind req fun v ev => spec_bind (sign_spec h v.deref m (short ev) (by omega)) ?_
      rintro r u
      by_cases x : (bytes m.val).take 1 = [255]
      · rw [if_pos x] at u; subst u
        simp only [uncurry_apply_pair, try_err, try_back, bind_tc_ok]
        exact (spec_ok _).2 rfl
      rw [if_neg x] at u
      obtain rfl := u.2 fun ns ad => c ⟨x, by
        have := Code.encode_inj (Code.short_of_length (ad.1 ▸ by rw [bytes_length]; have := short ev; omega))
          (Code.short_of_length (by rw [← ev, bytes_length, ← deref_val]; have := short ev; omega)) (ad.1.symm.trans (by rw [deref_val, ev]))
        simp only [List.cons.injEq, true_and, and_true] at this
        rw [← counted_same (ad.asked h).low this]; exact ad.2⟩
      simp only [uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · rintro b l p pub set ms w ⟨⟨H, keep, h, a, -, hS, nd, ne⟩, hρ⟩ hset hw
    exact spec_mono (complaints_spec (l := l) (a.t ▸ h.ch.group) ⟨hset, hS, nd, ne, a.t ▸ h.toLoaded.plain.2.1⟩ hw) fun f hf => hf.1 at' (hρ ▸ R)
end Refine.Moulin.Coordinator

import ExactSeeds.Robust.Proof.Check
import ExactSeeds.Robust.Proof.Facts
import ExactSeeds.Robust.Proof.VaultHides
import ExactSeeds.Robust.Proof.Rules
/-! The states before and after the act of sending. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

/-- The memory after party `i` has sent on the view `v`, with the list `tr` of rounds that parties have sent. -/
def spoke (m : X.Mem) (i : X.G.H) (n : ℕ) (v : X.G.Sight) (tr : X.G.H → List X.G.Said) : X.Mem :=
  { m.put v.au i n (if v.Goes X.t then some v else none) with trail := tr }
/-- The public state after the act, with the state `st` of the ideal engine and the tallies `s`. -/
def Pub.after (p : X.Pub) (i : X.G.H) (n : ℕ) (v : X.G.Sight) (tr : X.G.H → List X.G.Said) (st : X.St) (s : X.G.tallies.State) : X.Pub :=
  ⟨spoke p.m i n v tr, p.T, st, fun g j => p.said g j ∨ (g = v.g ∧ j = i), s⟩
/-- The tallies after a commit to the entry `m`, where `t` tells whether it fixes the honest sum. -/
def commitAt (s : X.G.tallies.State) (v : X.G.Sight) (i : X.G.H) (q : X.G.Test) (m : X.G.tallies.Entry) (salt : X.G.Salt) (t : Prop) :
    X.G.tallies.State :=
  RobustTools.Committing.State.put { s with tight := update s.tight v.g t } v.g i ⟨v.frame q, m, salt, none, False, False, False⟩
/-- The public state after the message, with a seat for the commit of the round if it has one. -/
def Pub.sent (p : X.Pub) (i : X.G.H) (n : ℕ) (v : X.G.Sight) : X.Pub :=
  p.after i n v p.m.trail p.st ((v.check X.t).elim p.tally fun q => commitAt p.tally v i q 0 (Classical.arbitrary _) False)
/-- What the act may change in the tallies. -/
structure Seats (p : X.Pub) (i : X.G.H) (v : X.G.Sight) (s : X.G.tallies.State) : Prop where
  freed : s.freed = p.tally.freed
  old : ∀ g j, p.tally.seat g j ≠ none → s.seat g j ≠ none
  new : ∀ g j w, s.seat g j = some w → ¬ w.gone ∧
    ((∃ w₀, p.tally.seat g j = some w₀ ∧ w.frame = w₀.frame ∧ (w.root ≠ none → w₀.root ≠ none ∨ (v.Reveals X.t ∧ g = v.prev ∧ j = i))) ∨
      (g = v.g ∧ j = i ∧ w.root = none ∧ ∃ q, v.check X.t = some q ∧ w.frame = v.frame q))
  mine : v.check X.t ≠ none → s.seat v.g i ≠ none
  tight : ∀ g, p.tally.tight g → s.tight g
  fixed : ∀ g, s.tight g → p.tally.tight g ∨ (g = v.g ∧ v.check X.t ≠ none ∧ ∀ l ∈ (v.O \ X.C).erase i, p.said v.g l)
/-- What ties the log `E` of entries to the tallies `s`. -/
structure Entries (μ : X.G.Streams) (p : X.Pub) (E : X.entering.Log) (s : X.G.tallies.State) : Prop where
  fair : ¬ E.foul
  made : ∀ g j, (E.made g j).map (fun w => (w.1, w.2.2)) = (s.seat g j).map fun w => (w.frame, w.m)
  data : ∀ u q j w, p.Leads u → u.check X.t = some q → E.made u.g j = some w → w.2.1 = X.ownEntry μ p.m p.st u q j
  closed : ∀ b, E.shown b = none
  sound : ∀ u q c, p.Leads u → u.check X.t = some q → s.tight u.g → q.Uses c → (X.vals μ p.m p.st).True q c
/-- The two games as party `i` is about to send on the view `v` in its task `n`. -/
structure Ready (μ : X.G.Streams) (p : X.Pub) (y : X.Party) (L : X.BoxLog) (x : X.G.Log) (W : VaultLog X.G) (i : X.G.H) (n : ℕ)
    (v : X.G.Sight) : Prop where
  order : Order p (some (i, n, v))
  tied : Tied μ p y L x W
  said : ∀ g j, p.said g j ↔ x.sent g j ≠ none
  tally : p.tally = x.tally
/-- The masked places that the message completes. -/
def opens (x : X.G.Log) (v : X.G.Sight) (i : X.G.H) (a : Fin X.G.most) (z : X.G.Spot) : Prop := x.Ends X.t v i a z ∧ X.Masked z
/-- The call to the host of words. -/
def sendCall (μ : X.G.Streams) (m : X.Mem) (st : X.St) (i : X.G.H) (v : X.G.Sight) : X.words.Send :=
  ⟨X.label v, i, X.frame v, fun e => X.own μ m st v i e.1 e.2⟩
/-- The log of words after a call with the uniform values `d`. -/
def wordsAfter (L : X.words.Log) (b : X.words.Send) (d : X.words.Msg) : X.words.Log :=
  ⟨update L.sent b.g (update (L.sent b.g) b.j (some (b.frame, b.t, L.message b d))), L.foul ∨ L.Fouls b⟩
/-- The message in the second game. -/
def boxPacket (μ : X.G.Streams) (m : X.Mem) (st : X.St) (L : X.words.Log) (i : X.G.H) (v : X.G.Sight) (d : X.words.Msg) : X.G.Packet :=
  fun c e => if IsBare e then X.own μ m st v i c e else L.message (sendCall μ m st i v) d ⟨c, e⟩
/-- A packet as a message of the host of words. -/
def flat (d : X.G.Packet) : X.words.Msg := fun e => d e.1 e.2
/-- The values `τ` are the true replies at the places that the message completes. -/
def TrueAt (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (τ : X.G.Msg) : Prop :=
  ∀ (a : Fin X.G.most) z, x.Ends X.t v i a z → τ a z = (X.vals μ p.m p.st).truth v a z
/-- What the looks at the ideal engine change in its state. -/
structure Looked (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (st : X.St) : Prop where
  same : st = { p.st with errors := st.errors, seen := st.seen }
  reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st
  seen : ∀ z ∈ p.st.seen, z ∈ st.seen
  old : ∀ name side, p.st.errors name side ≠ none → st.errors name side = p.st.errors name side
  new : ∀ name side, st.errors name side ≠ none → p.st.errors name side ≠ none ∨
    (x.Last v i ∧ v.step X.t = .shift side ∧ v.Ends X.t ∧ ∃ a, v.Active a ∧ (v.seen a).name = name)
  shift : ∀ r a side, x.Last v i → v.key = .inl r → v.step X.t = .shift side → v.Ends X.t → v.Active a →
    st.errors (v.seen a).name side = some (x.errors v (v.seen a) side) ∧ (r, v.view, a,
      .shifts (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .short (.shift w)))) ∈ st.seen
  mark : ∀ r a side, x.Last v i → v.key = .inl r → v.step X.t = .mark side → v.Active a → (r, v.view, a,
      .marks (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .two (.mark w)))) ∈ st.seen
/-- What the last honest commit makes of the honest sum in the third game. -/
def goalOf (m : X.Mem) (x : X.G.Log) (v : X.G.Sight) (q : X.G.Test) : X.G.tallies.Goal := fun c =>
  if x.Sound q c then some (-∑ l ∈ X.C ∩ v.O, v.entry X.A q l (m.store l) c, ⊥) else none
/-- The entry in the third game, from uniform values, and whether it fixes the honest sum. -/
def entryOf (m : X.Mem) (x : X.G.Log) (v : X.G.Sight) (i : X.G.H) (q : X.G.Test) (e : X.G.tallies.Entry) : X.G.tallies.Entry :=
  (goalOf m x v q).entry (v.frame q).rings (x.tally.Others v.g v.O i) (x.tally.total v.g v.O i) e
def Fixes (m : X.Mem) (x : X.G.Log) (v : X.G.Sight) (i : X.G.H) (q : X.G.Test) : Prop :=
  x.tally.Others v.g v.O i ∧ (goalOf m x v q).Tight (v.frame q).rings
/-- The log of entries after the entry `e`. -/
def entriesAfter (E : X.entering.Log) (b : X.Enter) (e : X.G.tallies.Entry) : X.entering.Log :=
  { E with made := update E.made b.g (update (E.made b.g) b.j (some (b.a, b.d, e))), foul := E.foul ∨ E.Fouls b.g b.j b.a }

theorem act_follows {T : X.Tb} (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, t, _, q⟩ := h; ⟨e, y, t, q⟩
theorem act_trans {T : X.Tb} (h : TransGen (X.Steps T) u v) : TransGen X.Follows u v := by
  induction h with
  | single h => exact .single (act_follows h)
  | tail _ h ih => exact ih.tail (act_follows h)
theorem act_round (h : TransGen X.Follows u v) : u.round < v.round := by
  induction h with
  | single h => rw [follows_round h]; omega
  | tail _ h ih => rw [follows_round h]; omega
theorem act_key (h : u.au = false) : ∃ r, u.key = .inl r := by
  rcases e : u.key with r | l
  · exact ⟨r, rfl⟩
  · rw [au_iff.2 ⟨l, e⟩] at h; cases h
theorem act_au (h : u.key = .inl r) : u.au = false := by
  by_contra k
  obtain ⟨l, e⟩ := au_iff.1 (Bool.eq_true_of_not_eq_false k)
  rw [h] at e; cases e
theorem act_run (h : u.Active a) : ∃ r, u.key = .inl r ∧ a < r.attempts.length ∧ a < u.count := by
  obtain ⟨r, l, e, lt, -⟩ := h
  have k : u.key = .inl r := by simp [Sight.key, e]
  exact ⟨r, k, lt, by simpa [Sight.count, k] using lt⟩
theorem act_back (h : X.After u v) (q : v.Active a) : u.Active a := by
  obtain ⟨r, l, e, lt, m⟩ := q
  refine ⟨r, l, (after_task h).symm.trans e, lt, fun φ k => m φ ?_⟩
  obtain ⟨w, e⟩ := after_view h
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1, k]
theorem after_leads : (p.after i n v tr st s).Leads u ↔ p.Leads u := Iff.rfl
theorem sent_leads : (p.sent i n v).Leads u ↔ p.Leads u := Iff.rfl
theorem after_whole : (p.after i n v tr st s).Whole u ↔ (p.sent i n v).Whole u := Iff.rfl
theorem after_done : (p.after i n v tr st s).Done u a z ↔ (p.sent i n v).Done u a z := Iff.rfl
theorem Pub.Whole.after (h : p.Whole u) : (p.sent i n v).Whole u := ⟨h.1, h.2.1, fun j k => .inl (h.2.2 j k)⟩
theorem Pub.Done.grow {p' : X.Pub} (h : p.Done u a z) (l : p'.Leads u) (e : ∀ j, p.said u.g j → p'.said u.g j) : p'.Done u a z :=
  ⟨l, h.2.1, h.2.2.1.imp e, h.2.2.2.trans (card_le_card fun _ k => mem_filter.2 ⟨(mem_filter.1 k).1, e _ (mem_filter.1 k).2⟩)⟩
theorem Pub.Done.after (h : p.Done u a z) : (p.sent i n v).Done u a z := h.grow h.1 fun _ => .inl
/-- A place that needs all honest messages completes on a view on which all have sent. -/
theorem Pub.Done.full (h : p.Done u a z) (o : Order p pend) (e : need u a z = #(u.O \ X.C)) : p.Whole u := by
  obtain ⟨j, sj⟩ := h.2.2.1
  have all : p.heard u = u.O \ X.C := eq_of_subset_of_card_le (filter_subset _ _) (e ▸ h.2.2.2)
  exact ⟨h.1, (o.of_said h.1 sj).2.1, fun l k => (mem_filter.1 (all ▸ k : l ∈ p.heard u)).2⟩
/-- Two views on which all have sent have an honest sender in common. -/
theorem Pub.Whole.common (h : p.Whole u) (h' : p.Whole u') : ∃ j, p.said u.g j ∧ p.said u'.g j := by
  have big {w : X.G.Sight} (f : Fit w) : 2 * X.Γ.f + 1 ≤ #(w.O \ X.C) + #X.C := f.trans card_le_card_sdiff_add_card
  obtain ⟨j, a, b⟩ := Setup.meet sdiff_disjoint sdiff_disjoint (big h.2.1) (big h'.2.1)
  exact ⟨j, h.2.2 j a, h'.2.2 j b⟩
/-- Two such views of one kind that name one attempt lie on one path. -/
theorem Order.onePath (o : Order p pend) (h : p.Whole u) (h' : p.Whole u') (k : u.au = u'.au) (l : a < u.count) (l' : a' < u'.count)
    (e : (u.seen a).name = (u'.seen a').name) : a = a' ∧ (ReflTransGen (X.Steps p.T) u u' ∨ ReflTransGen (X.Steps p.T) u' u) :=
  let ⟨_, s, s'⟩ := h.common h'; o.shared h.1 h'.1 s s' k l l' e

section Pending
variable (o : Order p (some (i, n, v)))
include o
theorem Order.mem : i ∈ v.O \ X.C := (o.pend i n v rfl).1
theorem Order.fits : Fit v := (o.pend i n v rfl).2.1
theorem Order.leads : p.Leads v := (o.pend i n v rfl).2.2.2.1
theorem Order.grown : X.Grown v := Leads.grown o.leads
theorem Order.silent : ¬ p.said v.g i := (o.pend i n v rfl).2.2.2.2.2.1
theorem Order.came : p.Came i v := (o.pend i n v rfl).2.2.2.2.2.2.1
theorem Order.entered : Entered p.st i v := (o.pend i n v rfl).2.2.2.2.2.2.2.2.1
theorem Order.said_old (l : p.Leads u) (e : u ≠ v) (h : (p.sent i n v).said u.g j) : p.said u.g j :=
  h.resolve_right fun k => e (Leads.unique o.tidy l o.leads k.1)
theorem Order.whole_old (h : (p.sent i n v).Whole u) (e : u ≠ v) : p.Whole u :=
  ⟨h.1, h.2.1, fun j k => o.said_old h.1 e (h.2.2 j k)⟩
theorem Order.done_old (h : (p.sent i n v).Done u a z) (e : u ≠ v) : p.Done u a z := h.grow h.1 fun _ => o.said_old h.1 e
/-- The act adds one party to those that have sent on the view. -/
theorem Order.heard : #((p.sent i n v).heard v) = #(p.heard v) + 1 := by
  rw [← card_insert_of_notMem fun k : i ∈ p.heard v => o.silent (mem_filter.1 k).2]
  congr 1
  ext l
  simp only [Pub.heard, Pub.sent, Pub.after, mem_filter, mem_insert, true_and]
  exact ⟨fun k => k.2.elim (fun s => .inr ⟨k.1, s⟩) .inl, fun k => k.elim (fun e => ⟨e ▸ o.mem, .inr e⟩) fun k => ⟨k.1, .inl k.2⟩⟩
theorem Order.not_whole : ¬ p.Whole v := fun h => o.silent (h.2.2 i o.mem)
/-- A seat under the digest of the view belongs to another honest sender that has sent, and has the frame of the view. -/
theorem Order.seat_at {w} (h : p.tally.seat v.g j = some w) :
    j ∈ (v.O \ X.C).erase i ∧ p.said v.g j ∧ ∃ q, v.check X.t = some q ∧ w.frame = v.frame q := by
  obtain ⟨u, q, l, e, k, f, sj, -⟩ := o.seats _ _ _ h
  obtain rfl := Leads.unique o.tidy l o.leads e
  exact ⟨mem_erase.2 ⟨fun e => o.silent (e ▸ sj), (o.of_said l sj).1⟩, sj, q, k, f⟩
theorem Order.unseated : p.tally.seat v.g i = none := by
  by_contra h
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 h
  exact o.silent (o.seat_at e).2.1
/-- At a commit, all other honest senders have a seat exactly if they have sent. -/
theorem Order.others (h : v.check X.t ≠ none) : p.tally.Others v.g v.O i ↔ ∀ l ∈ (v.O \ X.C).erase i, p.said v.g l :=
  ⟨fun H l m => let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 (H l (by simpa using m)); (o.seat_at e).2.1,
    fun H l m => o.seated v l o.leads h (H l (by simpa using m))⟩
end Pending

section Ready
variable (R : Ready μ p y L x W i n v)
include R
theorem Ready.last : x.Last v i ↔ ∀ l ∈ (v.O \ X.C).erase i, p.said v.g l := forall₂_congr fun _ _ => (R.said _ _).symm
theorem Ready.whole : x.Last v i ↔ (p.sent i n v).Whole v := by
  refine ⟨fun h => ⟨R.order.leads, R.order.fits, fun j k => ?_⟩,
    fun h => R.last.2 fun j k => (h.2.2 j (mem_of_mem_erase k)).resolve_right fun e => ne_of_mem_erase k e.2⟩
  by_cases e : j = i
  exacts [.inr ⟨rfl, e⟩, .inl (R.last.1 h j (mem_erase.2 ⟨e, k⟩))]
theorem Ready.earlier : x.earlier u = p.heard u := by
  ext l
  simp only [Log.earlier, Pub.heard, mem_filter, R.said]
theorem Ready.earlier_sub : x.earlier v ⊆ (v.O \ X.C).erase i := fun _ k =>
  mem_erase.2 ⟨fun e => R.order.silent ((R.said _ _).2 (e ▸ (mem_filter.1 k).2)), (mem_filter.1 k).1⟩
theorem Ready.last_iff : x.Last v i ↔ x.earlier v = (v.O \ X.C).erase i :=
  ⟨fun h => R.earlier_sub.antisymm fun l k => mem_filter.2 ⟨mem_of_mem_erase k, h l k⟩,
    fun h l k => (mem_filter.1 (h ▸ k : l ∈ x.earlier v)).2⟩
theorem Ready.last_card : x.Last v i ↔ #(v.O \ X.C) ≤ #(x.earlier v) + 1 := by
  have := card_erase_add_one R.order.mem
  exact R.last_iff.trans ⟨fun h => by rw [h, this], fun h => eq_of_subset_of_card_le R.earlier_sub (by omega)⟩
theorem Ready.entries : Entries μ p L.2 p.tally :=
  ⟨fun k => R.tied.fair.1 (.inr k), R.tally ▸ R.tied.made, R.tied.data, R.tied.closed, R.tied.sound⟩
end Ready
end ExactSeeds.Robust.Proof.Setup

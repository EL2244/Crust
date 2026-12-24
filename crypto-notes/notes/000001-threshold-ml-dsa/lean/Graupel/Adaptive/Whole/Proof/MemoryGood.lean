import Graupel.Adaptive.Whole.Proof.MemorySlots
/-! # Invariants of the rules' memory: pads and commitments -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} (P : Setting E)

/-- Party j sent on the input x. -/
def Memory.Sent (m : Memory E) (x : Input E) (j : Party) : Prop :=
  if x.masked = .w then j ∈ (m.settled x.batch x.attempt).getD ∅
  else m.input P j x.batch x.attempt x.masked = some x ∧ (x.masked = .value → (m.tries j x.batch x.attempt).told)
structure Padded (m : Memory E) : Prop where
  out : ∀ x, m.book.out x ⊆ m.book.marked ∩ x.set
  unseen : ∀ x ∉ m.book.seen, m.book.sent x = ∅ ∧ m.book.out x = ∅
  sent : ∀ x, ∀ j ∈ m.book.sent x, m.Sent P x j
  used : ∀ x ∈ m.book.seen, (m.book.sent x).Nonempty
  told : ∀ {j B a y}, (m.tries j B a).told → m.live j B a = some y → j ∈ m.book.sent (y.onValue P)
  closed : ∀ {j B a y v}, (m.tries j B a).closed = some v → m.live j B a = some y →
    j ∈ m.book.sent (y.onLock P v.1 v.2) ∧ j ∈ m.book.sent (y.onResponse P v.1)
  synced : ∀ x ∈ m.book.seen, ∀ i ∈ m.book.marked, i ∈ m.book.honest Input.set x → m.falling = some i
  falling : ∀ i, m.falling = some i → i ∈ m.book.marked
  few : #m.book.marked < P.n
  settled : ∀ {B a H}, m.settled B a = some H → m.book.sent (.w B a) = H ∧ H ⊆ B.t.signers ∧ B.t.signers \ m.book.marked ⊆ H ∧
    H.Nonempty ∧ ∃ W : Content E, W.toFixed = B ∧ a ∈ W.I ∧ ∀ k ∈ H, (m.tries k B a).asked.map (·.1) = some W
  fresh : ∀ B a, .w B a ∈ m.book.seen → (m.settled B a).isSome
  names : ¬ m.book.bad → ∀ x ∈ m.book.seen, ∀ y ∈ m.book.seen, x.name P = y.name P → x = y
  whole : ∀ B a, .w B a ∈ m.book.seen → m.book.honest Input.set (.w B a) ⊆ m.book.sent (.w B a)
/-- The handle belongs to a commitment that was made. -/
def Memory.Owns (m : Memory E) (h : Handle) : Prop :=
  (∃ j s y, m.slot j s = some y ∧ handle none y.no = some h) ∨ ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = h
structure Opened (m : Memory E) : Prop where
  opened : ∀ h, m.opened h → (m.opener h).isSome
  owns : ∀ h, (m.opener h).isSome → m.Owns h
  coin : ∀ {j s y h}, m.slot j s = some y → handle none y.no = some h →
    ((m.opener h).isSome → m.opened h) ∧ (y.L.isSome → m.opened h) ∧ (m.opened h → y.L.isSome ∨ j ∈ m.book.marked)
  w : ∀ {j B a u}, m.at' j B a = some u → m.opened u.2.1 → j ∈ (m.settled B a).getD ∅ ∨ j ∈ m.book.marked
  bare : ∀ j ∈ m.book.marked, m.falling ≠ some j → m.Bare j
  keys : ∀ p, (m.keys p).isSome → (p.1 ∈ m.book.marked ∧ m.falling ≠ some p.1) ∨ (p.2 ∈ m.book.marked ∧ m.falling ≠ some p.2)
structure Good (m : Memory E) : Prop where (slots : Slots P m) (chain : Chain m) (pads : Padded P m) (seals : Opened m)
variable {P} {m m' : Memory E}

/-! ## Handles and inputs -/
theorem handle_eq {k r} {h : Handle} (e : handle k r = some h) : h.1 = k ∧ h.2.val = r := by
  unfold Up.handle at e; split_ifs at e; cases e; exact ⟨rfl, rfl⟩
theorem Slots.coin_inj (g : Slots P m) {j s y j' s' y'} {h : Handle} (e : m.slot j s = some y) (e' : m.slot j' s' = some y')
    (q : handle none y.no = some h) (q' : handle none y'.no = some h) : j = j' ∧ s = s' := by
  have := (handle_eq q).2; have := (handle_eq q').2
  exact (g.apart e e').elim id fun c => by omega
theorem at'_inj (g : Slots P m) (c : Chain m) {j B a u j' B' a' u'} (e : m.at' j B a = some u) (e' : m.at' j' B' a' = some u')
    (q : u.2.1 = u'.2.1) : j = j' ∧ B = B' ∧ a = a' := by
  obtain ⟨s, y, f, h, e1, e2, e3, e4, rfl⟩ := Memory.at'_eq.1 e
  obtain ⟨s', y', f', h', e1', e2', e3', e4', rfl⟩ := Memory.at'_eq.1 e'
  obtain rfl : h = h' := q
  obtain ⟨⟨z, z1, z2⟩, -⟩ := g.bound e1; obtain ⟨⟨z', z1', z2'⟩, -⟩ := g.bound e1'
  obtain rfl : y = z := Option.some.inj (e2.symm.trans z1); obtain rfl : y' = z' := Option.some.inj (e2'.symm.trans z1')
  have l := (List.getElem?_eq_some_iff.1 (c.fixed e3).2).1; have l' := (List.getElem?_eq_some_iff.1 (c.fixed e3').2).1
  rw [(g.toss e2 z2).2.2] at l; rw [(g.toss e2' z2').2.2] at l'
  have n := (handle_eq e4).2; have n' := (handle_eq e4').2
  obtain ⟨rfl, rfl⟩ : j = j' ∧ s = s' := (g.apart e2 e2').elim id fun c => by omega
  obtain rfl : y = y' := Option.some.inj (e2.symm.trans e2')
  have p := congrArg Fin.val (Option.some.inj ((handle_eq e4).1.symm.trans (handle_eq e4').1))
  exact ⟨rfl, Option.some.inj (z2.symm.trans z2'), Fin.ext (by simp only [Attempt.position, Fin.val_ofNat] at p; omega)⟩
theorem at'_kind {j B a u y} {h : Handle} (e : m.at' j B a = some u) (q : handle none y = some h) : u.2.1 ≠ h := by
  obtain ⟨s, y, f, h', -, -, -, e4, rfl⟩ := Memory.at'_eq.1 e
  rintro rfl; exact nomatch (handle_eq q).1.symm.trans (handle_eq e4).1
theorem at'_w {j B a u} (e : m.at' j B a = some u) : u.2.1.1 ≠ none := by
  obtain ⟨s, y, f, h', -, -, -, e4, rfl⟩ := Memory.at'_eq.1 e; exact (handle_eq e4).1 ▸ nofun
theorem at'_data {j B a u} (e : m.at' j B a = some u) : u.1.j = j ∧ u.1.B = B ∧ u.1.a = a ∧ m.bound j B = some u.1.s ∧
    (m.tries j B a).fixed = some (u.1.b, u.2.2) := by
  obtain ⟨s, y, f, h', e1, -, e3, -, rfl⟩ := Memory.at'_eq.1 e; exact ⟨rfl, rfl, rfl, e1, e3⟩
theorem Slots.signer (g : Slots P m) {j B s} (e : m.bound j B = some s) : j ∈ B.t.signers ∧ P.n ≤ #B.t.signers := by
  obtain ⟨⟨y, e1, e2⟩, -⟩ := g.bound e; rw [(g.toss e1 e2).1]; exact ⟨(g.fit e1).1, (g.fit e1).2.1⟩
theorem Chain.live (c : Chain m) {j B a y} (e : m.live j B a = some y) : y.j = j ∧ y.B = B ∧ y.a = a ∧ y.W.toFixed = B ∧
    m.bound j B = some y.s ∧ B.blocks[a.val / 7]? = some y.b ∧ (m.tries j B a).asked.map (·.1) = some y.W ∧
    (m.tries j B a).steered = some (y.o, some y.pick) := by
  obtain ⟨u, w, o, p, e1, e2, e3, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨a1, a2, a3, a4, a5⟩ := at'_data e1
  exact ⟨a1, a2, a3, (c.asked e2).1, a4, (c.fixed a5).2, by rw [e2]; rfl, e3⟩
/-- An input on which a party sent names its batch, its attempt and its kind. -/
theorem Chain.input (c : Chain m) {j B a k x} (e : m.input P j B a k = some x) : x.batch = B ∧ x.attempt = a ∧ x.masked = k := by
  cases k <;> simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
    Option.some.injEq] at e
  · subst e; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨y, e, rfl⟩ := e; exact ⟨(c.live e).2.2.2.1, (c.live e).2.2.1, rfl⟩
  all_goals obtain ⟨y, e, v, -, rfl⟩ := e; exact ⟨(c.live e).2.2.2.1, (c.live e).2.2.1, rfl⟩
theorem Grows.sent (w : Grows m m') {x j} (h : m.Sent P x j) : m'.Sent P x j := by
  unfold Memory.Sent at h ⊢; split_ifs at h ⊢
  · cases e : m.settled x.batch x.attempt with
    | none => simp [e] at h
    | some H => rw [w.settled _ _ H e]; rwa [e] at h
  · exact ⟨w.input h.1, fun q => (w.tries ..).told (h.2 q)⟩
theorem Padded.seen (g : Padded P m) {x j} (h : j ∈ m.book.sent x) : x ∈ m.book.seen :=
  by_contra fun n => by simp [(g.unseen x n).1] at h

/-! ## Steps -/
theorem padded_start (n : 1 ≤ P.n) : Padded P (.start : Memory E) :=
  ⟨fun _ => empty_subset _, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun, nofun, n, nofun, nofun, fun _ => nofun, nofun⟩
/-- The part of the invariant that reads the record alone, for a record b, the party f and a predicate for sent. -/
structure Record (f : Option Party) (S : Input E → Party → Prop) (b : Book (Input E)) : Prop where
  (out : ∀ x, b.out x ⊆ b.marked ∩ x.set) (unseen : ∀ x ∉ b.seen, b.sent x = ∅ ∧ b.out x = ∅) (sent : ∀ x, ∀ j ∈ b.sent x, S x j)
  (used : ∀ x ∈ b.seen, (b.sent x).Nonempty) (synced : ∀ x ∈ b.seen, ∀ i ∈ b.marked, i ∈ b.honest Input.set x → f = some i)
  (names : ¬ b.bad → ∀ x ∈ b.seen, ∀ y ∈ b.seen, x.name P = y.name P → x = y)
theorem Record.touch {f S} {b : Book (Input E)} (g : Record (P := P) f S b) (x) {v : Finset Party} (v0 : v.Nonempty) (hv : ∀ j ∈ v, S x j)
    {b' : Book (Input E)} (e1 : b'.marked = b.marked) (e2 : ∀ y, y ∈ b'.seen ↔ y = x ∨ y ∈ b.seen)
    (e3 : b'.out = (b.touch (Input.name P) Input.set x).out) (e4 : ∀ y, b'.sent y = if y = x then v else b.sent y)
    (e5 : ¬ b'.bad → ¬ (b.touch (Input.name P) Input.set x).bad) : Record (P := P) f S b' := by
  refine ⟨fun y => ?_, fun y n => ?_, fun y j h => ?_, fun y h => ?_, fun y h i l q => ?_, fun n y h z h' q => ?_⟩
  · rw [e1, e3, Book.touch_out]; split_ifs with c; exacts [c.1 ▸ Subset.rfl, g.out y]
  · rw [e2, not_or] at n; rw [e3, e4, Book.touch_out, if_neg n.1, if_neg fun c => n.1 c.1]; exact g.unseen y n.2
  · rw [e4] at h; split_ifs at h with c; exacts [c ▸ hv j h, g.sent y j h]
  · rw [e4]; split_ifs with c; exacts [v0, g.used y (((e2 y).1 h).resolve_left c)]
  · rw [Book.honest, e3, Book.touch_out] at q; rw [e1] at l
    split_ifs at q with c
    · simp [c.1, l] at q
    · exact g.synced y (((e2 y).1 h).elim (fun d => by_contra fun n => c ⟨d, d ▸ n⟩) id) i l q
  · have := e5 n
    rw [Book.touch_bad, not_or, not_and] at this
    by_cases c : x ∈ b.seen
    · exact g.names this.1 y (((e2 y).1 h).elim (· ▸ c) id) z (((e2 z).1 h').elim (· ▸ c) id) q
    · rcases (e2 y).1 h with rfl | u <;> rcases (e2 z).1 h' with rfl | u'
      exacts [rfl, absurd ⟨z, u', q.symm⟩ (this.2 c), absurd ⟨y, u, q⟩ (this.2 c), g.names this.1 y u z u' q]
theorem Record.send {f S} {b : Book (Input E)} (g : Record (P := P) f S b) {x j} (h : S x j) :
    Record (P := P) f S (b.send (Input.name P) Input.set x j) :=
  g.touch x (insert_nonempty ..) (fun k l => (mem_insert.1 l).elim (· ▸ h) (g.sent x k)) (Book.send_marked ..) (Book.send_seen _ _ _)
    rfl (Book.send_sent _ _ _) fun n => (Book.send_bad n).1
theorem Padded.record (g : Padded P m) (w : Grows m m') : Record (P := P) m.falling (m'.Sent P) m.book :=
  ⟨g.out, g.unseen, fun x j h => w.sent (g.sent x j h), g.used, g.synced, g.names⟩
/-- The invariant on pads, from the record and from what is new. -/
theorem Padded.of (g : Padded P m) (w : Grows m m') (r : Record (P := P) m'.falling (m'.Sent P) m'.book)
    (told : ∀ {j B a y}, (m'.tries j B a).told → m'.live j B a = some y →
      ((m.tries j B a).told ∧ m.live j B a = some y) ∨ j ∈ m'.book.sent (y.onValue P))
    (closed : ∀ {j B a y v}, (m'.tries j B a).closed = some v → m'.live j B a = some y → ((m.tries j B a).closed = some v ∧
      m.live j B a = some y) ∨ j ∈ m'.book.sent (y.onLock P v.1 v.2) ∧ j ∈ m'.book.sent (y.onResponse P v.1))
    (falling : ∀ i, m'.falling = some i → i ∈ m'.book.marked) (few : #m'.book.marked < P.n)
    (same : m'.settled = m.settled) (keep : ∀ B a, m'.book.sent (.w B a) = m.book.sent (.w B a))
    (fresh : ∀ B a, .w B a ∈ m'.book.seen → .w B a ∈ m.book.seen) : Padded P m' := by
  have up {x j} (h : j ∈ m.book.sent x) : j ∈ m'.book.sent x := w.book.sent x (g.seen h) h
  refine ⟨r.out, r.unseen, r.sent, r.used, fun a b => (told a b).elim (fun c => up (g.told c.1 c.2)) id,
    fun a b => (closed a b).elim (fun c => (g.closed c.1 c.2).imp up up) id, r.synced, falling, few, fun h => ?_,
    fun B a h => same ▸ g.fresh B a (fresh B a h), r.names, fun B a h => keep B a ▸
      (sdiff_subset_sdiff Subset.rfl (w.book.out _ (fresh B a h))).trans (g.whole B a (fresh B a h))⟩
  obtain ⟨a1, a2, a3, a4, W, a5, a6, a7⟩ := g.settled (same ▸ h)
  refine ⟨(keep ..).trans a1, a2, (sdiff_subset_sdiff Subset.rfl w.book.marked).trans a3, a4, W, a5, a6, fun k l => ?_⟩
  obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 (a7 k l); rw [(w.tries ..).asked v e]; rfl
theorem live_back (c : Chain m) (w : Grows m m') {j B a y} (h : (m.tries j B a).told) (e : m'.live j B a = some y) :
    m.live j B a = some y := by
  obtain ⟨y', e'⟩ := Option.isSome_iff_exists.1 (c.told h); rw [e', ← e, w.live e']
theorem Padded.step (g : Padded P m) (c : Chain m) (s : Step P m m') : Padded P m' := by
  have w := s.grows g.fresh
  have r := g.record w
  have flag {v : Bool} (l : m.book.bad → v) : Record (P := P) m.falling (m'.Sent P) { m.book with bad := v } :=
    { r with names := fun n => r.names fun q => n (l q) }
  have plain (e : ∀ j B a, (m'.tries j B a).told = (m.tries j B a).told ∧ (m'.tries j B a).closed = (m.tries j B a).closed)
      (r : Record (P := P) m'.falling (m'.Sent P) m'.book) (f : ∀ i, m'.falling = some i → i ∈ m'.book.marked) (n : #m'.book.marked < P.n)
      (e1 : m'.settled = m.settled) (e2 : m'.book.sent = m.book.sent) (e3 : m'.book.seen = m.book.seen) : Padded P m' :=
    g.of w r (fun a b => let a := (e ..).1 ▸ a; .inl ⟨a, live_back c w a b⟩)
      (fun a b => let a := (e ..).2 ▸ a; .inl ⟨a, live_back c w (c.closed a).1 b⟩) f n e1 (fun _ _ => by rw [e2]) fun _ _ h => e3 ▸ h
  cases s with
  | same => exact g
  | edge => exact plain (fun _ _ _ => ⟨rfl, rfl⟩) (flag w.book.bad) g.falling g.few rfl rfl rfl
  | fix | steer =>
    refine plain (fun _ _ _ => ?_) r g.falling g.few rfl rfl rfl
    rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  | ask | emit =>
    refine plain (fun _ _ _ => ?_) r g.falling g.few rfl rfl rfl
    rw [Memory.many_tries]; split_ifs <;> exact ⟨rfl, rfl⟩
  | @settle W a l n H0 all =>
    have out : Input.w W.toFixed a ∉ m.book.seen := fun q => by simpa [n] using g.fresh _ _ q
    have hon : (m.book.touch (Input.name P) Input.set (.w W.toFixed a)).honest Input.set (.w W.toFixed a) = W.t.signers \ m.book.marked := by
      rw [Book.honest, Book.touch_out, if_pos ⟨rfl, out⟩]; exact sdiff_inter_self_right ..
    have r' := r.touch (.w W.toFixed a) H0 (fun j h => by simpa [Memory.Sent, Input.masked, Input.batch, Input.attempt] using h)
      (Book.all_marked ..) (Book.all_seen _ _) rfl (fun y => hon ▸ Book.all_sent ..) Book.all_bad
    have up {x j} (h : j ∈ m.book.sent x) := w.book.sent x (g.seen h) h
    refine ⟨r'.out, r'.unseen, r'.sent, r'.used, fun a b => up (g.told a b), fun a b => (g.closed a b).imp up up, r'.synced,
      fun i h => by simpa using g.falling i h, by simpa using g.few, fun {B a' H} h => ?_, fun B a' h => ?_, r'.names, fun B a' h => ?_⟩
    · dsimp only at h ⊢
      rw [Book.all_sent, Book.all_marked]
      by_cases q : B = W.toFixed ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := q
        obtain rfl : W.t.signers \ m.book.marked = H := by simpa using h
        exact ⟨(if_pos rfl).trans hon, sdiff_subset, Subset.rfl, H0, W, rfl, l, all⟩
      · rw [if_neg fun e => q (Input.w.inj e)]
        refine g.settled ?_
        by_cases q' : B = W.toFixed
        · subst q'; simpa [update_of_ne fun e => q ⟨rfl, e⟩] using h
        · simpa [update_of_ne q'] using h
    · rcases (Book.all_seen ..).1 h with e | e
      · cases e; simp
      · obtain ⟨H, e⟩ := Option.isSome_iff_exists.1 (g.fresh _ _ e); exact Option.isSome_of_mem (w.settled _ _ H e)
    · rcases (Book.all_seen ..).1 h with e | e
      · rw [e]; exact ((Book.all_sent ..).trans (if_pos rfl)).ge
      · exact (sdiff_subset_sdiff Subset.rfl (w.book.out _ e)).trans ((g.whole B a' e).trans (w.book.sent _ e))
  | @«unseal» j B a =>
    by_cases q : j ∈ (m.settled B a).getD ∅
    · rw [if_pos q] at plain r ⊢; exact plain (fun _ _ _ => ⟨rfl, rfl⟩) r g.falling g.few rfl rfl rfl
    · obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
      rw [if_neg q, e] at plain flag ⊢; exact plain (fun _ _ _ => ⟨rfl, rfl⟩) (flag l) g.falling g.few rfl rfl rfl
  | @tell j B a y e =>
    have i : m.input P j B a .value = some (y.onValue P) := by simp [Memory.input, e]
    obtain ⟨i1, i2, i3⟩ := c.input i
    refine g.of w (r.send ?_) (fun {k B' a' y'} h q => ?_) (fun {k B' a' y' v} h q => ?_) (fun i h => by simpa using g.falling i h) (by simpa using g.few) rfl
      (fun _ _ => (Book.send_sent ..).trans (if_neg nofun)) fun _ _ h => ((Book.send_seen ..).1 h).resolve_left nofun
    · rw [Memory.Sent, if_neg nofun, i1, i2, i3]; exact ⟨w.input i, fun _ => by simp [Memory.put_tries]⟩
    · dsimp only at h; rw [Memory.put_tries] at h; split_ifs at h with d
      · obtain ⟨rfl, rfl, rfl⟩ := d
        obtain rfl : y = y' := Option.some.inj ((w.live e).symm.trans q)
        exact .inr (by simp [Book.send_sent])
      · exact .inl ⟨h, live_back c w h q⟩
    · dsimp only at h; rw [Memory.put_tries] at h
      have h : (m.tries k B' a').closed = some v := by split_ifs at h with d; exacts [by obtain ⟨rfl, rfl, rfl⟩ := d; exact h, h]
      exact .inl ⟨h, live_back c w (c.closed h).1 q⟩
  | @close j B a y v' l' f e =>
    obtain ⟨-, -, i2, i1, -⟩ := c.live e
    have l := w.live e
    refine g.of w ((r.send ?_).send ?_) (fun {k B' a' y'} h q => ?_) (fun {k B' a' y' v} h q => ?_) (fun i h => by simpa using g.falling i h)
      (by simpa using g.few) rfl
      (fun _ _ => (Book.send_sent ..).trans ((if_neg nofun).trans ((Book.send_sent ..).trans (if_neg nofun))))
      fun _ _ h => ((Book.send_seen ..).1 (((Book.send_seen ..).1 h).resolve_left nofun)).resolve_left nofun
    · rw [Memory.Sent, if_neg nofun]
      refine ⟨?_, nofun⟩
      show Memory.input _ _ j y.W.toFixed y.a .response = _
      rw [i1, i2, Memory.input, l]; simp [Memory.put_tries]
    · rw [Memory.Sent, if_neg nofun]
      refine ⟨?_, nofun⟩
      show Memory.input _ _ j y.W.toFixed y.a .lock = _
      rw [i1, i2, Memory.input, l]; simp [Memory.put_tries]
    · dsimp only at h; rw [Memory.put_tries] at h
      have h : (m.tries k B' a').told := by split_ifs at h with d; exacts [by obtain ⟨rfl, rfl, rfl⟩ := d; exact h, h]
      exact .inl ⟨h, live_back c w h q⟩
    · dsimp only at h; rw [Memory.put_tries] at h; split_ifs at h with d
      · obtain ⟨rfl, rfl, rfl⟩ := d
        obtain rfl : y = y' := Option.some.inj (l.symm.trans q)
        cases h
        exact .inr (by simp [Book.send_sent, Live.onLock, Live.onResponse])
      · exact .inl ⟨h, live_back c w (c.closed h).1 q⟩
  | @mark i f n =>
    refine plain (fun _ _ _ => ⟨rfl, rfl⟩) { r with
      out := fun x => (r.out x).trans (inter_subset_inter (subset_insert ..) Subset.rfl), synced := fun x h k l q => ?_ }
      (fun _ h => by cases h; exact mem_insert_self ..) ((card_insert_le ..).trans_lt n) rfl rfl rfl
    rcases mem_insert.1 l with rfl | l; exacts [rfl, nomatch f.1.symm.trans (r.synced x h k l q)]
  | @sync i x f e h l =>
    refine plain (fun _ _ _ => ⟨rfl, rfl⟩) { r with
      out := fun y => ?_, unseen := fun y n => ?_, synced := fun y n k u q => r.synced y n k u ?_
      names := fun n => r.names fun q => n (w.book.bad q) } g.falling g.few rfl rfl rfl
    · rw [Book.drop_out]; split_ifs with q
      exacts [insert_subset (mem_inter.2 ⟨g.falling i e, q ▸ (mem_sdiff.1 l).1⟩) (q ▸ r.out y), r.out y]
    · rw [Book.drop_out, if_neg fun q : y = x => n (q ▸ h)]; exact r.unseen y n
    · exact sdiff_subset_sdiff Subset.rfl (w.book.out y n) q
  | finish K e _ all =>
    exact plain (fun _ _ _ => ⟨rfl, rfl⟩) { r with synced := fun x h k u q => absurd q (by
      obtain rfl := Option.some.inj (e.symm.trans (r.synced x h k u q)); exact all x h) } nofun g.few rfl rfl rfl
  | _ => exact plain (fun _ _ _ => ⟨rfl, rfl⟩) r g.falling g.few rfl rfl rfl

/-! ## Commitments -/
theorem opened_start : Opened (.start : Memory E) := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem Grows.owns (w : Grows m m') {h} (o : m.Owns h) : m'.Owns h := o.imp
  (fun ⟨j, s, y, a, b⟩ => let ⟨y', c, _, d, _⟩ := w.slot j s y a; ⟨j, s, y', c, d ▸ b⟩) fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, w.at' b, c⟩
theorem Grows.among (w : Grows m m') {j B a} (h : j ∈ (m.settled B a).getD ∅ ∨ j ∈ m.book.marked) :
    j ∈ (m'.settled B a).getD ∅ ∨ j ∈ m'.book.marked := h.imp (fun h => by
  cases e : m.settled B a with
  | none => simp [e] at h
  | some H => rw [w.settled _ _ H e]; rwa [e] at h) (@w.book.marked _)
/-- A step that makes no commitment, where the handle h may get an opener or be opened. -/
theorem Opened.of (g : Opened m) (w : Grows m m') (slot : ∀ j s y', m'.slot j s = some y' → ∃ y, m.slot j s = some y ∧ y.no = y'.no ∧
      (y'.L.isSome → y.L.isSome ∨ ∀ h, handle none y.no = some h → m'.opened h))
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (opener : ∀ h, (m'.opener h).isSome → (m.opener h).isSome ∨ m.Owns h ∧ (h.1 = none → m'.opened h))
    (opened : ∀ h, m'.opened h → (m'.opener h).isSome ∧ (m.opened h ∨ (∀ j s y, m'.slot j s = some y → handle none y.no = some h →
      y.L.isSome ∨ j ∈ m'.book.marked) ∧ ∀ j B a u, m.at' j B a = some u → u.2.1 = h → j ∈ (m.settled B a).getD ∅ ∨ j ∈ m.book.marked))
    (bare : ∀ j ∈ m'.book.marked, m'.falling ≠ some j → m.Bare j)
    (keys : ∀ p, (m'.keys p).isSome → (p.1 ∈ m'.book.marked ∧ m'.falling ≠ some p.1) ∨ (p.2 ∈ m'.book.marked ∧ m'.falling ≠ some p.2)) :
    Opened m' := by
  refine ⟨fun h o => (opened h o).1, fun h o => w.owns ((opener h o).elim (g.owns h) (·.1)), fun {j s y' h} e q => ?_,
    fun e o => w.among (((opened _ o).2.imp (g.w (at' _ _ _ _ e)) fun c => c.2 _ _ _ _ (at' _ _ _ _ e) rfl).elim id id),
    fun j l n => ⟨fun s y' e h q => ?_, fun B a u e => w.opened _ ((bare j l n).2 B a u (at' _ _ _ _ e))⟩, keys⟩
  · obtain ⟨y, e', n, l⟩ := slot _ _ _ e
    obtain ⟨c1, c2, c3⟩ := g.coin e' (n ▸ q)
    obtain ⟨z, z1, -, -, -, z2, -⟩ := w.slot _ _ y e'
    obtain rfl : y' = z := Option.some.inj (e.symm.trans z1)
    refine ⟨fun o => (opener h o).elim (fun c => w.opened _ (c1 c)) fun c => c.2 (handle_eq q).1,
      fun o => (l o).elim (fun c => w.opened _ (c2 c)) fun c => c h (n ▸ q),
      fun o => (opened h o).2.elim (fun c => (c3 c).imp (fun d => ?_) (@w.book.marked _)) fun c => c.1 _ _ _ e q⟩
    obtain ⟨L, d⟩ := Option.isSome_iff_exists.1 d; exact Option.isSome_of_mem (z2 L d)
  · obtain ⟨y, e', n', -⟩ := slot _ _ _ e; exact w.opened _ ((bare j l n).1 s y e' h (n' ▸ q))
theorem at'_put {j B a y k B' a'} (h : y.fixed = (m.tries j B a).fixed) : (m.put j B a y).at' k B' a' = m.at' k B' a' := by
  have : ((m.put j B a y).tries k B' a').fixed = (m.tries k B' a').fixed := by
    rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact h, rfl]
  simp only [Memory.at', this]; rfl
theorem at'_many {j B I f k B' a'} (h : ∀ y, (f y).fixed = y.fixed) : (m.many j B I f).at' k B' a' = m.at' k B' a' := by
  have : ((m.many j B I f).tries k B' a').fixed = (m.tries k B' a').fixed := by
    rw [Memory.many_tries]; split_ifs; exacts [h _, rfl]
  simp only [Memory.at', this]; rfl
theorem at'_slot {j s y y' k B a} (e : m.slot j s = some y) (n : y'.no = y.no) : (m.setSlot j s y').at' k B a = m.at' k B a := by
  simp only [Memory.at', Memory.setSlot_slot]
  refine Option.bind_congr fun s' _ => ?_
  split_ifs with q
  · obtain ⟨rfl, rfl⟩ := q; simp [e, n, Memory.setSlot]
  · rfl
theorem upd_some {f : Handle → Option Opener} {h o} {p : Handle → Prop} (b : p h) (h') (q : (update f h (some o) h').isSome) :
    (f h').isSome ∨ p h' := by by_cases c : h' = h; exacts [.inr (c ▸ b), .inl (by rwa [update_of_ne c] at q)]
theorem upd_keep {f : Handle → Option Opener} {h h' o} (q : (f h').isSome) : (update f h (some o) h').isSome := by
  rw [update_apply]; split_ifs; exacts [rfl, q]
theorem Opened.opens (g : Opened m) {h o} {p : Handle → Prop} (b : p h) (h') (q : update m.opened h true h') :
    (update m.opener h (some o) h').isSome ∧ (m.opened h' ∨ p h') := by
  by_cases c : h' = h
  · subst c; exact ⟨by simp, .inr b⟩
  · rw [update_of_ne c] at q; exact ⟨upd_keep (g.opened _ q), .inl q⟩
theorem Good.step (G : Good P m) (s : Step P m m') : Good P m' := by
  have w := s.grows G.pads.fresh
  have S := G.slots.step s; have C := G.chain.step s w; have D := G.pads.step G.chain s
  refine ⟨S, C, D, ?_⟩
  have g := G.seals
  have same (j s y) (e : m.slot j s = some y) : ∃ y', m.slot j s = some y' ∧ y'.no = y.no ∧
      (y.L.isSome → y'.L.isSome ∨ ∀ h, handle none y'.no = some h → m'.opened h) := ⟨y, e, rfl, .inl⟩
  have plain (e1 : m'.slot = m.slot) (e2 : ∀ j B a, m'.at' j B a = m.at' j B a) (e3 : m'.opener = m.opener) (e4 : m'.opened = m.opened)
      (e5 : m'.book.marked = m.book.marked) (e6 : m'.falling = m.falling) (e7 : m'.keys = m.keys) : Opened m' :=
    g.of w (e1 ▸ same) (fun _ _ _ _ h => e2 .. ▸ h) (fun _ h => .inl (e3 ▸ h)) (fun h o => ⟨e3 ▸ g.opened h (e4 ▸ o), .inl (e4 ▸ o)⟩)
      (e5 ▸ e6 ▸ g.bare) (e5 ▸ e6 ▸ e7 ▸ g.keys)
  have free {j k} (f : m.Free j) (l : k ∈ m.book.marked) : k ≠ j := fun e => f.2 (e ▸ l)
  cases s with
  | same => exact g
  | @coin j s t h c q f e =>
    have new {h'} (q' : handle none m.next = some h') : ¬ (m.opener h').isSome := fun o => by
      rcases g.owns _ o with ⟨k, s', y, a, b⟩ | ⟨k, B, a, u, b, d⟩
      · have := (G.slots.fit a).2.2.1; have := (handle_eq b).2; have := (handle_eq q').2; omega
      · exact at'_kind b q' d
    have at' {k B a u} (h : (m.setSlot j s ⟨t, m.next, c, none, none⟩).at' k B a = some u) : m.at' k B a = some u := by
      obtain ⟨s', y, f', h', e1, e2, e3⟩ := Memory.at'_eq.1 h
      refine Memory.at'_eq.2 ⟨s', y, f', h', e1, (slot_cases e2).elim (fun ⟨a, b, _⟩ => ?_) (·.2), e3⟩
      obtain ⟨⟨z, d, -⟩, -⟩ := G.slots.bound e1; simp [a, b, e] at d
    refine ⟨g.opened, fun h o => w.owns (g.owns h o), fun e' q' => ?_, fun e' => g.w (at' e'),
      fun k l n => ⟨fun s' y e' => ?_, fun B a u e' => (g.bare k l n).2 B a u (at' e')⟩, g.keys⟩
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
      exacts [⟨fun o => absurd o (new q'), nofun, fun o => absurd (g.opened _ o) (new q')⟩, g.coin u q']
    · exact (slot_cases e').elim (fun c => absurd c.1 (free f l)) fun c => (g.bare k l n).1 s' y c.2
  | @reveal j s y h L o e q f =>
    refine g.of w (fun k s' y' e' => ?_) (fun _ _ _ _ u => (at'_slot (y' := { y with L := some L }) e rfl).symm.trans u)
      (upd_some ⟨.inl ⟨j, s, y, e, q⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => ?_, fun _ _ _ _ b d => absurd d (at'_kind b q)⟩) g.bare g.keys
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
      exacts [⟨y, e, rfl, fun _ => .inr fun h' q' => Option.some.inj (q.symm.trans q') ▸ update_self ..⟩, same _ _ _ u]
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨n, u⟩; exacts [.inl rfl, absurd (G.slots.coin_inj u e q' q) n]
  | toss coin blocks e =>
    refine g.of w (fun k s' y' e' => ?_) (fun _ _ _ _ u => (at'_slot e (by rfl)).symm.trans u) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩)
      g.bare g.keys
    rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨_, e, rfl, .inl⟩, same _ _ _ u]
  | bind =>
    refine g.of w same (fun k B' a u h => ?_) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩) g.bare g.keys
    obtain ⟨s', y, f', h', e1, e2, e3, e4⟩ := Memory.at'_eq.1 h
    obtain ⟨s'', d⟩ := Option.isSome_iff_exists.1 (G.chain.fixed e3).1
    exact Memory.at'_eq.2 ⟨s', y, f', h', d.trans ((w.bound _ _ _ d).symm.trans e1), e2, e3, e4⟩
  | @fix j B a s y b h c e1 e2 e3 e4 f n =>
    have new := Memory.at'_eq.2 ⟨s, y, (b, c), h, w.bound _ _ _ e1, e2, by simp [Memory.put_tries], e4, rfl⟩
    have old {k B' a' u} (e : (m.put j B a { m.tries j B a with fixed := some (b, c) }).at' k B' a' = some u) :
        (k = j ∧ B' = B ∧ a' = a) ∨ m.at' k B' a' = some u := by
      obtain ⟨s', y', f', h', d1, d2, d3, d4⟩ := Memory.at'_eq.1 e
      rw [Memory.put_tries] at d3; split_ifs at d3 with q; exacts [.inl q, .inr (Memory.at'_eq.2 ⟨s', y', f', h', d1, d2, d3, d4⟩)]
    refine ⟨g.opened, fun h o => w.owns (g.owns h o), g.coin, fun e o => (old e).elim (fun ⟨a1, a2, a3⟩ => ?_) fun u => g.w u o,
      fun k l n => ⟨(g.bare k l n).1, fun B' a' u e => (old e).elim (fun c => absurd c.1 (free f l)) ((g.bare k l n).2 B' a' u)⟩, g.keys⟩
    subst a1 a2 a3
    rcases g.owns _ (g.opened _ o) with ⟨k, s', z, a, b⟩ | ⟨k, B', a', u, b, d⟩
    · exact absurd rfl (at'_kind e b)
    · obtain ⟨rfl, rfl, rfl⟩ := at'_inj S C (w.at' b) e d; simp [(at'_data b).2.2.2.2] at n
  | ask | emit => exact plain rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl rfl rfl rfl
  | settle => exact plain rfl (fun _ _ _ => rfl) rfl rfl (Book.all_marked ..) rfl rfl
  | @bare j s y h o e q f =>
    exact g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inl ⟨j, s, y, e, q⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => .inr ((G.slots.coin_inj e' e q' q).1 ▸ G.pads.falling j f), fun _ _ _ _ b d => absurd d (at'_kind b q)⟩)
      g.bare g.keys
  | @«unseal» j B a u h c o e _ l =>
    have mk : (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads P j B a).marked = m.book.marked := by
      obtain ⟨v, -, q⟩ := m.reads_eq (P := P) j B a; rw [q]; split_ifs <;> rfl
    refine g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => absurd rfl (at'_kind e q'), fun _ _ _ _ b d => ?_⟩) (fun k l => g.bare k (mk ▸ l))
      fun p o => by rw [mk]; exact g.keys p o
    obtain ⟨rfl, rfl, rfl⟩ := at'_inj G.slots G.chain b e d; exact l.imp id (G.pads.falling _)
  | @fetch j B a u h c r e =>
    exact g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩)
      (fun h o => ⟨upd_keep (g.opened h o), .inl o⟩) g.bare g.keys
  | @steer j B a u h c r o p e =>
    exact g.of w same (fun _ _ _ _ u => (at'_put (m := { m with opener := update m.opener h (some r) }) (by rfl)).symm.trans u)
      (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩) (fun h o => ⟨upd_keep (g.opened h o), .inl o⟩) g.bare g.keys
  | @tell j B a => exact plain rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j B a with told := true }) rfl) rfl rfl (Book.send_marked ..) rfl rfl
  | @close j B a _ v' l' =>
    exact plain rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j B a with closed := some (v', l') }) rfl) rfl rfl
      ((Book.send_marked ..).trans (Book.send_marked ..)) rfl rfl
  | @mark i f =>
    have n {k} (l : k ∈ m.book.marked) : some i ≠ some k := fun e => free f l (Option.some.inj e).symm
    exact g.of w same (fun _ _ _ _ => id) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩)
      (fun k l q => g.bare k ((mem_insert.1 l).resolve_left fun c => q (c ▸ rfl)) (f.1 ▸ nofun))
      fun p o => (g.keys p o).imp (fun c => ⟨mem_insert_of_mem c.1, n c.1⟩) fun c => ⟨mem_insert_of_mem c.1, n c.1⟩
  | @finish i K e b =>
    refine g.of w same (fun _ _ _ _ => id) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩) (fun k l _ => ?_) fun p o => ?_
    · by_cases c : k = i; exacts [c ▸ b, g.bare k l fun d => c (Option.some.inj (d.symm.trans e))]
    · have := G.pads.falling i e
      dsimp only at o; split_ifs at o with c c'
      exacts [.inl ⟨c.1 ▸ this, nofun⟩, .inr ⟨c'.1 ▸ this, nofun⟩, (g.keys p o).imp (⟨·.1, nofun⟩) (⟨·.1, nofun⟩)]
  | _ => exact plain rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
theorem good_start (n : 1 ≤ P.n) : Good P (.start : Memory E) := ⟨slots_start, chain_start, padded_start n, opened_start⟩
theorem Good.grows (G : Good P m) (s : Step P m m') : Grows m m' := s.grows G.pads.fresh
end Graupel.Falls.Wide

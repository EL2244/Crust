import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Moves.Proof.MemorySlots
/-! # Across resharing: invariants of the rules' memory: pads and commitments -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (handle_eq upd_some upd_keep)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} (P : Setting E)

/-- Party j sent on the input x. -/
def Memory.Sent (m : Memory E L) (x : Input E L) (j : Party) : Prop :=
  if x.masked = .w then j ∈ (m.settled x.batch x.attempt).getD ∅
  else m.input P j x.batch x.attempt x.masked = some x ∧ (x.masked = .value → (m.tries j x.batch x.attempt).told)
structure Padded (m : Memory E L) : Prop where
  out : ∀ c x, (m.book c).out x ⊆ (m.book c).marked ∩ x.set
  unseen : ∀ c, ∀ x ∉ (m.book c).seen, (m.book c).sent x = ∅ ∧ (m.book c).out x = ∅
  sent : ∀ c x, ∀ j ∈ (m.book c).sent x, m.Sent P x j
  used : ∀ c, ∀ x ∈ (m.book c).seen, ((m.book c).sent x).Nonempty
  told : ∀ {j B a y}, (m.tries j B a).told → m.live j B a = some y → j ∈ (m.book B.t.c).sent (y.onValue P)
  closed : ∀ {j B a y v}, (m.tries j B a).closed = some v → m.live j B a = some y →
    j ∈ (m.book B.t.c).sent (y.onLock P v.1 v.2) ∧ j ∈ (m.book B.t.c).sent (y.onResponse P v.1)
  synced : ∀ c, ∀ x ∈ (m.book c).seen, ∀ i ∈ (m.book c).marked, i ∈ (m.book c).honest Input.set x → m.falling = some (c, i)
  falling : ∀ i, m.falling = some i → i.2 ∈ (m.book i.1).marked
  few : ∀ c : L.Place, #(m.book c).marked < L.t c
  settled : ∀ {B a H}, m.settled B a = some H → (m.book B.t.c).sent (.w B a) = H ∧ H ⊆ B.t.signers ∧
    B.t.signers \ (m.book B.t.c).marked ⊆ H ∧
    H.Nonempty ∧ ∃ W : Content E L, W.toFixed = B ∧ a ∈ W.I ∧ ∀ k ∈ H, (m.tries k B a).asked.map (·.1) = some W
  fresh : ∀ c B a, .w B a ∈ (m.book c).seen → (m.settled B a).isSome
  names : ∀ c, ¬ (m.book c).bad → ∀ x ∈ (m.book c).seen, ∀ y ∈ (m.book c).seen, x.name P = y.name P → x = y
  whole : ∀ c B a, .w B a ∈ (m.book c).seen → (m.book c).honest Input.set (.w B a) ⊆ (m.book c).sent (.w B a)
  home : ∀ c, ∀ x ∈ (m.book c).seen, x.batch.t.c = c
/-- The handle belongs to a commitment that was made. -/
def Memory.Owns (m : Memory E L) (h : Handle) : Prop :=
  (∃ j s y, m.slot j s = some y ∧ handle none y.no = some h) ∨ ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = h
structure Opened (m : Memory E L) : Prop where
  opened : ∀ h, m.opened h → (m.opener h).isSome
  owns : ∀ h, (m.opener h).isSome → m.Owns h
  coin : ∀ {j s y h}, m.slot j s = some y → handle none y.no = some h →
    ((m.opener h).isSome → m.opened h) ∧ (y.l.isSome → m.opened h) ∧ (m.opened h → y.l.isSome ∨ j ∈ (m.book y.t.c).marked)
  w : ∀ {j B a u}, m.at' j B a = some u → m.opened u.2.1 → j ∈ (m.settled B a).getD ∅ ∨ j ∈ (m.book B.t.c).marked
  bare : ∀ i : Seat L, i.2 ∈ (m.book i.1).marked → m.falling ≠ some i → m.Bare i
structure Good (m : Memory E L) : Prop where (slots : Slots P m) (chain : Chain m) (pads : Padded P m) (seals : Opened m)
variable {P} {m m' : Memory E L}

/-! ## Handles and inputs -/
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
theorem Slots.signer (g : Slots P m) {j B s} (e : m.bound j B = some s) : j ∈ B.t.signers ∧ L.t B.t.c ≤ #B.t.signers := by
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
theorem Padded.seen (g : Padded P m) {c x j} (h : j ∈ (m.book c).sent x) : x ∈ (m.book c).seen :=
  by_contra fun n => by simp [(g.unseen c x n).1] at h
/-- A machine that holds no share has begun no batch. -/
theorem Slots.idle (g : Slots P m) {i : Seat L} (n : m.held i = none) {s y} (e : m.slot i.2 s = some y) : y.t.c ≠ i.1 :=
  fun q => by simpa [q, n] using g.held e
/-- A party that is bound to a batch holds a share under the name of its task. -/
theorem Slots.holds (g : Slots P m) {j B s} (e : m.bound j B = some s) : m.held (B.t.c, j) = some B.t.name := by
  obtain ⟨⟨y, e1, e2⟩, -⟩ := g.bound e; rw [(g.toss e1 e2).1]; exact g.held e1

/-! ## Steps -/
theorem padded_start (n : ∀ c : L.Place, 0 < L.t c) : Padded P (.start : Memory E L) :=
  ⟨fun _ _ => empty_subset _, fun _ _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun, nofun, n, nofun, nofun, fun _ _ => nofun,
    nofun, nofun⟩
/-- The part of the invariant that reads one record alone, for the record b of committee c, the machine f and a predicate
for sent. -/
structure Record (c : L.Place) (f : Option (Seat L)) (S : Input E L → Party → Prop) (b : Book (Input E L)) : Prop where
  (out : ∀ x, b.out x ⊆ b.marked ∩ x.set) (unseen : ∀ x ∉ b.seen, b.sent x = ∅ ∧ b.out x = ∅) (sent : ∀ x, ∀ j ∈ b.sent x, S x j)
  (used : ∀ x ∈ b.seen, (b.sent x).Nonempty) (synced : ∀ x ∈ b.seen, ∀ i ∈ b.marked, i ∈ b.honest Input.set x → f = some (c, i))
  (names : ¬ b.bad → ∀ x ∈ b.seen, ∀ y ∈ b.seen, x.name P = y.name P → x = y) (home : ∀ x ∈ b.seen, x.batch.t.c = c)
theorem Record.touch {c f S} {b : Book (Input E L)} (g : Record (P := P) c f S b) (x) (hc : x.batch.t.c = c) {v : Finset Party}
    (v0 : v.Nonempty) (hv : ∀ j ∈ v, S x j) {b' : Book (Input E L)} (e1 : b'.marked = b.marked)
    (e2 : ∀ y, y ∈ b'.seen ↔ y = x ∨ y ∈ b.seen)
    (e3 : b'.out = (b.touch (Input.name P) Input.set x).out) (e4 : ∀ y, b'.sent y = if y = x then v else b.sent y)
    (e5 : ¬ b'.bad → ¬ (b.touch (Input.name P) Input.set x).bad) : Record (P := P) c f S b' := by
  refine ⟨fun y => ?_, fun y n => ?_, fun y j h => ?_, fun y h => ?_, fun y h i l q => ?_, fun n y h z h' q => ?_,
    fun y h => ((e2 y).1 h).elim (· ▸ hc) (g.home y)⟩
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
theorem Record.send {c f S} {b : Book (Input E L)} (g : Record (P := P) c f S b) {x j} (hc : x.batch.t.c = c) (h : S x j) :
    Record (P := P) c f S (b.send (Input.name P) Input.set x j) :=
  g.touch x hc (insert_nonempty ..) (fun k l => (mem_insert.1 l).elim (· ▸ h) (g.sent x k)) (Book.send_marked ..) (Book.send_seen _ _ _)
    rfl (Book.send_sent _ _ _) fun n => (Book.send_bad n).1
theorem Padded.record (g : Padded P m) (w : Grows m m') (c) : Record (P := P) c m.falling (m'.Sent P) (m.book c) :=
  ⟨g.out c, g.unseen c, fun x j h => w.sent (g.sent c x j h), g.used c, g.synced c, g.names c, g.home c⟩
/-- The invariant on pads, from the records and from what is new. -/
theorem Padded.of (g : Padded P m) (w : Grows m m') (r : ∀ c, Record (P := P) c m'.falling (m'.Sent P) (m'.book c))
    (told : ∀ {j B a y}, (m'.tries j B a).told → m'.live j B a = some y →
      ((m.tries j B a).told ∧ m.live j B a = some y) ∨ j ∈ (m'.book B.t.c).sent (y.onValue P))
    (closed : ∀ {j B a y v}, (m'.tries j B a).closed = some v → m'.live j B a = some y → ((m.tries j B a).closed = some v ∧
      m.live j B a = some y) ∨ j ∈ (m'.book B.t.c).sent (y.onLock P v.1 v.2) ∧ j ∈ (m'.book B.t.c).sent (y.onResponse P v.1))
    (falling : ∀ i, m'.falling = some i → i.2 ∈ (m'.book i.1).marked) (few : ∀ c : L.Place, #(m'.book c).marked < L.t c)
    (same : m'.settled = m.settled) (keep : ∀ c B a, (m'.book c).sent (.w B a) = (m.book c).sent (.w B a))
    (fresh : ∀ c B a, .w B a ∈ (m'.book c).seen → .w B a ∈ (m.book c).seen) : Padded P m' := by
  have up {c x j} (h : j ∈ (m.book c).sent x) : j ∈ (m'.book c).sent x := (w.book c).sent x (g.seen h) h
  refine ⟨fun c => (r c).out, fun c => (r c).unseen, fun c => (r c).sent, fun c => (r c).used,
    fun a b => (told a b).elim (fun c => up (g.told c.1 c.2)) id,
    fun a b => (closed a b).elim (fun c => (g.closed c.1 c.2).imp up up) id, fun c => (r c).synced, falling, few, fun h => ?_,
    fun c B a h => same ▸ g.fresh c B a (fresh c B a h), fun c => (r c).names, fun c B a h => keep c B a ▸
      (sdiff_subset_sdiff Subset.rfl ((w.book c).out _ (fresh c B a h))).trans (g.whole c B a (fresh c B a h)), fun c => (r c).home⟩
  obtain ⟨a1, a2, a3, a4, W, a5, a6, a7⟩ := g.settled (same ▸ h)
  refine ⟨(keep ..).trans a1, a2, (sdiff_subset_sdiff Subset.rfl (w.book _).marked).trans a3, a4, W, a5, a6, fun k l => ?_⟩
  obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 (a7 k l); rw [(w.tries ..).asked v e]; rfl
theorem live_back (c : Chain m) (w : Grows m m') {j B a y} (h : (m.tries j B a).told) (e : m'.live j B a = some y) :
    m.live j B a = some y := by
  obtain ⟨y', e'⟩ := Option.isSome_iff_exists.1 (c.told h); rw [e', ← e, w.live e']
/-- A property of the records holds after the record of committee c has become b. -/
theorem books_all {c b} (p : L.Place → Book (Input E L) → Prop) (e : m'.book = update m.book c b) (new : p c b)
    (old : ∀ r ≠ c, p r (m.book r)) (r) : p r (m'.book r) := e ▸ m.booked_all (f := fun _ => b) new old r
theorem books_eq {α : Type} (φ : Book (Input E L) → α) {c b} (e : m'.book = update m.book c b) (new : φ b = φ (m.book c)) (r) :
    φ (m'.book r) = φ (m.book r) := books_all (fun r b => φ b = φ (m.book r)) e new (fun _ _ => rfl) r
theorem Padded.step (g : Padded P m) (c : Chain m) (s : Step P m m') : Padded P m' := by
  have w := s.grows g.fresh
  have r := g.record w
  have flag {k} {v : Bool} (l : (m.book k).bad → v) : Record (P := P) k m.falling (m'.Sent P) { m.book k with bad := v } :=
    { r k with names := fun n => (r k).names fun q => n (l q) }
  have one {k b} (e : m'.book = update m.book k b) (n : Record (P := P) k m'.falling (m'.Sent P) b)
      (f : ∀ i, m.falling = some i → m'.falling = some i) : ∀ k, Record (P := P) k m'.falling (m'.Sent P) (m'.book k) :=
    books_all _ e n fun k _ => { r k with synced := fun x h i l u => f _ ((r k).synced x h i l u) }
  have fall (e : m'.falling = m.falling) (i) (h : m'.falling = some i) : i.2 ∈ (m'.book i.1).marked :=
    (w.book _).marked (g.falling i (e ▸ h))
  have few {k b} (e : m'.book = update m.book k b) (n : b.marked = (m.book k).marked) (k : L.Place) : #(m'.book k).marked < L.t k :=
    books_eq (·.marked) e n k ▸ g.few k
  have plain (e : ∀ j B a, (m'.tries j B a).told = (m.tries j B a).told ∧ (m'.tries j B a).closed = (m.tries j B a).closed)
      (r : ∀ k, Record (P := P) k m'.falling (m'.Sent P) (m'.book k)) (f : ∀ i, m'.falling = some i → i.2 ∈ (m'.book i.1).marked)
      (n : ∀ k : L.Place, #(m'.book k).marked < L.t k) (e1 : m'.settled = m.settled) (e2 : ∀ k, (m'.book k).sent = (m.book k).sent)
      (e3 : ∀ k, (m'.book k).seen = (m.book k).seen) : Padded P m' :=
    g.of w r (fun a b => let a := (e ..).1 ▸ a; .inl ⟨a, live_back c w a b⟩)
      (fun a b => let a := (e ..).2 ▸ a; .inl ⟨a, live_back c w (c.closed a).1 b⟩) f n e1 (fun _ _ _ => by rw [e2]) fun _ _ _ h => e3 _ ▸ h
  have flagged {k} {v : Bool} (e : m'.book = update m.book k { m.book k with bad := v }) (e0 : m'.tries = m.tries)
      (e1 : m'.settled = m.settled) (e2 : m'.falling = m.falling) (l : (m.book k).bad → v) : Padded P m' :=
    plain (fun _ _ _ => e0 ▸ ⟨rfl, rfl⟩) (one e (e2 ▸ flag l) fun _ h => e2 ▸ h) (fall e2) (few e rfl) e1 (books_eq (·.sent) e rfl)
      (books_eq (·.seen) e rfl)
  cases s with
  | same => exact g
  | edge k | give k => exact flagged (k := k) rfl rfl rfl rfl fun h => by simp [h]
  | fix | steer =>
    refine plain (fun _ _ _ => ?_) r g.falling g.few rfl (fun _ => rfl) fun _ => rfl
    rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  | ask | emit =>
    refine plain (fun _ _ _ => ?_) r g.falling g.few rfl (fun _ => rfl) fun _ => rfl
    rw [Memory.many_tries]; split_ifs <;> exact ⟨rfl, rfl⟩
  | @settle W a l n H0 all =>
    have out {k} : Input.w W.toFixed a ∉ (m.book k).seen := fun q => by simpa [n] using g.fresh _ _ _ q
    have hon : ((m.book W.t.c).touch (Input.name P) Input.set (.w W.toFixed a)).honest Input.set (.w W.toFixed a) =
        W.t.signers \ (m.book W.t.c).marked := by
      rw [Book.honest, Book.touch_out, if_pos ⟨rfl, out⟩]; exact sdiff_inter_self_right ..
    have r' := one (b := (m.book W.t.c).all (Input.name P) Input.set (.w W.toFixed a)) rfl ((r W.t.c).touch (.w W.toFixed a) rfl H0
      (fun j h => by simpa [Memory.Sent, Input.masked, Input.batch, Input.attempt] using h)
      (Book.all_marked ..) (Book.all_seen _ _) rfl (fun y => hon ▸ Book.all_sent ..) Book.all_bad) fun _ => id
    have up {k x j} (h : j ∈ (m.book k).sent x) := (w.book k).sent x (g.seen h) h
    have seen {k x} (h : x ∈ (m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed a)) k).seen) :
        (k = W.t.c ∧ x = .w W.toFixed a) ∨ x ∈ (m.book k).seen := by
      rw [Memory.booked_apply] at h; split_ifs at h with q
      exacts [((Book.all_seen ..).1 h).imp (⟨q, ·⟩) (q ▸ ·), .inr h]
    refine ⟨fun k => (r' k).out, fun k => (r' k).unseen, fun k => (r' k).sent, fun k => (r' k).used, fun a b => up (g.told a b),
      fun a b => (g.closed a b).imp up up, fun k => (r' k).synced, fall rfl, few (k := W.t.c) rfl (Book.all_marked ..),
      fun {B a' H} h => ?_, fun k B a' h => ?_, fun k => (r' k).names, fun k B a' h => ?_, fun k => (r' k).home⟩
    · dsimp only at h ⊢
      rw [m.booked_marked (Book.all_marked ..)]
      by_cases q : B = W.toFixed ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := q
        obtain rfl : W.t.signers \ (m.book W.t.c).marked = H := by simpa using h
        exact ⟨by rw [Memory.booked_self, Book.all_sent, if_pos rfl, hon], sdiff_subset, Subset.rfl, H0, W, rfl, l, all⟩
      · rw [m.booked_all (p := fun k b => b.sent (.w B a') = (m.book k).sent (.w B a'))
          ((Book.all_sent ..).trans (if_neg fun e => q (Input.w.inj e))) fun _ _ => rfl]
        refine g.settled ?_
        by_cases q' : B = W.toFixed
        · subst q'; simpa [update_of_ne fun e => q ⟨rfl, e⟩] using h
        · simpa [update_of_ne q'] using h
    · rcases seen h with ⟨-, e⟩ | e
      · cases e; simp
      · obtain ⟨H, e⟩ := Option.isSome_iff_exists.1 (g.fresh _ _ _ e); exact Option.isSome_of_mem (w.settled _ _ H e)
    · rcases seen h with ⟨rfl, e⟩ | e
      · rw [e]; dsimp only; rw [Memory.booked_self]; exact ((Book.all_sent ..).trans (if_pos rfl)).ge
      · exact (sdiff_subset_sdiff Subset.rfl ((w.book k).out _ e)).trans ((g.whole k B a' e).trans ((w.book k).sent _ e))
  | @«unseal» j B a =>
    by_cases q : j ∈ (m.settled B a).getD ∅
    · rw [if_pos q] at plain r ⊢; exact plain (fun _ _ _ => ⟨rfl, rfl⟩) r g.falling g.few rfl (fun _ => rfl) fun _ => rfl
    · obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
      exact flagged ((if_neg q).trans e) rfl rfl rfl l
  | @tell j B a y e =>
    have i : m.input P j B a .value = some (y.onValue P) := by simp [Memory.input, e]
    obtain ⟨i1, i2, i3⟩ := c.input i
    refine g.of w (one (k := B.t.c) rfl ((r _).send (by rw [i1]) ?_) fun _ => id) (fun {k B' a' y'} h q => ?_)
      (fun {k B' a' y' v} h q => ?_) (fall rfl) (few (k := B.t.c) rfl (Book.send_marked ..)) rfl
      (fun k B' a' => books_eq (·.sent (.w B' a')) (c := B.t.c) rfl ((Book.send_sent ..).trans (if_neg nofun)) k)
      fun k B' a' => books_all (c := B.t.c) (fun k b => .w B' a' ∈ b.seen → .w B' a' ∈ (m.book k).seen) rfl
        (by exact fun h => ((Book.send_seen ..).1 h).resolve_left nofun) (fun _ _ => id) k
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
    have home : y.W.t.c = B.t.c := congrArg (·.t.c) i1
    refine g.of w (one (k := B.t.c) rfl (((r _).send (x := y.onResponse P v') home ?_).send (x := y.onLock P v' l') home ?_) fun _ => id) (fun {k B' a' y'} h q => ?_)
      (fun {k B' a' y' v} h q => ?_) (fall rfl) (few (k := B.t.c) rfl ((Book.send_marked ..).trans (Book.send_marked ..))) rfl
      (fun k B' a' => books_eq (·.sent (.w B' a')) (c := B.t.c) rfl
        ((Book.send_sent ..).trans ((if_neg nofun).trans ((Book.send_sent ..).trans (if_neg nofun)))) k)
      fun k B' a' => books_all (c := B.t.c) (fun k b => .w B' a' ∈ b.seen → .w B' a' ∈ (m.book k).seen) rfl
        (by exact fun h => ((Book.send_seen ..).1 (((Book.send_seen ..).1 h).resolve_left nofun)).resolve_left nofun) (fun _ _ => id) k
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
    refine plain (fun _ _ _ => ⟨rfl, rfl⟩) (one (b := (m.book i.1).mark i.2) rfl { r i.1 with
      out := fun x => ((r _).out x).trans (inter_subset_inter (subset_insert ..) Subset.rfl), synced := fun x h k l q => ?_ }
        fun _ h => nomatch f.1.symm.trans h) (fun _ h => by cases h; simp [Book.mark])
      (books_all (c := i.1) (fun k b => #b.marked < L.t k) rfl ((card_insert_le ..).trans_lt n) fun k _ => g.few k) rfl
      (books_eq (·.sent) (c := i.1) rfl rfl) (books_eq (·.seen) (c := i.1) rfl rfl)
    rcases mem_insert.1 l with rfl | l; exacts [rfl, nomatch f.1.symm.trans ((r _).synced x h k l q)]
  | @sync k i x f e h l =>
    have up : (m.book k).Grows ((m.book k).drop Input.set x i) := Book.grows_drop ..
    refine plain (fun _ _ _ => ⟨rfl, rfl⟩) (one (b := (m.book k).drop Input.set x i) rfl { r k with
      out := fun y => ?_, unseen := fun y n => ?_, synced := fun y n k u q => (r _).synced y n k u ?_
      names := fun n => (r k).names fun q => n (up.bad q) } fun _ => id) (fall rfl) (few (k := k) rfl rfl) rfl
      (books_eq (·.sent) (c := k) rfl rfl) (books_eq (·.seen) (c := k) rfl rfl)
    · rw [Book.drop_out]; split_ifs with q
      exacts [insert_subset (mem_inter.2 ⟨g.falling _ e, q ▸ (mem_sdiff.1 l).1⟩) (q ▸ (r k).out y), (r k).out y]
    · rw [Book.drop_out, if_neg fun q : y = x => n (q ▸ h)]; exact (r k).unseen y n
    · exact sdiff_subset_sdiff Subset.rfl (up.out y n) q
  | finish e _ all =>
    exact plain (fun _ _ _ => ⟨rfl, rfl⟩) (fun k => { r k with synced := fun x h j u q => absurd q (by
      obtain rfl := Option.some.inj (e.symm.trans ((r k).synced x h j u q)); exact all x h) }) nofun g.few rfl (fun _ => rfl) fun _ => rfl
  | _ => exact plain (fun _ _ _ => ⟨rfl, rfl⟩) r g.falling g.few rfl (fun _ => rfl) fun _ => rfl

/-! ## Commitments -/
theorem opened_start : Opened (.start : Memory E L) := ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem Grows.owns (w : Grows m m') {h} (o : m.Owns h) : m'.Owns h := o.imp
  (fun ⟨j, s, y, a, b⟩ => let ⟨y', c, _, d, _⟩ := w.slot j s y a; ⟨j, s, y', c, d ▸ b⟩) fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, w.at' b, c⟩
theorem Grows.among (w : Grows m m') {j B a} (h : j ∈ (m.settled B a).getD ∅ ∨ j ∈ (m.book B.t.c).marked) :
    j ∈ (m'.settled B a).getD ∅ ∨ j ∈ (m'.book B.t.c).marked := h.imp (fun h => by
  cases e : m.settled B a with
  | none => simp [e] at h
  | some H => rw [w.settled _ _ H e]; rwa [e] at h) (@(w.book _).marked _)
/-- A step that makes no commitment, where the handle h may get an opener or be opened. -/
theorem Opened.of (g : Opened m) (w : Grows m m') (slot : ∀ j s y', m'.slot j s = some y' → ∃ y, m.slot j s = some y ∧ y.no = y'.no ∧
      (y'.l.isSome → y.l.isSome ∨ ∀ h, handle none y.no = some h → m'.opened h))
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (opener : ∀ h, (m'.opener h).isSome → (m.opener h).isSome ∨ m.Owns h ∧ (h.1 = none → m'.opened h))
    (opened : ∀ h, m'.opened h → (m'.opener h).isSome ∧ (m.opened h ∨ (∀ j s y, m'.slot j s = some y → handle none y.no = some h →
      y.l.isSome ∨ j ∈ (m'.book y.t.c).marked) ∧
      ∀ j B a u, m.at' j B a = some u → u.2.1 = h → j ∈ (m.settled B a).getD ∅ ∨ j ∈ (m.book B.t.c).marked))
    (bare : ∀ i : Seat L, i.2 ∈ (m'.book i.1).marked → m'.falling ≠ some i → m.Bare i) : Opened m' := by
  refine ⟨fun h o => (opened h o).1, fun h o => w.owns ((opener h o).elim (g.owns h) (·.1)), fun {j s y' h} e q => ?_,
    fun e o => w.among (((opened _ o).2.imp (g.w (at' _ _ _ _ e)) fun c => c.2 _ _ _ _ (at' _ _ _ _ e) rfl).elim id id),
    fun j l n => ⟨fun s y' e k h q => ?_, fun B a u e k => w.opened _ ((bare j l n).2 B a u (at' _ _ _ _ e) k)⟩⟩
  · obtain ⟨y, e', n, l⟩ := slot _ _ _ e
    obtain ⟨c1, c2, c3⟩ := g.coin e' (n ▸ q)
    obtain ⟨z, z1, z0, -, -, z2, -⟩ := w.slot _ _ y e'
    obtain rfl : y' = z := Option.some.inj (e.symm.trans z1)
    refine ⟨fun o => (opener h o).elim (fun c => w.opened _ (c1 c)) fun c => c.2 (handle_eq q).1,
      fun o => (l o).elim (fun c => w.opened _ (c2 c)) fun c => c h (n ▸ q),
      fun o => (opened h o).2.elim (fun c => (c3 c).imp (fun d => ?_) fun d => z0 ▸ (w.book _).marked d) fun c => c.1 _ _ _ e q⟩
    obtain ⟨l, d⟩ := Option.isSome_iff_exists.1 d; exact Option.isSome_of_mem (z2 l d)
  · obtain ⟨y, e', n', -⟩ := slot _ _ _ e
    obtain ⟨z, z1, z0, -⟩ := w.slot _ _ y e'
    obtain rfl : y' = z := Option.some.inj (e.symm.trans z1)
    exact w.opened _ ((bare j l n).1 s y e' (z0 ▸ k) h (n' ▸ q))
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
      (y.l.isSome → y'.l.isSome ∨ ∀ h, handle none y'.no = some h → m'.opened h) := ⟨y, e, rfl, .inl⟩
  have plain (e1 : m'.slot = m.slot) (e2 : ∀ j B a, m'.at' j B a = m.at' j B a) (e3 : m'.opener = m.opener) (e4 : m'.opened = m.opened)
      (e5 : ∀ k, (m'.book k).marked = (m.book k).marked) (e6 : m'.falling = m.falling) : Opened m' :=
    g.of w (e1 ▸ same) (fun _ _ _ _ h => e2 .. ▸ h) (fun _ h => .inl (e3 ▸ h)) (fun h o => ⟨e3 ▸ g.opened h (e4 ▸ o), .inl (e4 ▸ o)⟩)
      fun i l n => g.bare i (e5 _ ▸ l) (e6 ▸ n)
  have free {c j} {k : Seat L} (f : m.Free c j) (l : k.2 ∈ (m.book k.1).marked) (e : k.2 = j) : c ≠ k.1 := fun d => f.2 (d ▸ e ▸ l)
  cases s with
  | same => exact g
  | edge k | give k => exact plain rfl (fun _ _ _ => rfl) rfl rfl (books_eq (·.marked) (c := k) rfl rfl) rfl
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
      fun k l n => ⟨fun s' y e' => ?_, fun B a u e' => (g.bare k l n).2 B a u (at' e')⟩⟩
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
      exacts [⟨fun o => absurd o (new q'), nofun, fun o => absurd (g.opened _ o) (new q')⟩, g.coin u q']
    · exact (slot_cases e').elim (fun c d => absurd d (c.2.2 ▸ free f l c.1)) fun c => (g.bare k l n).1 s' y c.2
  | @reveal j s y h l o e q f =>
    refine g.of w (fun k s' y' e' => ?_) (fun _ _ _ _ u => (at'_slot (y' := { y with l := some l }) e rfl).symm.trans u)
      (upd_some ⟨.inl ⟨j, s, y, e, q⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => ?_, fun _ _ _ _ b d => absurd d (at'_kind b q)⟩) g.bare
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
      exacts [⟨y, e, rfl, fun _ => .inr fun h' q' => Option.some.inj (q.symm.trans q') ▸ update_self ..⟩, same _ _ _ u]
    · rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨n, u⟩; exacts [.inl rfl, absurd (G.slots.coin_inj u e q' q) n]
  | toss coin blocks e =>
    refine g.of w (fun k s' y' e' => ?_) (fun _ _ _ _ u => (at'_slot e (by rfl)).symm.trans u) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩)
      g.bare
    rcases slot_cases e' with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨_, e, rfl, .inl⟩, same _ _ _ u]
  | bind =>
    refine g.of w same (fun k B' a u h => ?_) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩) g.bare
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
      fun k l n => ⟨(g.bare k l n).1, fun B' a' u e => (old e).elim (fun c d => absurd d (c.2.1 ▸ free f l c.1))
        ((g.bare k l n).2 B' a' u)⟩⟩
    subst a1 a2 a3
    rcases g.owns _ (g.opened _ o) with ⟨k, s', z, a, b⟩ | ⟨k, B', a', u, b, d⟩
    · exact absurd rfl (at'_kind e b)
    · obtain ⟨rfl, rfl, rfl⟩ := at'_inj S C (w.at' b) e d; simp [(at'_data b).2.2.2.2] at n
  | ask | emit => exact plain rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl (fun _ => rfl) rfl
  | @settle W => exact plain rfl (fun _ _ _ => rfl) rfl rfl (books_eq (·.marked) (c := W.t.c) rfl (Book.all_marked ..)) rfl
  | @bare j s y h o e q f =>
    refine g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inl ⟨j, s, y, e, q⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => .inr ?_, fun _ _ _ _ b d => absurd d (at'_kind b q)⟩) g.bare
    obtain ⟨rfl, rfl⟩ := G.slots.coin_inj e' e q' q
    cases e.symm.trans e'; exact G.pads.falling _ f
  | @«unseal» j B a u h c o e _ l =>
    have mk (k) : ((if j ∈ (m.settled B a).getD ∅ then m.book else m.reads P j B a) k).marked = (m.book k).marked := by
      split_ifs; exacts [rfl, m.reads_marked ..]
    refine g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun _ => update_self ..⟩)
      (g.opens ⟨fun k s' z e' q' => absurd rfl (at'_kind e q'), fun _ _ _ _ b d => ?_⟩) fun k l => g.bare k (mk _ ▸ l)
    obtain ⟨rfl, rfl, rfl⟩ := at'_inj G.slots G.chain b e d; exact l.imp id (G.pads.falling _)
  | @fetch j B a u h c r e =>
    exact g.of w same (fun _ _ _ _ => id) (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩)
      (fun h o => ⟨upd_keep (g.opened h o), .inl o⟩) g.bare
  | @steer j B a u h c r o p e =>
    exact g.of w same (fun _ _ _ _ u => (at'_put (m := { m with opener := update m.opener h (some r) }) (by rfl)).symm.trans u)
      (upd_some ⟨.inr ⟨j, B, a, _, e, rfl⟩, fun d => absurd d (at'_w e)⟩) (fun h o => ⟨upd_keep (g.opened h o), .inl o⟩) g.bare
  | @tell j B a =>
    exact plain rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j B a with told := true }) rfl) rfl rfl
      (books_eq (·.marked) (c := B.t.c) rfl (Book.send_marked ..)) rfl
  | @close j B a _ v' l' =>
    exact plain rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j B a with closed := some (v', l') }) rfl) rfl rfl
      (books_eq (·.marked) (c := B.t.c) rfl ((Book.send_marked ..).trans (Book.send_marked ..))) rfl
  | @mark i f =>
    refine g.of w same (fun _ _ _ _ => id) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩) fun k l q => g.bare k ?_ (f.1 ▸ nofun)
    dsimp only at l; rw [Memory.booked_apply] at l; split_ifs at l with d
    exacts [d ▸ (mem_insert.1 l).resolve_left fun c => q (congrArg some (Prod.ext d c).symm), l]
  | @sync k => exact plain rfl (fun _ _ _ => rfl) rfl rfl (books_eq (·.marked) (c := k) rfl rfl) rfl
  | @finish i e b =>
    refine g.of w same (fun _ _ _ _ => id) (fun _ => .inl) (fun h o => ⟨g.opened h o, .inl o⟩) fun k l _ => ?_
    by_cases c : k = i; exacts [c ▸ b, g.bare k l fun d => c (Option.some.inj (d.symm.trans e))]
  | _ => exact plain rfl (fun _ _ _ => rfl) rfl rfl (fun _ => rfl) rfl
theorem good_start (n : ∀ c : L.Place, 0 < L.t c) : Good P (.start : Memory E L) :=
  ⟨slots_start, chain_start, padded_start n, opened_start⟩
theorem Good.grows (G : Good P m) (s : Step P m m') : Grows m m' := s.grows G.pads.fresh
end Graupel.Reshare.Moves.Wide

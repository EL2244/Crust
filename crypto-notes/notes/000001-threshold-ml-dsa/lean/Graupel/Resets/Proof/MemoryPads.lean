import Graupel.Resets.Proof.MemorySlots
/-! # Invariants of the rules' memory: the record on pads -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
variable {E : Evaluator} {P : Setting E} {m m' : Memory E}

theorem live_data {z : Spot E} {y} (e : m.live z = some y) : y.j = z.j ∧ y.B = z.W.toFixed ∧ y.a = z.a ∧ y.W = z.W ∧ y.o = z.o ∧
    (m.bound (z.j, z.W.toFixed)).isSome ∧ m.steered z = some (some y.pick) := by
  obtain ⟨u, p, e1, e2, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨a, b, c, ⟨_, d⟩, -⟩ := at'_data e1
  exact ⟨a, b, c, rfl, rfl, Option.isSome_of_mem d, e2⟩
theorem Good.honest (G : Good P m) {z : Spot E} {y} (e : m.live z = some y) : z.j ∈ P.honest y.W.t.signers := by
  obtain ⟨-, -, -, w, -, b, -⟩ := live_data e
  obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 b
  exact w ▸ (G.signer q).1
theorem live_back (G : Good P m) (w : Grows m m') {z y} (h : (m.told z).isSome) (e : m'.live z = some y) : m.live z = some y := by
  obtain ⟨y', e'⟩ := Option.isSome_iff_exists.1 (G.chain.told h); rw [e', ← e, w.live e']
theorem Grows.sends (w : Grows m m') {j x} (h : m.Sent P j x) : m'.Sent P j x := by
  cases x with
  | w B a => exact w.settled.isSome h
  | value => obtain ⟨y, a, b, c⟩ := h; exact ⟨y, w.live a, b, w.told.isSome c⟩
  | lock => obtain ⟨y, a, l, d, b, c⟩ := h; exact ⟨y, w.live a, l, d, b, w.closed.isSome c⟩
  | response => obtain ⟨y, a, b, c⟩ := h; exact ⟨y, w.live a, b, w.closed.isSome c⟩
theorem Padded.seen (g : Padded P m) {x j} (h : j ∈ m.book.sent x) : x ∈ m.book.seen :=
  by_contra fun n => by simp [g.unseen x n] at h
/-- The part of the invariant that reads the record alone, with a predicate S for the senders. -/
structure Record (P : Setting E) (S : Party → Input E → Prop) (b : Book (Input E)) : Prop where
  (calm : ¬ b.bad) (marked : b.marked = ∅) (out : ∀ x, b.out x = ∅) (unseen : ∀ x ∉ b.seen, b.sent x = ∅)
  (sent : ∀ x, ∀ j ∈ b.sent x, j ∈ P.among x ∧ S j x) (used : ∀ x ∈ b.seen, (b.sent x).Nonempty)
  (names : ∀ x ∈ b.seen, ∀ y ∈ b.seen, x.name P = y.name P → x = y)
  once : ∀ x y, x ∈ b.seen ∧ P.among x ⊆ b.sent x → y ∈ b.seen ∧ P.among y ⊆ b.sent y → x.batch = y.batch → x.attempt = y.attempt →
    x.masked = y.masked → x = y
theorem Padded.record (g : Padded P m) (w : Grows m m') : Record P (m'.Sent P) m.book :=
  ⟨g.calm, g.marked, g.out, g.unseen, fun x j h => (g.sent x j h).imp_right w.sends, g.used, g.names, g.once⟩
/-- The signers v have sent on x, whose name is free, and x is no second closed input of its kind. -/
theorem Record.put {S} {b b' : Book (Input E)} (g : Record P S b) (x) {v : Finset Party} (v0 : v.Nonempty)
    (hv : ∀ j ∈ v, j ∈ P.among x ∧ S j x) (free : ¬ ∃ y ∈ b.seen, y ≠ x ∧ y.name P = x.name P)
    (lone : P.among x ⊆ v → ∀ y ∈ b.seen, y.batch = x.batch → y.attempt = x.attempt → y.masked = x.masked → P.among y ⊆ b.sent y → y = x)
    (e0 : ¬ b'.bad) (e1 : b'.marked = b.marked) (e2 : ∀ y, y ∈ b'.seen ↔ y = x ∨ y ∈ b.seen)
    (e3 : b'.out = (b.touch (Falls.Wide.Input.name P) P.among x).out) (e4 : ∀ y, b'.sent y = if y = x then v else b.sent y) :
    Record P S b' := by
  simp only [not_exists, not_and] at free
  refine ⟨e0, e1.trans g.marked, fun y => ?_, fun y n => ?_, fun y j h => ?_, fun y h => ?_, fun y h z h' q => ?_, fun y z h h' a c d => ?_⟩
  · rw [e3, Book.touch_out, g.marked, g.out, empty_inter, ite_self]
  · rw [e2, not_or] at n; rw [e4, if_neg n.1]; exact g.unseen y n.2
  · rw [e4] at h; split_ifs at h with c; exacts [c ▸ hv j h, g.sent y j h]
  · rw [e4]; split_ifs with c; exacts [v0, g.used y (((e2 y).1 h).resolve_left c)]
  · rcases (e2 y).1 h with rfl | u <;> rcases (e2 z).1 h' with rfl | u'
    exacts [rfl, by_contra fun c => free z u' (Ne.symm c) q.symm, by_contra fun c => free y u c q, g.names y u z u' q]
  · rw [e2, e4] at h h'
    by_cases p : y = x <;> by_cases p' : z = x
    · rw [p, p']
    · rw [if_pos p] at h; rw [if_neg p'] at h'; subst p
      exact absurd (lone h.2 z (h'.1.resolve_left p') a.symm c.symm d.symm h'.2) p'
    · rw [if_neg p] at h; rw [if_pos p'] at h'; subst p'
      exact absurd (lone h'.2 y (h.1.resolve_left p) a c d h.2) p
    · rw [if_neg p] at h; rw [if_neg p'] at h'
      exact g.once y z ⟨h.1.resolve_left p, h.2⟩ ⟨h'.1.resolve_left p', h'.2⟩ a c d
theorem Record.touch {S} {b : Book (Input E)} (g : Record P S b) {x} (free : ¬ ∃ y ∈ b.seen, y ≠ x ∧ y.name P = x.name P) :
    (b.touch (Falls.Wide.Input.name P) P.among x).bad = false := by
  rw [← Bool.not_eq_true, Book.touch_bad]
  rintro (c | ⟨c, y, u, e⟩)
  exacts [g.calm c, free ⟨y, u, fun q => c (q ▸ u), e⟩]
theorem Record.send {S} {b : Book (Input E)} (g : Record P S b) {x j} (h : j ∈ P.among x ∧ S j x) (new : j ∉ b.sent x)
    (free : ¬ ∃ y ∈ b.seen, y ≠ x ∧ y.name P = x.name P) (lone : (P.among x).erase j ⊆ b.sent x → ¬ ∃ y ∈ b.seen, y ≠ x ∧
      y.batch = x.batch ∧ y.attempt = x.attempt ∧ y.masked = x.masked ∧ P.among y ⊆ b.sent y) :
    Record P S (b.send (Falls.Wide.Input.name P) P.among x j) :=
  g.put x (insert_nonempty ..) (fun k l => (mem_insert.1 l).elim (· ▸ h) (g.sent x k)) free
    (fun all y u a c d e => by_contra fun n => lone (subset_insert_iff.1 all) ⟨y, u, n, a, c, d, e⟩)
    (by simp [Book.send, g.touch free, g.marked, h.1, new]) (Book.send_marked ..) (Book.send_seen _ _ _) rfl (Book.send_sent _ _ _)
theorem Padded.step (G : Good P m) (s : Step P m m') : Padded P m' := by
  have g := G.pads; have w := G.grows s; have r := g.record w
  have up {x j} (h : j ∈ m.book.sent x) : j ∈ m'.book.sent x := w.book.sent x (g.seen h) h
  have of (r : Record P (m'.Sent P) m'.book)
      (told : ∀ {z y}, (m'.told z).isSome → m'.live z = some y → (m.told z).isSome ∨ z.j ∈ m'.book.sent (y.onValue P))
      (closed : ∀ {z v' y l'}, (m'.closed (z, v')).isSome → m'.live z = some y → v' z.a = some l' → (m.closed (z, v')).isSome ∨
        z.j ∈ m'.book.sent (y.onLock P v' l') ∧ z.j ∈ m'.book.sent (y.onResponse P v'))
      (e : m'.settled = m.settled ∧ m'.count = m.count) (keep : ∀ B a, m'.book.sent (.w B a) = m.book.sent (.w B a)) : Padded P m' :=
    ⟨r.calm, r.marked, r.out, r.unseen, r.sent, r.used, fun a b => (told a b).elim (fun c => up (g.told c (live_back G w c b))) id,
      fun a b l => (closed a b l).elim (fun c => (g.closed c (live_back G w (G.chain.closed c).1 b) l).imp up up) id,
      fun h => let ⟨a1, a2, a3, a4, a5, a6⟩ := g.settled (e.1 ▸ h)
        ⟨a1, a2, w.born a3, a4, fun k l => w.asked.isSome (a5 k l), (keep ..).trans a6⟩, r.names, r.once, e.1 ▸ e.2 ▸ g.count⟩
  cases s with
  | @settle W a l H0 all n born cap free =>
    have out : Falls.Wide.Input.w W.toFixed a ∉ m.book.seen := fun q => by simpa [n] using g.fresh q
    have hon : (m.book.touch (Falls.Wide.Input.name P) P.among (.w W.toFixed a)).honest P.among (.w W.toFixed a) =
        P.honest W.t.signers := by rw [Book.honest, Book.touch_out, g.marked, g.out, empty_inter, ite_self, sdiff_empty]; rfl
    have r' := r.put (b' := m.book.all (Falls.Wide.Input.name P) P.among (.w W.toFixed a)) (.w W.toFixed a) H0
      (fun j h => ⟨h, upd_isSome.2 (.inl rfl)⟩) free
      (fun _ y u a b c _ => by cases y <;> first | (cases a; cases b; rfl) | cases c)
      (by simp [Book.all, r.touch free, out, hon, H0.ne_empty]) (Book.all_marked ..) (Book.all_seen _ _) rfl fun y => hon ▸ Book.all_sent ..
    obtain ⟨-, L, nd, len, mem⟩ := g.count
    refine ⟨r'.calm, r'.marked, r'.out, r'.unseen, r'.sent, r'.used, fun a b => up (g.told a b), fun a b l => (g.closed a b l).imp up up,
      fun {B a' W'} h => ?_, r'.names, r'.once, cap, (W.toFixed, a) :: L, List.nodup_cons.2 ⟨fun u => by simpa [n] using (mem _).1 u, nd⟩,
      congrArg (· + 1) len, fun z => by rw [List.mem_cons, mem]; exact upd_isSome.symm⟩
    dsimp only; rw [Book.all_sent]
    rcases upd_cases h with ⟨q, rfl⟩ | ⟨q, h⟩
    · cases q; exact ⟨rfl, l, born, H0, all, (if_pos rfl).trans hon⟩
    · rw [if_neg fun e => q (by cases e; rfl)]; exact g.settled h
  | @tell z y v n e free =>
    obtain ⟨-, -, ya, yW, yo, -⟩ := live_data e
    have spot : (⟨z.j, y.W, y.o, y.a⟩ : Spot E) = z := by rw [ya, yW, yo]
    refine of (r.send ⟨G.honest e, y, spot.symm ▸ w.live e, rfl, spot.symm ▸ Option.isSome_of_mem (update_self z (some v) m.told)⟩ (fun q => ?_)
      (fun q => free (.inl q)) fun a q => free (.inr ⟨a, q⟩)) (fun {z' y'} h q => (upd_isSome.1 h).symm.imp_right ?_) (fun h _ _ => .inl h)
      ⟨rfl, rfl⟩ fun _ _ => (Book.send_sent ..).trans (if_neg nofun)
    · obtain ⟨_, -, -, c⟩ := (g.sent _ _ q).2; simp [spot, n] at c
    · rintro rfl
      obtain rfl : y = y' := Option.some.inj ((w.live e).symm.trans q)
      exact (Book.send_sent ..).trans (if_pos rfl) ▸ mem_insert_self ..
  | @close z v' y l' v f n e l t free free' =>
    obtain ⟨-, -, ya, yW, yo, -⟩ := live_data e
    have spot : (⟨z.j, y.W, y.o, y.a⟩ : Spot E) = z := by rw [ya, yW, yo]
    have r1 := r.send (x := y.onResponse P v') (j := z.j) ⟨G.honest e, y, spot.symm ▸ w.live e, rfl, spot.symm ▸ upd_isSome.2 (.inl rfl)⟩
      (fun q => by obtain ⟨_, -, -, c⟩ := (g.sent _ _ q).2; simp [spot, n] at c) (fun q => free (.inl q)) fun a q => free (.inr ⟨a, q⟩)
    have same (x) (d : x.masked = .lock) : (m.book.send (Falls.Wide.Input.name P) P.among (y.onResponse P v') z.j).sent x = m.book.sent x :=
      (Book.send_sent ..).trans (if_neg (by rintro rfl; cases d))
    refine of (r1.send ⟨G.honest e, y, spot.symm ▸ w.live e, l', ya ▸ l, rfl, spot.symm ▸ upd_isSome.2 (.inl rfl)⟩ (fun q => ?_) ?_ ?_)
      (fun h _ => .inl h) (fun {z' v'' y' l''} h q l2 => (upd_isSome.1 h).symm.imp_right fun d => ?_) ⟨rfl, rfl⟩
      fun _ _ => (Book.send_sent ..).trans ((if_neg nofun).trans ((Book.send_sent ..).trans (if_neg nofun)))
    · rw [same _ rfl] at q; obtain ⟨_, -, _, -, -, c⟩ := (g.sent _ _ q).2; simp [spot, n] at c
    · rintro ⟨x, u, a, b⟩
      rcases (Book.send_seen ..).1 u with rfl | u; exacts [(nomatch (Prod.mk.inj b).1), free' (.inl ⟨x, u, a, b⟩)]
    · rintro all ⟨x, u, a, b, c, d, k⟩
      rw [same _ rfl] at all; rw [same x d] at k
      rcases (Book.send_seen ..).1 u with rfl | u; exacts [(nomatch d), free' (.inr ⟨all, x, u, a, b, c, d, k⟩)]
    · cases d
      obtain rfl : y = y' := Option.some.inj ((w.live e).symm.trans q)
      cases l.symm.trans l2
      simp [Memory.send, Book.send_sent, Falls.Wide.Live.onLock, Falls.Wide.Live.onResponse]
  | _ => exact of r (fun h _ => .inl h) (fun h _ _ => .inl h) ⟨rfl, rfl⟩ fun _ _ => rfl
end Graupel.Resets.Wide

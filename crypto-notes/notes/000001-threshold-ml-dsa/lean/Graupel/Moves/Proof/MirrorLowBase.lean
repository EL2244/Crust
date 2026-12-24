import Graupel.Adaptive.Whole.Proof.MirrorLowBase
import Graupel.Moves.Proof.MirrorInv
/-! # Across resharing: the state below front: a rule for one step, the records on pads and the record of the gate -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror.World (edge_inj show_sent)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows Step at'_inj at'_kind at'_data)
variable {E : Evaluator} {L : Line} {kem : Kem}
namespace World
variable {G : World E L kem} {l : List (Hashed E L)} {A : Set (Digest × Attempt)} {C : PrfInput → Prop} {m m' : Memory E L} {b b' : Base L}

/-- o is the opener of the commitment with the handle k. -/
def Item (G : World E L kem) (m : Memory E L) (k : Handle) (o : Opener) : Prop :=
  (∃ j s y, m.slot j s = some y ∧ handle none y.no = some k ∧ o = G.D.opC y.t.c j s (G.P.tid y.t)) ∨
    ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = k ∧ o = G.D.opW B.t.c j u.1.s (B.rid G.P) a
theorem Low.item (h : G.Low l A C m b) {k o} (e : m.opener k = some o) : G.Item m k o :=
  (h.good.seals.owns k (Option.isSome_of_mem e)).imp (fun ⟨j, s, y, a, c⟩ => ⟨j, s, y, a, c, h.coin j s y a k c o e⟩)
    fun ⟨j, B, a, u, d, c⟩ => ⟨j, B, a, u, d, c, h.opener j B a u d o (c ▸ e)⟩
theorem Sent.up (g : Grows m m') {j W} (h : Sent m j W) : Sent m' j W :=
  ⟨h.1, fun a u => ⟨took_up g (h.2 a u).1, (g.tries ..).sent (h.2 a u).2⟩⟩
theorem Low.view (h : G.Low l A C m b) {j B a W} (e : took m j B a = some W) : G.HasView l W := by
  obtain ⟨w, e', q⟩ := Option.map_eq_some_iff.1 e; exact q ▸ (h.asked j B a w e').1
theorem Low.at' (h : G.Low l A C m b) {j B a W} (e : took m j B a = some W) : ∃ u, m.at' j B a = some u := by
  obtain ⟨w, e', -⟩ := Option.map_eq_some_iff.1 e; exact (h.good.chain.asked e').2.2.2.1.imp fun _ u => u.1
theorem put_steered {j B a y} (e : y.steered = (m.tries j B a).steered) (k B' a') :
    ((m.put j B a y).tries k B' a').steered = (m.tries k B' a').steered := by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact e, rfl]
theorem many_steered {j B I f} (e : ∀ y, (f y).steered = y.steered) (k B' a') :
    ((m.many j B I f).tries k B' a').steered = (m.tries k B' a').steered := by
  rw [Memory.many_tries]; split_ifs; exacts [e _, rfl]
/-- The invariant after a step, from what is new. -/
theorem Low.of (h : G.Low l A C m b) (s : Step G.P m m') (flags : m'.bad = false ∧ (∀ c, (m'.book c).bad = false) ∧ b'.gate.bad = false)
    (tasks : ∀ t ∈ m'.tasks, t ∈ m.tasks ∨ G.HasTask l t ∧ ∀ k ∈ t.signers, k.val < L.n t.c := by exact fun _ => .inl)
    (bound : ∀ j B, (m'.bound j B).isSome → (m.bound j B).isSome ∨ G.HasBatch l B := by exact fun _ _ => .inl)
    (asked : ∀ j B a, ∀ w ∈ (m'.tries j B a).asked, w ∈ (m.tries j B a).asked ∨
      G.HasView l w.1 ∧ w.1.μ = G.D.mu G.P.T.pk w.2 ∧ (B.rid G.P, a) ∈ A := by exact fun _ _ _ _ => .inl)
    (opener : ∀ k, ∀ o ∈ m'.opener k, o ∈ m.opener k ∨ G.Item m k o := by exact fun _ _ => .inl)
    (count : (m'.count = m.count ∧ m'.settled = m.settled) ∨ ∃ B a, m.settled B a = none ∧ m'.count = m.count + 1 ∧
      B.t.signers ∩ (m.book B.t.c).marked ⊆ (m'.book B.t.c).out (.w B a) ∧ m'.settled = update m.settled B (update (m.settled B) a
        (some (B.t.signers \ (m.book B.t.c).marked))) := by exact .inl ⟨rfl, rfl⟩)
    (seen : ∀ c, ∀ x ∈ (m'.book c).seen, x ∈ (m.book c).seen ∨ G.HasInput l x := by exact fun _ _ => .inl)
    (mus : ∀ μ ∈ m'.mus, μ ∈ m.mus ∨ ∃ W : Content E L, ∃ a, ∃ H ∈ m'.settled W.toFixed a, μ = W.μ ∧
      ∀ k ∈ H, took m k W.toFixed a = some W := by exact fun _ => .inl)
    (freed : ∀ μ ∈ m'.freed, μ ∈ m.freed ∨ ∃ W o v' a ct halves l', μ = W.μ ∧ .lock W o v' a ct halves ∈ (m'.book W.t.c).seen ∧
      v' a = some l' ∧ ∀ k ∈ W.t.signers \ (m'.book W.t.c).marked, k ∈ (m'.book W.t.c).sent (.lock W o v' a ct halves) ∧
        ∃ y ∈ m'.live k W.toFixed a, G.frees y l' := by exact fun _ => .inl)
    (shown : ∀ i, Shown m i → m'.falling ≠ some i := by exact fun _ u => u.2)
    (sent : b.gate.sent ⊆ b'.gate.sent ∧ ∀ z ∈ b'.gate.sent, z ∈ b.gate.sent ∨ ∃ W : Content E L, W.view G.P = z.1 ∧ Sent m' z.2 W := by
      exact ⟨List.Subset.refl _, fun _ => .inl⟩)
    (star : ∀ d i, ∀ y ∈ b'.gate.star d i, y ∈ b.gate.star d i ∨ (∃ W : Content E L, ∃ s ∈ m'.bound i W.toFixed, W.view G.P = d ∧
      Sent m' i W ∧ y = (W.t.signers, fun a => if a ∈ W.I then some (G.D.opW W.t.c i s (W.rid G.P) a) else none)) ∧
      ∀ j ∈ y.1.erase i, Taken C b' (Gate.edgeOf d i j) := by exact fun _ _ _ => .inl)
    (read : ∀ e, b'.gate.read e → b.gate.read e ∨ G.Known l m b e ∧ Taken C b' e := by exact fun _ => .inl)
    (free : (∀ d j a, (b.gate.freed d j a).isSome → (b'.gate.freed d j a).isSome) ∧ ∀ d j a, ∀ o ∈ b'.gate.freed d j a,
      o ∈ b.gate.freed d j a ∨ ∃ W : Content E L, W.view G.P = d ∧ took m j W.toFixed a = some W ∧ ∃ u ∈ m.at' j W.toFixed a,
        m'.opened u.2.1 ∧ o = G.D.opW W.t.c j u.1.s (W.rid G.P) a := by exact ⟨fun _ _ _ => id, fun _ _ _ _ => .inl⟩)
    (frees : ∀ j B a W, took m' j B a = some W → ∀ u ∈ m'.at' j B a, m'.opened u.2.1 →
      (took m j B a = some W ∧ m.opened u.2.1) ∨ (b'.gate.freed (W.view G.P) j a).isSome := by exact fun _ _ _ _ t _ _ o => .inl ⟨t, o⟩)
    (picked : ∀ j B a, ∀ p ∈ (m'.tries j B a).steered, p ∈ (m.tries j B a).steered ∨
      ∃ w ∈ (m.tries j B a).asked, ∃ r, G.D.steered G.P j w.1 a p.1 r = some p.2 := by first
        | exact fun _ _ _ _ => .inl
        | exact fun _ _ _ _ u => .inl ((put_steered (by rfl) ..).symm.trans u)
        | exact fun _ _ _ _ u => .inl ((many_steered (by exact fun _ => rfl) ..).symm.trans u))
    (values : (∀ e, (b.values e).isSome → (b'.values e).isSome) ∧ ∀ e, (b'.values e).isSome → (b.values e).isSome ∨
      ∃ (W : Content E L) (j k : Party) (a : Attempt), W.view G.P = e.2.1 ∧ e.1 = (min j k, max j k) ∧
        k ∈ (m.book W.t.c).marked ∧ took m j W.toFixed a = some W := by exact ⟨fun _ => id, fun _ => .inl⟩)
    (fallen : (b'.r = b.r ∧ ∀ c, (m'.book c).marked = (m.book c).marked) ∨ ∀ c, b'.r.fallen c = (m'.book c).marked := by
      exact .inl ⟨rfl, fun _ => rfl⟩) :
    G.Low l A C m' b' := by
  have g := h.good.step s; have w := h.good.grows s
  have item {k o} (e : o ∈ m'.opener k) : G.Item m k o := (opener k o e).elim h.item id
  have known {e} (u : G.Known l m b e) : G.Known l m' b' e :=
    have up {i} (v : Shown m i) : Shown m' i := ⟨(w.book _).marked v.1, shown i v⟩
    u.imp (fun ⟨W, a, c, d⟩ => ⟨W, a, c, d.imp up up⟩) fun ⟨k, a, c⟩ => ⟨k, a, sent.1 c⟩
  have taken {e} (u : Taken C b e) : Taken C b' e := u.imp_right (values.1 e)
  refine ⟨g, fun t u => (tasks t u).elim (h.tasks t) id, fun j B u => (bound j B u).elim (h.bound j B) id,
    fun j B a y u => (asked j B a y u).elim (h.asked j B a y) id, fun j z y u k q o e => ?_, fun j B a u q o e => ?_, ?_, flags,
    fun c x u => (seen c x u).elim (h.seen c x) id, fun B a H u => ?_, fun μ u => ?_, fun μ u => ?_,
    fun z u => ?_, fun d i y u => ?_, fun e u => known ((read e u).elim (h.read e) (·.1)), fun d j a o u => ?_, fun j B a W t u q o => ?_,
    fun j B a p u => ((picked j B a p u).elim (h.picked j B a p) id).imp fun _ v => ⟨(w.tries ..).asked _ v.1, v.2⟩,
    fun e u => (read e u).elim (fun v => taken (h.taken e v)) (·.2),
    fun d k y u j v => (star d k y u).elim (fun q => taken (h.ahead d k y q j v)) (·.2 j v), fun e u => ?_,
    fallen.elim (fun q c => by rw [q.1, q.2, h.fallen]) id⟩
  · rcases item e with ⟨j', z', y', a, c, d⟩ | ⟨_, _, _, _, a, c, -⟩
    · obtain ⟨y'', d', f, n, -⟩ := w.slot _ _ _ a
      obtain ⟨rfl, rfl⟩ := g.slots.coin_inj u d' q (n ▸ c)
      obtain rfl : y = y'' := Option.some.inj (u.symm.trans d')
      exact f ▸ d
    · exact absurd c (at'_kind a q)
  · rcases item e with ⟨_, _, _, -, c, -⟩ | ⟨j', B', a', u', a, c, d⟩
    · exact absurd rfl (at'_kind q c)
    · obtain ⟨rfl, rfl, rfl⟩ := at'_inj g.slots g.chain (w.at' a) q c
      obtain rfl : u' = u := Option.some.inj ((w.at' a).symm.trans q)
      exact d
  · obtain ⟨K, n, e, f⟩ := h.count
    have up (z) (u : z ∈ K) : (m'.settled z.1 z.2).isSome :=
      let ⟨H, q⟩ := Option.isSome_iff_exists.1 (f z u); Option.isSome_of_mem (w.settled _ _ H q)
    rcases count with c | ⟨B, a, c1, c2, -, c3⟩
    · exact ⟨K, n, e.trans c.1.symm, up⟩
    · exact ⟨(B, a) :: K, List.nodup_cons.2 ⟨fun u => by simpa [c1] using f _ u, n⟩, by simp [e, c2],
        List.forall_mem_cons.2 ⟨by simp [c3], up⟩⟩
  · have old (u : H ∈ m.settled B a) : B.t.signers \ H ⊆ (m'.book B.t.c).out (.w B a) := by
      obtain ⟨e, -, -, ⟨k, q⟩, -⟩ := h.good.pads.settled u
      exact (h.gone B a H u).trans ((w.book _).out _ (h.good.pads.seen (e ▸ q)))
    rcases count with c | ⟨B', a', -, -, c2, c3⟩
    · exact old (c.2 ▸ u)
    · rw [c3] at u
      by_cases q : B = B'
      · subst q
        by_cases q' : a = a'
        · subst q'
          obtain rfl : B.t.signers \ (m.book B.t.c).marked = H := by simpa using u
          rwa [sdiff_sdiff_self_left]
        · exact old (by simpa [update_of_ne q'] using u)
      · exact old (by simpa [update_of_ne q] using u)
  · rcases mus μ u with u | ⟨W, a, H, e, c, d⟩
    · obtain ⟨W, a, H, e, c, d⟩ := h.mus μ u; exact ⟨W, a, H, w.settled _ _ _ e, c, fun k q => took_up w (d k q)⟩
    · exact ⟨W, a, H, e, c, fun k q => took_up w (d k q)⟩
  · refine (freed μ u).elim (fun u => ?_) id
    obtain ⟨W, o, v', a, ct, hv, l', e', c, d, e⟩ := h.freed μ u
    exact ⟨W, o, v', a, ct, hv, l', e', (w.book _).seen c, d, fun k q =>
      let ⟨f, y, f', f''⟩ := e k (sdiff_subset_sdiff Subset.rfl (w.book _).marked q); ⟨(w.book _).sent _ c f, y, w.live f', f''⟩⟩
  · exact (sent.2 z u).elim (fun u => (h.sent z u).imp fun W c => ⟨c.1, c.2.up w⟩) id
  · exact (star d i y u).elim (fun u => let ⟨W, s, a, e', c, e⟩ := h.star d i y u; ⟨W, s, w.bound _ _ _ a, e', c.up w, e⟩) (·.1)
  · rcases free.2 d j a o u with u | ⟨W, a1, a2, u, a3, a4, a5⟩
    · obtain ⟨W, a1, a2, u, a3, a4, a5⟩ := h.free d j a o u; exact ⟨W, a1, took_up w a2, u, w.at' a3, w.opened _ a4, a5⟩
    · exact ⟨W, a1, took_up w a2, u, w.at' a3, a4, a5⟩
  · refine (frees j B a W t u q o).elim (fun c => free.1 _ _ _ ?_) id
    obtain ⟨u', e⟩ := h.at' c.1
    obtain rfl : u' = u := Option.some.inj ((w.at' e).symm.trans q)
    exact h.frees j B a W c.1 u' e c.2
  · obtain ⟨W, j, k, a, a1, a2, a3, a4⟩ := (values.2 e u).elim (h.giver e) id
    exact ⟨W, j, k, a, a1, a2, (w.book _).marked a3, took_up w a4⟩

/-! ## The records on pads -/
/-- A record with no flag, whose inputs were hashed and on which each corrupted signer is out. -/
structure Calm (G : World E L kem) (l : List (Hashed E L)) (k : Book (Wide.Input E L)) : Prop where
  (bad : k.bad = false) (seen : ∀ x ∈ k.seen, G.HasInput l x) (out : ∀ x ∈ k.seen, k.marked ∩ x.set ⊆ k.out x)
theorem Low.calm (h : G.Low l A C m b) (f : m.falling = none) (c) : G.Calm l (m.book c) :=
  ⟨h.flags.2.1 c, h.seen c, fun x u i q => by_contra fun n =>
    nomatch f.symm.trans (h.good.pads.synced c x u i (mem_inter.1 q).1 (mem_sdiff.2 ⟨(mem_inter.1 q).2, n⟩))⟩
theorem touch_ok (a : G.Apart l) {k : Book (Wide.Input E L)} (bad : k.bad = false) (seen : ∀ x ∈ k.seen, G.HasInput l x) {x}
    (hx : G.HasInput l x) : (k.touch (Wide.Input.name G.P) Wide.Input.set x).bad = false := by
  rw [← Bool.not_eq_true, Book.touch_bad]
  rintro (c | ⟨c, y, u, e⟩)
  exacts [by simp [bad] at c, c (name_inj a (seen y u) hx e ▸ u)]
theorem Calm.send (a : G.Apart l) {k : Book (Wide.Input E L)} (c : G.Calm l k) {x j} (hx : G.HasInput l x) (h1 : j ∈ x.set)
    (h2 : j ∉ k.marked) (h3 : j ∉ k.sent x) : G.Calm l (k.send (Wide.Input.name G.P) Wide.Input.set x j) := by
  have out (y) (u : y = x ∨ y ∈ k.seen) : k.marked ∩ y.set ⊆ (k.touch (Wide.Input.name G.P) Wide.Input.set x).out y := by
    rw [Book.touch_out]; split_ifs with q
    exacts [q.1 ▸ Subset.rfl, c.out y (u.elim (fun e => by_contra fun n => q ⟨e, e ▸ n⟩) id)]
  refine ⟨?_, fun y u => ((Book.send_seen ..).1 u).elim (· ▸ hx) (c.seen y), fun y u => ?_⟩
  · have := out x (.inl rfl)
    simp only [Book.send, touch_ok a c.bad c.seen hx, Book.touch_marked, Book.touch_sent, h1, h2, h3, this]; simp
  · rw [Book.send_marked, Book.send_out]; exact out y ((Book.send_seen ..).1 u)
theorem edge_ok {k : Book (Wide.Input E L)} (bad : k.bad = false) {n i j} (h1 : i ∈ k.marked ∨ j ∈ k.marked)
    (h2 : ∀ x ∈ k.seen, x.name G.P = n → i ∈ k.honest Wide.Input.set x → j ∈ k.honest Wide.Input.set x → i = j) :
    k.edge (Wide.Input.name G.P) Wide.Input.set n i j = k := by
  have : (k.edge (Wide.Input.name G.P) Wide.Input.set n i j).bad = k.bad := by
    simp only [Book.edge, bad, Bool.false_or, decide_eq_false_iff_not, not_not]; exact ⟨h1, h2⟩
  exact congrArg (fun v => { k with bad := v }) this
/-- The pad of a pair with a corrupted party may be read between corruptions. -/
theorem Low.edge (h : G.Low l A C m b) (f : m.falling = none) {c n i j} (q : i ∈ (m.book c).marked ∨ j ∈ (m.book c).marked) :
    m.booked c (·.edge (Wide.Input.name G.P) Wide.Input.set n i j) = m.book := by
  have no {x k} (u : x ∈ (m.book c).seen) (v : k ∈ (m.book c).marked) : k ∉ (m.book c).honest Wide.Input.set x := fun d =>
    nomatch f.symm.trans (h.good.pads.synced c x u k v d)
  rw [Memory.booked, edge_ok (h.flags.2.1 c) q fun x u _ a d => q.elim (fun e => absurd a (no u e)) fun e => absurd d (no u e),
    update_eq_self]

/-! ## The record of the gate -/
/-- Once all values for the key of i on W are known, its openers are freed. -/
theorem Low.all_freed (h : G.Low l A C m b) (ap : G.Apart l) (f : m.falling = none) (t : Tidy m) {W : Content E L} {i s}
    (bd : m.bound i W.toFixed = some s) (own : ∀ a ∈ W.I, took m i W.toFixed a = some W)
    (known : ∀ k ∈ W.t.signers.erase i, G.Known l m b (Gate.edgeOf (W.view G.P) i k)) :
    ∀ a ∈ W.I, b.gate.freed (W.view G.P) i a = some (G.D.opW W.t.c i s (W.rid G.P) a) := fun a u => by
  obtain ⟨y, e⟩ := h.at' (own a u)
  have o : m.opened y.2.1 := by
    by_cases c : i ∈ (m.book W.t.c).marked
    · exact (h.good.seals.bare (W.t.c, i) c (f ▸ nofun)).2 _ a y e rfl
    have closed : Closed m W := fun k q a' u' => by
      by_cases d : k = i
      · exact d ▸ own a' u'
      obtain ⟨q1, q2⟩ := mem_sdiff.1 q
      rcases known k (mem_erase.2 ⟨d, q1⟩) with ⟨W', v1, v2, v⟩ | ⟨k', v, v'⟩
      · obtain rfl := view_inj ap v1 (h.view (own a u)) v2
        rcases v with v | v
        · have v : min i k ∈ (m.book W'.t.c).marked := v.1
          rcases min_choice i k with r | r <;> rw [r] at v <;> contradiction
        · have v : max i k ∈ (m.book W'.t.c).marked := v.1
          rcases max_choice i k with r | r <;> rw [r] at v <;> contradiction
      · obtain rfl := edge_inj d v
        obtain ⟨W', r, ⟨a'', r'⟩, r''⟩ := h.sent _ v'
        obtain rfl := view_inj ap (h.view (r'' a'' r').1) (h.view (own a u)) r
        exact (r'' a' u').1
    obtain ⟨H, q⟩ := Option.isSome_iff_exists.1 (t.1 W id ⟨i, a, own a u⟩ closed a u)
    exact t.2 _ a H q i ((h.good.pads.settled q).2.2.1 (mem_sdiff.2 ⟨(h.good.slots.signer bd).1, c⟩)) id y e
  obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 (h.frees i _ a W (own a u) y e o)
  obtain ⟨W', r, r', y', e', -, rfl⟩ := h.free _ i a v q
  obtain rfl := view_inj ap (h.view r') (h.view (own a u)) r
  rw [q, Option.some.inj ((at'_data e').2.2.2.1.symm.trans bd)]
/-- A value that is known may be shown. -/
theorem Low.show (h : G.Low l A C m b) (ap : G.Apart l) (f : m.falling = none) (t : Tidy m) {e} (k : G.Known l m b e) (tk : Taken C b e) :
    G.Low l A C m { b with gate := b.gate.show e } := by
  unfold Gate.Record.show; split_ifs with r
  · exact h
  refine h.of .same ⟨h.flags.1, h.flags.2.1, ?_⟩ (read := fun e' u => ?_)
  · simp only [h.flags.2.2, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨y, u, ⟨j, v, v', all⟩, a, a1, a2⟩
    obtain ⟨W, s, bd, d, c, rfl⟩ := h.star _ _ y u
    have := h.all_freed ap f t bd (fun a u => (c.2 a u).1) fun k' q => by
      rw [d]
      by_cases z : k' = j
      · exact z ▸ v' ▸ k
      · exact h.read _ (all k' (mem_erase.2 ⟨z, q⟩))
    by_cases z : a ∈ W.I
    · exact a2 (by rw [← d, this a z]; exact (if_pos z).symm)
    · simp [z] at a1
  · by_cases z : e' = e
    · subst z; exact .inr ⟨k, tk⟩
    · exact .inl (by simpa [update_of_ne z] using u)
theorem Low.shows (ap : G.Apart l) (f : m.falling = none) (t : Tidy m) {d j} : ∀ (K : List Party) {γ : Gate.Record},
    G.Low l A C m { b with gate := γ } → (d, j) ∈ γ.sent → (∀ k ∈ K, Taken C b (Gate.edgeOf d k j)) →
    G.Low l A C m { b with gate := K.foldl (fun s k => s.show (Gate.edgeOf d k j)) γ }
  | [], _, h, _, _ => h
  | k :: K, _, h, u, v => Low.shows ap f t K (h.show ap f t (.inr ⟨j, rfl, u⟩) (v k List.mem_cons_self)) ((show_sent ..).symm ▸ u)
      fun k q => v k (List.mem_cons_of_mem _ q)
end World
end Graupel.Reshare.Moves.Mirror

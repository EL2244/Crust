import Graupel.Moves.Proof.JoinTotals
/-! # Across resharing, the join: padded messages -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m m' M : Memory E L} {w : Left E L} {s : Store E L} {t : Low L}
  {B : Fixed E L} {a : Attempt} {H : Finset Party} {x : Input E L} {j : Party} {c : L.Place} {β : L.Place → Book (Input E L)}

theorem J.send {π : Ideal E L} {v : Party → Pads} {t₁ : Low L} (hc : x.batch.t.c = c) (edge : s.edge = π.2.1)
    (e1 : (G.touched (π.1 c) x).out x = (G.touched (M.book c) x).out x) (e2 : (π.1 c).sent x = (M.book c).sent x)
    (hH : H = (G.touched (M.book c) x).honest Input.set x)
    (last : (G.touched (M.book c) x).Last Input.set x j → j ∈ H ∧ (∀ k ∈ H.erase j, s.inner x k = v k + π.2.2 c x k) ∧
      lawWith G.right (s.total G.P M x H) t = .pure (∑ k ∈ H, v k, t₁)) :
    G.J t (padding G.P (.run c (.pad x j)) π) (s.send G.P M x j) fun a b t' => ∃ y, b.1 = v j + a.1 ∧
      a.2 = (update π.1 c ((π.1 c).send (Input.name G.P) Input.set x j), π.2.1,
        update π.2.2 c (update (π.2.2 c) x (update (π.2.2 c x) j y))) ∧
      b.2 = { s with inner := update s.inner x (update (s.inner x) j (v j + y)) } ∧
      t' = if (G.touched (M.book c) x).Last Input.set x j then t₁ else t := by
  subst hc
  set c := x.batch.t.c
  have h1 : (G.touched (π.1 c) x).honest Input.set x = H := by rw [hH, Book.honest, e1]; rfl
  have h2 : (G.touched (π.1 c) x).Last Input.set x j ↔ (G.touched (M.book c) x).Last Input.set x j := by
    rw [Book.Last, Book.Last, h1, ← hH, Book.touch_sent, Book.touch_sent, e2]
  rw [padding_run]
  refine J.mapLeft ?_
  simp only [Pad.idealHost, Store.send]
  erw [h1, ← hH, e1]
  have fin (y : Pads) (t') (q : t' = if (G.touched (M.book c) x).Last Input.set x j then t₁ else t) := J.both (G := G) (w := t')
    (G.U.map (fun t => (y + t, (⟨(Pad.Call.pad x j).step (pads L G.P) (π.1 c), fun z => π.2.1 (c, z),
      update (π.2.2 c) x (update (π.2.2 c x) j y)⟩ : Pad.State (pads L G.P)))) (left_toward π x ((G.touched (M.book c) x).out x) j))
    ((G.R t').map (fun t => (v j + y + t, { s with inner := update s.inner x (update (s.inner x) j (v j + y)) }))
      (right_toward s x ((G.touched (M.book c) x).out x) j))
    (post := fun a b t' => ∃ y, b.1 = v j + a.1 ∧
      (update π.1 c a.2.book, (fun z => if z.1 = c then a.2.edge z.2 else π.2.1 z), update π.2.2 c a.2.inner) =
        (update π.1 c ((π.1 c).send (Input.name G.P) Input.set x j), π.2.1, update π.2.2 c (update (π.2.2 c) x (update (π.2.2 c x) j y))) ∧
      b.2 = { s with inner := update s.inner x (update (s.inner x) j (v j + y)) } ∧
      t' = if (G.touched (M.book c) x).Last Input.set x j then t₁ else t) ⟨y, by rw [edge, add_assoc], by rw [merge_self]; rfl, rfl, q⟩
  by_cases q : (G.touched (M.book c) x).Last Input.set x j
  · obtain ⟨l, inner, law⟩ := last q
    erw [if_pos (h2.2 q), if_pos q]
    refine .left (G.U.ret _) (.right (b := v j + -∑ k ∈ H.erase j, π.2.2 c x k) (w' := t₁) ?_ (fin _ _ (if_pos q).symm))
    rw [lawWith_map, law, PMF.pure_map, ← add_sum_erase _ _ l, sum_congr rfl inner, sum_add_distrib]
    exact congrArg (fun v => PMF.pure (v, t₁)) (by rw [← sub_sub, add_sub_cancel_right, sub_eq_add_neg])
  · erw [if_neg (mt h2.1 q), if_neg q]
    exact .shift (Equiv.addLeft (v j)) fun y => fin y _ (if_neg q).symm
/-- Each input on which someone sent is in use, in the record of its own committee. -/
def Homed (β : L.Place → Book (Input E L)) : Prop := ∀ r z, ∀ k ∈ (β r).sent z, z ∈ (β r).seen ∧ z.batch.t.c = r
theorem homed (g : Good G.P m) : Homed m.book := fun r z _ q => ⟨g.pads.seen q, g.pads.home r z (g.pads.seen q)⟩
theorem Homed.send (h : Homed β) (hc : x.batch.t.c = c) : Homed (update β c ((β c).send (Input.name G.P) Input.set x j)) := fun r z k q => by
  by_cases e : r = c
  swap; · rw [update_of_ne e] at q ⊢; exact h r z k q
  subst e; rw [update_self] at q ⊢
  rw [Book.send_seen]; rw [Book.send_sent] at q; split_ifs at q with d
  exacts [⟨.inl d, d ▸ hc⟩, (h r z k q).imp_left .inr]
/-- The relation on inner pads after a message. -/
theorem inner_send {I : Input E L → Party → Pads} {I' : L.Place → Input E L → Party → Pads} {y} (hc : x.batch.t.c = c)
    (old : ∀ r z, ∀ k ∈ (β r).sent z, k ∈ (β r).honest Input.set z → I z k = G.worth m' z k + I' r z k) (seen : Homed β) :
    ∀ r z, ∀ k ∈ (update β c ((β c).send (Input.name G.P) Input.set x j) r).sent z,
      k ∈ (update β c ((β c).send (Input.name G.P) Input.set x j) r).honest Input.set z →
      update I x (update (I x) j (G.worth m' x j + y)) z k = G.worth m' z k + update I' c (update (I' c) x (update (I' c x) j y)) r z k := by
  intro r z k u v
  by_cases e : r = c
  swap
  · rw [update_of_ne e] at u v ⊢
    rw [update_of_ne fun d : z = x => e ((seen r z k u).2.symm.trans (d ▸ hc))]; exact old r z k u v
  subst e; rw [update_self] at u v ⊢
  by_cases q : z = x ∧ k = j
  · obtain ⟨rfl, rfl⟩ := q; simp
  have u' : k ∈ (β r).sent z := by
    rw [Book.send_sent] at u; split_ifs at u with d
    exacts [d ▸ (mem_insert.1 u).resolve_left fun e => q ⟨d, e⟩, u]
  have := old r z k u' (sdiff_subset_sdiff Subset.rfl ((Book.grows_send (β r) x j).out z (seen r z k u').1) v)
  by_cases d : z = x
  · subst d; simpa [update_of_ne fun e => q ⟨rfl, e⟩] using this
  · simpa [update_of_ne d] using this
/-- With no corruption under way, the signers that count as honest on an input are those that are not corrupted. -/
theorem honest_eq (g : Good G.P m) (f : m.falling = none) : (G.touched (m.book c) x).honest Input.set x = x.set \ (m.book c).marked := by
  rw [Book.honest, Book.touch_out]; split_ifs with q
  · exact sdiff_inter_self_right ..
  · have q : x ∈ (m.book c).seen := by simpa using q
    refine Subset.antisymm (fun k l => mem_sdiff.2 ⟨(mem_sdiff.1 l).1, fun d => nomatch f.symm.trans (g.pads.synced c x q k d l)⟩)
      (sdiff_subset_sdiff Subset.rfl ((g.pads.out c x).trans inter_subset_left))
theorem live_settled (z : G.Inv m w s t) {k y} (e : m.live k B a = some y) : (m.settled B a).isSome :=
  let ⟨_, _, d, _⟩ := z.live e; Option.isSome_of_mem d
/-- A sum of the kind d was not given, if the signer j, who is not corrupted, has not sent on that kind. -/
theorem not_given (z : G.Inv m w s t) (nb : ¬ m.bad) {d : Masked} (nw : d ≠ .w) (st : (m.settled B a).isSome)
    (l : j ∈ B.t.signers \ (m.book B.t.c).marked)
    (n : ∀ x, x.batch = B → x.attempt = a → x.masked = d → Closed m B.t.c x → j ∉ (m.book B.t.c).sent x) :
    ¬ ∃ x, x.masked = d ∧ G.name B a = G.name x.batch x.attempt ∧ Closed m x.batch.t.c x := fun ⟨x, k, e, cl⟩ => by
  obtain ⟨i, u⟩ := z.good.pads.used _ _ cl.1
  obtain ⟨-, y, q⟩ := sent_live z.good u (k ▸ nw)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl := batch_eq z.good nb (live_settled z q) st e1.symm
  exact n x rfl e2.symm k cl (cl.2 (sdiff_subset_sdiff Subset.rfl ((z.good.pads.out _ x).trans inter_subset_left) l))
/-- The parts of the invariant that a message or a corrupted party's pads leave alone. -/
theorem Inv.pads (z : G.Inv m w s t) (st : Step G.P m m') {π I e' t'} (e1 : m'.slot = m.slot) (e2 : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e3 : m'.opened = m.opened) (e4 : m'.opener = m.opener) (e5 : m'.settled = m.settled) (e6 : m'.listed = m.listed)
    (e7 : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered ∧ (m'.tries j B a).asked = (m.tries j B a).asked)
    (e8 : ∀ r, (m'.book r).marked = (m.book r).marked) (edge : e' = π.2.1) (book : π.1 = m'.book)
    (inner : ∀ r x, ∀ k ∈ (π.1 r).sent x, k ∈ (π.1 r).honest Input.set x → I x k = G.worth m' x k + π.2.2 r x k)
    (b : t'.1.blocks = t.1.blocks) (k : t'.1.kept = t.1.kept) (f : G.Flags m' s.tossed t') :
    G.Inv m' { w with pads := π } { s with inner := I, edge := e' } t' := by
  have r := z.good.grows st
  exact ⟨z.good.step st, z.sealed.calm r (fun _ _ y h => ⟨y, e1 ▸ h⟩) (fun _ _ _ _ h => e2 .. ▸ h) e3 e4 e5 e6,
    { z.tied with edge := edge, book := book, share := z.tied.share.step st e8, inner := book ▸ inner },
    b ▸ z.blocks.grows r fun h q => .inl ⟨_, e1 ▸ h, q⟩,
    k ▸ z.picks.grows z.good r e5 (fun _ _ _ _ _ _ _ => id) (fun _ _ _ => (e7 ..).1) fun h => .inl ((e7 ..).2 ▸ h), f⟩
theorem closed_send {z r} (n : z ≠ x) (e : m'.book = update β c ((β c).send (Input.name G.P) Input.set x j)) (q : Closed m' r z) :
    z ∈ (β r).seen ∧ (β r).honest Input.set z ⊆ (β r).sent z := by
  rw [Closed, e] at q
  by_cases d : r = c
  swap; · rwa [update_of_ne d] at q
  subst d
  rw [update_self, Book.send_sent, if_neg n, Book.honest, Book.send_out, Book.touch_out, if_neg fun q => n q.1] at q
  exact ⟨((Book.send_seen ..).1 q.1).resolve_left n, q.2⟩
theorem last_closed {b : Book (Input E L)} (e : m'.book c = b.send (Input.name G.P) Input.set x j) :
    Closed m' c x ↔ (G.touched b x).Last Input.set x j := by
  rw [Closed, e, Book.send_sent, if_pos rfl, Book.Last, Book.touch_sent, subset_insert_iff]
  exact and_iff_right ((Book.send_seen ..).2 (.inl rfl))

/-! ## An input closes -/
/-- The memory m' differs from m on pads and on the last steps of attempts alone. -/
structure Next (G : Scene E L) (m m' : Memory E L) : Prop where
  (grows : Grows m m') (live : ∀ k B a, m'.live k B a = m.live k B a) (count : m'.count = m.count)
  (marked : ∀ r, (m'.book r).marked = (m.book r).marked) (held : m'.held = m.held)
/-- The state below after a sum. -/
def Later (G : Scene E L) (m' : Memory E L) (c : Tossed L) (t t' : Low L) : Prop :=
  t'.1.blocks = t.1.blocks ∧ t'.1.kept = t.1.kept ∧ G.Flags m' c t'
theorem Next.later (r : G.Next m m') (z : G.Inv m w s t) (new : ∀ c x, x.masked = .response → Closed m' c x → Closed m c x) :
    G.Later m' s.tossed t t := ⟨rfl, rfl, z.flags.grows r.grows (fun _ _ => id) r.count r.marked r.held new⟩
variable {W : Content E L} {o : Seeds} {ct : Ciphertext} {v' : ByAttempt (Fin P4)}
theorem worth_next (r : G.Next m m') (n : x.masked ≠ .w) (k) : G.worth m' x k = G.worth m x k := by
  cases x <;> first | exact absurd rfl n | simp only [worth, Memory.worthV, r.live]
theorem input_live {k d} (h : m.input G.P k B a d = some x) (n : d ≠ .w) : (m.live k B a).isSome := by
  cases e : m.live k B a with
  | some y => rfl
  | none => cases d <;> simp [Memory.input, e] at h n
theorem closing_value (z : G.Inv m w s t) (r : G.Next m m') (hH : H = W.t.signers \ (m.book W.t.c).marked) (ne : H.Nonempty)
    (sent : ∀ k ∈ H, m'.input G.P k W.toFixed a .value = some (.value W o a ct)) (nt : ¬ t.1.told (G.name W.toFixed a))
    (cl : Closed m' W.t.c (.value W o a ct)) (new : ∀ c x, x.masked = .response → Closed m' c x → Closed m c x) :
    ∃ t₁, G.Later m' s.tossed t t₁ ∧
    lawWith G.right (s.total G.P M (.value W o a ct) H) t = .pure (∑ k ∈ H, G.worth m' (.value W o a ct) k, t₁) := by
  obtain ⟨H₀, h, Y, u⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  obtain ⟨l, hl, law⟩ := total_value (s := s) (M := M) z.good z.flags u ne
    (fun k q => by simpa [Memory.input, r.live, u.live k q] using sent k q) rfl nt
  rw [sum_congr rfl fun k _ => worth_next (x := .value W o a ct) r nofun k]
  refine ⟨_, ?_, law⟩
  exact ⟨rfl, rfl, z.flags.tell r.grows r.count r.marked r.held new (x := .value W o a ct) hl rfl cl⟩
theorem lock_of {k y} (c : Chain m) (e : m.live k B a = some y) (h : m.input G.P k B a .response = some (.response W o v' a ct)) :
    y.onResponse G.P v' = .response W o v' a ct ∧ m.input G.P k B a .lock = some (y.onLock G.P v' ((v' a).getD 0)) := by
  simp only [Memory.input, e, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨v, d, h⟩ := h
  obtain rfl : v.1 = v' := (Input.response.inj h).2.2.1
  exact ⟨h, v, d, by rw [(c.closed d).2]; rfl⟩
theorem closing_response (z : G.Inv m w s t) (r : G.Next m m') (c : Chain m') (hH : H = W.t.signers \ (m.book W.t.c).marked)
    (ne : H.Nonempty) (sent : ∀ k ∈ H, m'.input G.P k W.toFixed a .response = some (.response W o v' a ct))
    (nt : t.1.sealed (G.name W.toFixed a) = none) (cl : Closed m' W.t.c (.response W o v' a ct))
    (hon : (m'.book W.t.c).honest Input.set (.response W o v' a ct) = H)
    (new : ∀ c x, x.masked = .response → Closed m' c x → x = .response W o v' a ct ∨ Closed m c x)
    (e1 : ∀ k, M.at' k W.toFixed a = m.at' k W.toFixed a) (e2 : M.settled = m.settled)
    (e3 : ∀ k, M.input G.P k W.toFixed a .lock = m'.input G.P k W.toFixed a .lock) : ∃ t₁, G.Later m' s.tossed t t₁ ∧ t₁.1.locked = t.1.locked ∧
    lawWith G.right (s.total G.P M (.response W o v' a ct) H) t = .pure (∑ k ∈ H, G.worth m' (.response W o v' a ct) k, t₁) := by
  obtain ⟨H₀, h, Y, u⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  have both (k) (q : k ∈ H) := lock_of c ((r.live ..).trans (u.live k q)) (sent k q)
  obtain ⟨l, hl, law⟩ := total_response (s := s) (M := M) z.good z.flags u (fun k q => (both k q).1) rfl nt hH z.tied.share e1 e2
    fun k q => (e3 k).trans (both k q).2
  rw [sum_congr rfl fun k _ => worth_next (x := .response W o v' a ct) r nofun k]
  refine ⟨_, ?_, ?_, law⟩
  exacts [⟨rfl, rfl, z.flags.seal r.grows r.count r.marked r.held new (x := .response W o v' a ct) hl rfl cl fun k q =>
    ⟨_, (both k (hon ▸ q)).2, by rw [e3, (both k (hon ▸ q)).2]; rfl⟩⟩, rfl]
/-- The lock closes, in a memory m that holds all steps so far, and with the facts on picks from the state t₀. -/
theorem closing_lock {t₀ hs m₀} (z : G.Inv m₀ w s t₀) (r : G.Next m₀ m) (g : Good G.P m) (nb : ¬ m.bad) (f : G.Later m s.tossed t₀ t)
    (hH : H = W.t.signers \ (m₀.book W.t.c).marked) (ne : H.Nonempty)
    (sent : ∀ k ∈ H, m.input G.P k W.toFixed a .lock = some (.lock W o v' a ct hs))
    (nt : ¬ t.1.locked (G.name W.toFixed a)) (cl : Closed m W.t.c (.lock W o v' a ct hs))
    (zs : ∀ k ∈ H, ∀ x, m.input G.P k W.toFixed a .response = some x → (m.book W.t.c).honest Input.set x ⊆ H)
    (fr : (∀ k ∈ H, ∃ y ∈ m.live k W.toFixed a, frees G.P G.κ y ((v' a).getD 0)) → W.μ ∈ m.freed) : ∃ t₁, G.Later m s.tossed t₀ t₁ ∧
    lawWith G.right (s.total G.P M (.lock W o v' a ct hs) H) t = .pure (∑ k ∈ H, G.worth m (.lock W o v' a ct hs) k, t₁) := by
  obtain ⟨H₀, h, Y, u₀⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  have u : Shared G m t W.toFixed a H H₀ h Y :=
    ⟨r.grows.settled _ _ _ u₀.settled, u₀.sub, f.2.1 ▸ u₀.kept, u₀.set, by rw [f.2.2.fallen, r.marked, ← z.flags.fallen, u₀.honest], u₀.τ,
      u₀.sum.trans (sum_congr rfl fun k q => (first_grows r.grows (by
        obtain ⟨-, -, -, -, V, -, -, all⟩ := z.good.pads.settled u₀.settled
        obtain ⟨_, d, -⟩ := asked_at z.good (all k q); exact Option.isSome_of_mem d)).symm),
      fun k q => r.grows.bound _ _ _ (u₀.who k q), fun k q => (r.live ..).trans (u₀.live k q), u₀.data, u₀.home⟩
  have one (k) (q : k ∈ H) : (Y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs ∧
      k ∈ (m.book W.t.c).sent (.response W o v' a (G.P.T.ctResponse h.c)) ∧
      m.input G.P k W.toFixed a .response = some (.response W o v' a (G.P.T.ctResponse h.c)) := by
    have := sent k q
    simp only [Memory.input, u.live k q, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at this ⊢
    obtain ⟨v, d, e⟩ := this
    obtain ⟨a1, a2, rfl, a4, -⟩ := Input.lock.inj e
    have x : (Y k).onResponse G.P v.1 = .response W o v.1 a (G.P.T.ctResponse h.c) := by
      rw [Live.onResponse, a1, a2, a4, (u.data k q).2.2.2.2.2.1]
    exact ⟨by rw [(g.chain.closed d).2]; exact e, x ▸ (g.pads.closed d (u.live k q)).2, v, d, x⟩
  obtain ⟨j, l⟩ := ne
  obtain ⟨keys, sealed⟩ := Option.isSome_iff_exists.1 (f.2.2.closed _ (.response W o v' a (G.P.T.ctResponse h.c)) rfl
    ⟨g.pads.seen (one j l).2.1, fun k q => (one k (zs j l _ (one j l).2.2 q)).2.1⟩)
  have sealed : t.1.sealed (G.name W.toFixed a) = some keys := sealed
  obtain ⟨x', k', e', cl', hk⟩ := f.2.2.sealed _ _ sealed
  obtain ⟨ls, hl, law⟩ := total_lock (s := s) (M := M) g f.2.2 u ⟨j, l⟩ (fun k q => (one k q).1) rfl nt sealed fun k q => by
    obtain ⟨i, u'⟩ := g.pads.used _ _ cl'.1
    obtain ⟨y, d⟩ := sent_at g u'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have b := g.slots.rids nb (at'_bound d) (Option.isSome_of_mem (u.who k q)) e1.symm
    obtain ⟨y, d1, d2⟩ := hk k (sdiff_subset_sdiff (by rw [Input.set, b]) ((g.pads.out _ x').trans (by rw [b, r.marked]; exact inter_subset_left))
      (hH ▸ q))
    rw [b, ← show a = x'.attempt from e2, sent k q] at d1
    cases d1; exact d2
  refine ⟨_, ?_, law⟩
  refine ⟨f.1, f.2.1, f.2.2.lock (x := .lock W o v' a ct hs) hl rfl cl ?_⟩
  split_ifs with q; exacts [List.cons_subset.2 ⟨fr fun k l => ⟨_, u.live k l, q k l⟩, f.2.2.freed⟩, f.2.2.freed]
/-- Those that have sent before the last message sent on the same input. -/
theorem before (g : Good G.P m) (f : m.falling = none) (nw : x.masked ≠ .w) (l : (G.touched (m.book c) x).Last Input.set x j) {k}
    (q : k ∈ (x.set \ (m.book c).marked).erase j) : k ∈ (m.book c).sent x ∧ k ∈ (m.book c).honest Input.set x ∧
    m.input G.P k x.batch x.attempt x.masked = some x := by
  have u : k ∈ (m.book c).sent x := Book.touch_sent (m.book c) x ▸ l (honest_eq g f ▸ q)
  exact ⟨u, by rw [← Book.touch_of_mem (name := Input.name G.P) (set := Input.set) (g.pads.seen u), honest_eq g f]; exact mem_of_mem_erase q,
    (sent_live g u nw).1⟩
theorem tries_put {j B a} {y : Try E L} (h : y.steered = (m.tries j B a).steered ∧ y.asked = (m.tries j B a).asked) (k B' a') :
    ((m.put j B a y).tries k B' a').steered = (m.tries k B' a').steered ∧ ((m.put j B a y).tries k B' a').asked = (m.tries k B' a').asked := by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact h, ⟨rfl, rfl⟩]
theorem live_put {j B a} {y : Try E L} (h0 : y.fixed = (m.tries j B a).fixed)
    (h : y.steered = (m.tries j B a).steered ∧ y.asked = (m.tries j B a).asked) (k B' a') : (m.put j B a y).live k B' a' = m.live k B' a' := by
  simp only [Memory.live, at'_put h0, (tries_put h ..).1, (tries_put h ..).2]

theorem goal_tell (j B a) : G.Goal (.tell j B a) := fun m w s t l z n => by
  simp only [Code.serve, show Memory.live { m with freed := l } j B a = m.live j B a from rfl]
  split; swap; · exact z.no _
  rename_i y e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have st := Step.tell (P := G.P) e g.1 g.2
  have r := z.good.grows st
  obtain ⟨d1, d2, d3, d4, -⟩ := z.good.chain.live e
  obtain ⟨⟨_, str, _, _, b⟩, W, o, p⟩ := y
  dsimp only at d1 d2 d3 d4; subst d1 d2 d3 d4
  rename_i j a
  set y : Live E L := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, p⟩
  generalize hm : ({ m.put j W.toFixed a { m.tries j W.toFixed a with told := true } with
    book := m.booked W.t.c (·.send (Input.name G.P) Input.set (y.onValue G.P) j) } : Memory E L) = m' at st r
  have bk : m'.book = update m.book W.t.c ((m.book W.t.c).send (Input.name G.P) Input.set (y.onValue G.P) j) := hm ▸ rfl
  have nx : G.Next m m' := ⟨r, hm ▸ live_put (m := m) rfl ⟨rfl, rfl⟩, hm ▸ rfl, books_eq (·.marked) bk (Book.send_marked ..), hm ▸ rfl⟩
  have jH : j ∈ W.t.signers \ (m.book W.t.c).marked := mem_sdiff.2 ⟨(z.good.slots.signer (z.good.chain.live e).2.2.2.2.1).1, g.1.2⟩
  have new (c x) (k : x.masked = .response) (q : Closed m' c x) : Closed m c x := closed_send (by rintro rfl; cases k) bk q
  obtain ⟨t₁, law, k⟩ : ∃ t₁, ((G.touched (m.book W.t.c) (y.onValue G.P)).Last Input.set (y.onValue G.P) j → lawWith G.right
      (s.total G.P { m with freed := l } (y.onValue G.P) (W.t.signers \ (m.book W.t.c).marked)) t =
        .pure (∑ k ∈ W.t.signers \ (m.book W.t.c).marked, G.worth m' (y.onValue G.P) k, t₁)) ∧
      G.Later m' s.tossed t (if (G.touched (m.book W.t.c) (y.onValue G.P)).Last Input.set (y.onValue G.P) j then t₁ else t) := by
    by_cases c : (G.touched (m.book W.t.c) (y.onValue G.P)).Last Input.set (y.onValue G.P) j
    swap; · exact ⟨t, (absurd · c), by rw [if_neg c]; exact nx.later z new⟩
    obtain ⟨t₁, a1, a2⟩ := closing_value (M := { m with freed := l }) (a := a) (o := o) z nx rfl ⟨j, jH⟩ (fun k q => r.input (by
      by_cases d : k = j
      · subst d; simp only [Memory.input, e]; rfl
      · exact (before (x := y.onValue G.P) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2))
      (fun q => not_given (d := .value) z (fun b => n (.inl b)) nofun (live_settled z e) jH (fun x a1 a2 a3 _ u => g.2 (by
        have := z.good.pads.sent _ _ _ u
        rw [Memory.Sent, if_neg (by simp [a3]), a1, a2] at this; exact this.2 a3)) (z.flags.told _ q))
      ((last_closed ((congrFun bk _).trans (update_self ..))).2 c) new
    exact ⟨t₁, fun _ => a2, by rwa [if_pos c]⟩
  refine J.map (J.left (run_value (fun z _ => G.left_read z) rfl) (J.map (J.send (M := { m with freed := l }) (c := W.t.c)
    (v := G.worth m' (y.onValue G.P)) rfl z.tied.edge (by rw [z.tied.book]) (by rw [z.tied.book]) (honest_eq z.good g.1.1).symm fun c =>
    ⟨jH, fun k q => let u := before (x := y.onValue G.P) z.good g.1.1 nofun c q; z.tied.worth z.good r _ _ k u.1 u.2.1, law c⟩)
    (post := fun a b t' => a.1 = b.1 ∧ G.Inv m' a.2 b.2 t') ?_)) fun _ _ _ q => .inr ⟨by rw [q.1], ⟨l, hm ▸ rfl⟩, q.2⟩
  rintro ⟨p, _⟩ ⟨_, _⟩ _ ⟨u, rfl, rfl, rfl, rfl⟩
  refine ⟨by simp only [worth, Memory.worthV, Live.onValue, Input.batch, Input.attempt, y, r.live e]; rfl, ?_⟩
  refine z.pads st (hm ▸ rfl) (hm ▸ fun _ _ _ => at'_put (m := m) (y := { m.tries j W.toFixed a with told := true }) rfl) (hm ▸ rfl) (hm ▸ rfl)
    (hm ▸ rfl) (hm ▸ rfl) (hm ▸ tries_put (m := m) ⟨rfl, rfl⟩) nx.marked z.tied.edge (by rw [bk, z.tied.book])
    (inner_send rfl ?_ ?_) k.1 k.2.1 k.2.2 <;> rw [z.tied.book]
  exacts [z.tied.worth z.good r, homed z.good]
end Graupel.Reshare.Moves.Wide.Scene

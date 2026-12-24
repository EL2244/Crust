import Graupel.Adaptive.Whole.Proof.JoinTotals
/-! # The join: padded messages -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {G : Scene E} {m m' M : Memory E} {w : Left E} {s : Store E} {t : Low}
  {B : Fixed E} {a : Attempt} {H : Finset Party} {x : Input E} {j : Party} {α β α' : Type}

theorem J.mapLeft {p : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α} {q : Below β} {f : α → α'} {post : α' → β → Low → Prop}
    (h : G.J t p q fun a b w => post (f a) b w) : G.J t (f <$> p) q post := by
  have := h.map (f := f) (f' := id) (post := post) fun _ _ _ => id
  rwa [id_map] at this
theorem J.mono {p : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α} {q : Below β} {mid post : α → β → Low → Prop}
    (h : G.J t p q mid) (k : ∀ a b w, mid a b w → post a b w) : G.J t p q post := Sim.mono h fun _ _ => k _ _ _
/-- The signed pads of j with the signers D, where e holds the pads that were solved. -/
def toward (G : Scene E) (e : Edge → Option Pads) (x : Input E) (D : Finset Party) (j : Party) : Pads :=
  ∑ k ∈ D.erase j, Up.signed j k ((e (x.name G.P, min j k, max j k)).getD (G.g (.pad (x.name G.P, min j k, max j k))))
theorem left_toward (π : Pad.State (pads G.P)) (x D j) :
    G.L.run (Up.among (π.read fun z => table (.pad z)) (x.name G.P) (insert j D) j) (G.toward π.edge x D j) :=
  G.L.among (e := fun z => (π.edge z).getD (G.g (.pad z))) (fun z => by unfold Pad.State.read; cases π.edge z <;> rfl) ..
theorem right_toward (s : Store E) (x D j) : (G.R t).run (s.toward G.P x D j) (G.toward s.edge x D j) :=
  (G.R t).among (e := fun z => (s.edge z).getD (G.g (.pad z)))
    (fun z => by unfold Store.pad; cases s.edge z; exacts [G.right_cell t _, (G.R t).ret _]) ..
abbrev touched (G : Scene E) (b : Book (Input E)) (x : Input E) := b.touch (Input.name G.P) Input.set x
theorem J.send {π : Ideal E} {v : Party → Pads} {t₁ : Low} (edge : s.edge = π.2.1) (e1 : (G.touched π.1 x).out x = (G.touched M.book x).out x)
    (e2 : π.1.sent x = M.book.sent x) (hH : H = (G.touched M.book x).honest Input.set x)
    (last : (G.touched M.book x).Last Input.set x j → j ∈ H ∧ (∀ k ∈ H.erase j, s.inner x k = v k + π.2.2 x k) ∧
      lawWith G.right (s.total G.P M x H) t = .pure (∑ k ∈ H, v k, t₁)) :
    G.J t (padding G.P (.pad x j) π) (s.send G.P M x j) fun a b t' => ∃ y, b.1 = v j + a.1 ∧
      a.2 = (π.1.send (Input.name G.P) Input.set x j, π.2.1, update π.2.2 x (update (π.2.2 x) j y)) ∧
      b.2 = { s with inner := update s.inner x (update (s.inner x) j (v j + y)) } ∧
      t' = if (G.touched M.book x).Last Input.set x j then t₁ else t := by
  have h1 : (G.touched π.1 x).honest Input.set x = H := by rw [hH, Book.honest, e1]; rfl
  have h2 : (G.touched π.1 x).Last Input.set x j ↔ (G.touched M.book x).Last Input.set x j := by
    rw [Book.Last, Book.Last, h1, ← hH, Book.touch_sent, Book.touch_sent, e2]
  refine J.mapLeft ?_
  simp only [Pad.idealHost, Store.send, h1, h2, ← hH, e1]
  have fin (y : Pads) (t') (q : t' = if (G.touched M.book x).Last Input.set x j then t₁ else t) := J.both (G := G) (w := t')
    (G.L.map (fun t => (y + t, ({ book := (Pad.Call.pad x j).step (pads G.P) π.1, edge := π.2.1, inner := update π.2.2 x (update (π.2.2 x) j y) } :
      Pad.State (pads G.P)))) (left_toward ⟨π.1, π.2.1, π.2.2⟩ x ((G.touched M.book x).out x) j))
    ((G.R t').map (fun t => (v j + y + t, { s with inner := update s.inner x (update (s.inner x) j (v j + y)) }))
      (right_toward s x ((G.touched M.book x).out x) j))
    (post := fun a b t' => ∃ y, b.1 = v j + a.1 ∧ (a.2.book, a.2.edge, a.2.inner) =
      (π.1.send (Input.name G.P) Input.set x j, π.2.1, update π.2.2 x (update (π.2.2 x) j y)) ∧
      b.2 = { s with inner := update s.inner x (update (s.inner x) j (v j + y)) } ∧
      t' = if (G.touched M.book x).Last Input.set x j then t₁ else t) ⟨y, by rw [edge, add_assoc], rfl, rfl, q⟩
  by_cases c : (G.touched M.book x).Last Input.set x j
  · obtain ⟨l, inner, law⟩ := last c
    rw [if_pos c, if_pos c]
    refine .left (G.L.ret _) (.right (b := v j + -∑ k ∈ H.erase j, π.2.2 x k) (w' := t₁) ?_ (fin _ _ (if_pos c).symm))
    rw [lawWith_map, law, PMF.pure_map, ← add_sum_erase _ _ l, sum_congr rfl inner, sum_add_distrib]
    exact congrArg (fun v => PMF.pure (v, t₁)) (by rw [← sub_sub, add_sub_cancel_right, sub_eq_add_neg])
  · rw [if_neg c, if_neg c]
    exact .shift (Equiv.addLeft (v j)) fun y => fin y _ (if_neg c).symm
/-- The relation on inner pads after a message. -/
theorem inner_send (g : Good G.P m) (r : Grows m m') {I I' : Input E → Party → Pads} {b : Book (Input E)} {y}
    (old : ∀ z, ∀ k ∈ b.sent z, k ∈ b.honest Input.set z → I z k = G.worth m' z k + I' z k) (seen : ∀ z, ∀ k ∈ b.sent z, z ∈ b.seen) :
    ∀ z, ∀ k ∈ (b.send (Input.name G.P) Input.set x j).sent z, k ∈ (b.send (Input.name G.P) Input.set x j).honest Input.set z →
      update I x (update (I x) j (G.worth m' x j + y)) z k = G.worth m' z k + update I' x (update (I' x) j y) z k := by
  intro z k u v
  by_cases c : z = x ∧ k = j
  · obtain ⟨rfl, rfl⟩ := c; simp
  have u' : k ∈ b.sent z := by
    rw [Book.send_sent] at u; split_ifs at u with d
    exacts [d ▸ (mem_insert.1 u).resolve_left fun e => c ⟨d, e⟩, u]
  have := old z k u' (sdiff_subset_sdiff Subset.rfl ((Book.grows_send b x j).out z (seen z k u')) v)
  by_cases d : z = x
  · subst d; simpa [update_of_ne fun e => c ⟨rfl, e⟩] using this
  · simpa [update_of_ne d] using this
theorem Tied.worth (h : G.Tied m w s) (g : Good G.P m) (r : Grows m m') : ∀ z, ∀ k ∈ m.book.sent z, k ∈ m.book.honest Input.set z →
    s.inner z k = G.worth m' z k + w.pads.2.2 z k := fun z k u v => by rw [worth_grows g r u]; exact h.inner z k u v
/-- With no corruption under way, the signers that count as honest on an input are those that are not corrupted. -/
theorem honest_eq (g : Good G.P m) (f : m.falling = none) : (G.touched m.book x).honest Input.set x = x.set \ m.book.marked := by
  rw [Book.honest, Book.touch_out]; split_ifs with c
  · exact sdiff_inter_self_right ..
  · have c : x ∈ m.book.seen := by simpa using c
    refine Subset.antisymm (fun k l => mem_sdiff.2 ⟨(mem_sdiff.1 l).1, fun q => nomatch f.symm.trans (g.pads.synced x c k q l)⟩)
      (sdiff_subset_sdiff Subset.rfl ((g.pads.out x).trans inter_subset_left))
theorem live_settled (z : G.Inv m w s t) {k y} (e : m.live k B a = some y) : (m.settled B a).isSome :=
  let ⟨_, _, d, _⟩ := z.live e; Option.isSome_of_mem d
/-- An input of the same kind and name that has closed is the input on which k sent, if k is a signer that is not corrupted. -/
theorem closed_sent (z : G.Inv m w s t) (n : ¬ m.book.bad) {x' k} (nw : x'.masked ≠ .w) (cl : Closed m x')
    (e : G.name B a = G.name x'.batch x'.attempt) (st : (m.settled B a).isSome) (l : k ∈ B.t.signers \ m.book.marked) :
    x'.batch = B ∧ x'.attempt = a ∧ k ∈ m.book.sent x' ∧ k ∈ m.book.honest Input.set x' := by
  obtain ⟨i, u⟩ := z.good.pads.used _ cl.1
  obtain ⟨-, y, d⟩ := sent_live z.good u nw
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := batch_eq z.good n (live_settled z d) (e2 ▸ st) e1.symm
  have h : k ∈ m.book.honest Input.set x' := sdiff_subset_sdiff (by rw [Input.set, this]) ((z.good.pads.out x').trans inter_subset_left) l
  exact ⟨this, e2.symm, cl.2 h, h⟩
theorem on_value (c : Chain m) {k y} (e : m.live k B a = some y) : (y.onValue G.P).batch = B ∧ (y.onValue G.P).attempt = a :=
  ⟨(c.live e).2.2.2.1, (c.live e).2.2.1⟩
/-- The parts of the invariant that a message or a corrupted party's pads leave alone. -/
theorem Inv.pads (z : G.Inv m w s t) (st : Step G.P m m') {π I e' t'} (e1 : m'.slot = m.slot) (e2 : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e3 : m'.opened = m.opened) (e4 : m'.opener = m.opener) (e5 : m'.settled = m.settled) (e6 : m'.listed = m.listed)
    (e7 : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered ∧ (m'.tries j B a).asked = (m.tries j B a).asked)
    (e8 : m'.book.marked = m.book.marked) (edge : e' = π.2.1) (book : π.1 = m'.book)
    (inner : ∀ x, ∀ k ∈ m'.book.sent x, k ∈ m'.book.honest Input.set x → I x k = G.worth m' x k + π.2.2 x k)
    (b : t'.1.blocks = t.1.blocks) (k : t'.1.kept = t.1.kept) (f : G.Flags m' s.tossed t') :
    G.Inv m' { w with pads := π } { s with inner := I, edge := e' } t' := by
  have r := z.good.grows st
  exact ⟨z.good.step st, z.sealed.calm r (fun _ _ y h => ⟨y, e1 ▸ h⟩) (fun _ _ _ _ h => e2 .. ▸ h) e3 e4 e5 e6,
    { z.tied with edge := edge, book := book, share := e8 ▸ z.tied.share, inner := inner },
    b ▸ z.blocks.grows r fun h q => .inl ⟨_, e1 ▸ h, q⟩,
    k ▸ z.picks.grows z.good r e5 (fun _ _ _ _ _ _ => id) (fun _ _ _ => (e7 ..).1) fun h => .inl ((e7 ..).2 ▸ h), f⟩
theorem closed_send {b : Book (Input E)} {z} (n : z ≠ x) (e : m'.book = b.send (Input.name G.P) Input.set x j) (c : Closed m' z) :
    z ∈ b.seen ∧ b.honest Input.set z ⊆ b.sent z := by
  obtain ⟨c1, c2⟩ := c
  rw [e] at c1 c2
  rw [Book.send_sent, if_neg n, Book.honest, Book.send_out, Book.touch_out, if_neg fun q => n q.1] at c2
  exact ⟨((Book.send_seen ..).1 c1).resolve_left n, c2⟩
theorem last_closed {b : Book (Input E)} (e : m'.book = b.send (Input.name G.P) Input.set x j) :
    Closed m' x ↔ (G.touched b x).Last Input.set x j := by
  rw [Closed, e, Book.send_sent, if_pos rfl, Book.Last, Book.touch_sent, subset_insert_iff]
  exact and_iff_right ((Book.send_seen ..).2 (.inl rfl))

theorem free_iff {l} : Memory.Free { m with freed := l } j ↔ m.Free j := Iff.rfl

/-! ## An input closes -/
/-- The memory m' differs from m on pads and on the last steps of attempts alone. -/
structure Next (G : Scene E) (m m' : Memory E) : Prop where
  (grows : Grows m m') (live : ∀ k B a, m'.live k B a = m.live k B a) (count : m'.count = m.count) (marked : m'.book.marked = m.book.marked)
/-- The state below after a sum. -/
def After (G : Scene E) (m' : Memory E) (c : Tossed) (t t' : Low) : Prop := t'.1.blocks = t.1.blocks ∧ t'.1.kept = t.1.kept ∧ G.Flags m' c t'
variable {W : Content E} {o : Seeds} {ct : Ciphertext} {v' : ByAttempt (Fin P4)}
theorem worth_next (r : G.Next m m') (n : x.masked ≠ .w) (k) : G.worth m' x k = G.worth m x k := by
  cases x <;> first | exact absurd rfl n | simp only [worth, Memory.worthV, r.live]
theorem input_live {k d} (h : m.input G.P k B a d = some x) (n : d ≠ .w) : (m.live k B a).isSome := by
  cases e : m.live k B a with
  | some y => rfl
  | none => cases d <;> simp [Memory.input, e] at h n
theorem closing_value (z : G.Inv m w s t) (r : G.Next m m') (hH : H = W.t.signers \ m.book.marked) (ne : H.Nonempty)
    (sent : ∀ k ∈ H, m'.input G.P k W.toFixed a .value = some (.value W o a ct)) (nt : ¬ t.1.told (G.name W.toFixed a))
    (cl : Closed m' (.value W o a ct)) (new : ∀ x, x.masked = .response → Closed m' x → Closed m x) : ∃ t₁, G.After m' s.tossed t t₁ ∧
    lawWith G.right (s.total G.P M (.value W o a ct) H) t = .pure (∑ k ∈ H, G.worth m' (.value W o a ct) k, t₁) := by
  obtain ⟨H₀, h, Y, u⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  obtain ⟨L, hL, law⟩ := total_value (s := s) (M := M) z.good z.flags u ne
    (fun k q => by simpa [Memory.input, r.live, u.live k q] using sent k q) rfl nt
  rw [sum_congr rfl fun k _ => worth_next (x := .value W o a ct) r nofun k]
  refine ⟨_, ?_, law⟩
  exact ⟨rfl, rfl, z.flags.tell r.grows r.count r.marked new (x := .value W o a ct) hL rfl cl⟩
theorem lock_of {k y} (c : Chain m) (e : m.live k B a = some y) (h : m.input G.P k B a .response = some (.response W o v' a ct)) :
    y.onResponse G.P v' = .response W o v' a ct ∧ m.input G.P k B a .lock = some (y.onLock G.P v' ((v' a).getD 0)) := by
  simp only [Memory.input, e, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨v, d, h⟩ := h
  obtain rfl : v.1 = v' := (Input.response.inj h).2.2.1
  exact ⟨h, v, d, by rw [(c.closed d).2]; rfl⟩
theorem closing_response (z : G.Inv m w s t) (r : G.Next m m') (c : Chain m') (hH : H = W.t.signers \ m.book.marked) (ne : H.Nonempty)
    (sent : ∀ k ∈ H, m'.input G.P k W.toFixed a .response = some (.response W o v' a ct)) (nt : t.1.sealed (G.name W.toFixed a) = none)
    (cl : Closed m' (.response W o v' a ct)) (hon : m'.book.honest Input.set (.response W o v' a ct) = H)
    (new : ∀ x, x.masked = .response → Closed m' x → x = .response W o v' a ct ∨ Closed m x)
    (e1 : ∀ k, M.at' k W.toFixed a = m.at' k W.toFixed a) (e2 : M.settled = m.settled)
    (e3 : ∀ k, M.input G.P k W.toFixed a .lock = m'.input G.P k W.toFixed a .lock) : ∃ t₁, G.After m' s.tossed t t₁ ∧ t₁.1.locked = t.1.locked ∧
    lawWith G.right (s.total G.P M (.response W o v' a ct) H) t = .pure (∑ k ∈ H, G.worth m' (.response W o v' a ct) k, t₁) := by
  obtain ⟨H₀, h, Y, u⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  have both (k) (q : k ∈ H) := lock_of c ((r.live ..).trans (u.live k q)) (sent k q)
  obtain ⟨L, hL, law⟩ := total_response (s := s) (M := M) z.good z.flags u (fun k q => (both k q).1) rfl nt hH z.tied.share e1 e2
    (fun k q => (e3 k).trans (both k q).2) ne
  rw [sum_congr rfl fun k _ => worth_next (x := .response W o v' a ct) r nofun k]
  refine ⟨_, ?_, ?_, law⟩
  exacts [⟨rfl, rfl, z.flags.seal r.grows r.count r.marked new (x := .response W o v' a ct) hL rfl cl fun k q =>
    ⟨_, (both k (hon ▸ q)).2, by rw [e3, (both k (hon ▸ q)).2]; rfl⟩⟩, rfl]
/-- The lock closes, in a memory m that holds all steps so far, and with the facts on picks from the state t₀. -/
theorem closing_lock {t₀ hs m₀} (z : G.Inv m₀ w s t₀) (r : G.Next m₀ m) (g : Good G.P m) (nb : ¬ m.book.bad) (f : G.After m s.tossed t₀ t)
    (hH : H = W.t.signers \ m₀.book.marked) (ne : H.Nonempty) (sent : ∀ k ∈ H, m.input G.P k W.toFixed a .lock = some (.lock W o v' a ct hs))
    (nt : ¬ t.1.locked (G.name W.toFixed a)) (cl : Closed m (.lock W o v' a ct hs))
    (zs : ∀ k ∈ H, ∀ x, m.input G.P k W.toFixed a .response = some x → m.book.honest Input.set x ⊆ H)
    (fr : (∀ k ∈ H, ∃ y ∈ m.live k W.toFixed a, frees G.P G.κ y ((v' a).getD 0)) → W.μ ∈ m.freed) : ∃ t₁, G.After m s.tossed t₀ t₁ ∧
    lawWith G.right (s.total G.P M (.lock W o v' a ct hs) H) t = .pure (∑ k ∈ H, G.worth m (.lock W o v' a ct hs) k, t₁) := by
  obtain ⟨H₀, h, Y, u₀⟩ := z.shared hH ne fun k q => r.live .. ▸ input_live (sent k q) nofun
  have u : Shared G m t W.toFixed a H H₀ h Y :=
    ⟨r.grows.settled _ _ _ u₀.settled, u₀.sub, f.2.1 ▸ u₀.kept, u₀.set, by rw [f.2.2.fallen, r.marked, ← z.flags.fallen, u₀.honest], u₀.τ,
      u₀.sum.trans (sum_congr rfl fun k q => (first_grows r.grows (by
        obtain ⟨-, -, -, -, V, -, -, all⟩ := z.good.pads.settled u₀.settled
        obtain ⟨_, d, -⟩ := asked_at z.good (all k q); exact Option.isSome_of_mem d)).symm),
      fun k q => r.grows.bound _ _ _ (u₀.who k q), fun k q => (r.live ..).trans (u₀.live k q), u₀.data⟩
  have one (k) (q : k ∈ H) : (Y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs ∧ k ∈ m.book.sent (.response W o v' a (G.P.T.ctResponse h.c)) ∧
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
  obtain ⟨keys, sealed⟩ := Option.isSome_iff_exists.1 (f.2.2.closed (.response W o v' a (G.P.T.ctResponse h.c)) rfl
    ⟨g.pads.seen (one j l).2.1, fun k q => (one k (zs j l _ (one j l).2.2 q)).2.1⟩)
  have sealed : t.1.sealed (G.name W.toFixed a) = some keys := sealed
  obtain ⟨x', k', e', cl', hk⟩ := f.2.2.sealed _ _ sealed
  obtain ⟨L, hL, law⟩ := total_lock (s := s) (M := M) g f.2.2 u ⟨j, l⟩ (fun k q => (one k q).1) rfl nt sealed fun k q => by
    obtain ⟨i, u'⟩ := g.pads.used _ cl'.1
    obtain ⟨-, y, d⟩ := sent_live g u' (by simp [k'])
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have st : (m.settled x'.batch x'.attempt).isSome := by
      obtain ⟨_, d⟩ := Option.isSome_iff_exists.1 (live_settled z ((r.live ..).symm.trans d)); exact Option.isSome_of_mem (r.grows.settled _ _ _ d)
    have b := batch_eq g nb st (e2 ▸ Option.isSome_of_mem u.settled) e1.symm
    obtain ⟨y, d1, d2⟩ := hk k (sdiff_subset_sdiff (by rw [Input.set, b]) ((g.pads.out x').trans (r.marked ▸ inter_subset_left)) (hH ▸ q))
    rw [b, ← show a = x'.attempt from e2, sent k q] at d1
    cases d1; exact d2
  refine ⟨_, ?_, law⟩
  refine ⟨f.1, f.2.1, f.2.2.lock (x := .lock W o v' a ct hs) hL rfl cl ?_⟩
  split_ifs with q; exacts [List.cons_subset.2 ⟨fr fun k l => ⟨_, u.live k l, q k l⟩, f.2.2.freed⟩, f.2.2.freed]
/-- A sum of the kind of x was not given, if the signer j, who is not corrupted, has not sent on that kind. -/
theorem not_given (z : G.Inv m w s t) (nb : ¬ m.book.bad) {d : Masked} (nw : d ≠ .w) (st : (m.settled B a).isSome) (l : j ∈ B.t.signers \ m.book.marked)
    (n : ∀ x, x.batch = B → x.attempt = a → x.masked = d → Closed m x → j ∉ m.book.sent x) :
    ¬ ∃ x, x.masked = d ∧ G.name B a = G.name x.batch x.attempt ∧ Closed m x := fun ⟨x, k, e, cl⟩ =>
  let ⟨a1, a2, a3, _⟩ := closed_sent z nb (k ▸ nw) cl e st l; n x a1 a2 k cl a3
/-- Those that have sent before the last message sent on the same input. -/
theorem before (g : Good G.P m) (f : m.falling = none) (nw : x.masked ≠ .w) (c : (G.touched m.book x).Last Input.set x j) {k}
    (q : k ∈ (x.set \ m.book.marked).erase j) : k ∈ m.book.sent x ∧ k ∈ m.book.honest Input.set x ∧
    m.input G.P k x.batch x.attempt x.masked = some x := by
  have u : k ∈ m.book.sent x := Book.touch_sent m.book x ▸ c (honest_eq g f ▸ q)
  exact ⟨u, by rw [← Book.touch_of_mem (name := Input.name G.P) (set := Input.set) (g.pads.seen u), honest_eq g f]; exact mem_of_mem_erase q,
    (sent_live g u nw).1⟩
theorem tries_put {j B a} {y : Try E} (h : y.steered = (m.tries j B a).steered ∧ y.asked = (m.tries j B a).asked) (k B' a') :
    ((m.put j B a y).tries k B' a').steered = (m.tries k B' a').steered ∧ ((m.put j B a y).tries k B' a').asked = (m.tries k B' a').asked := by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact h, ⟨rfl, rfl⟩]
theorem live_put {j B a} {y : Try E} (h0 : y.fixed = (m.tries j B a).fixed)
    (h : y.steered = (m.tries j B a).steered ∧ y.asked = (m.tries j B a).asked) (k B' a') : (m.put j B a y).live k B' a' = m.live k B' a' := by
  simp only [Memory.live, at'_put h0, (tries_put h ..).1, (tries_put h ..).2]

theorem goal_tell (j B a) : G.Goal (.tell j B a) := fun m w s t l z n => by
  simp only [Code.serve, show Memory.live { m with freed := l } j B a = m.live j B a from rfl, free_iff]
  have no : G.J t (pure (none, m, w)) (pure (none, { m with freed := l }, s)) (G.Post (ρ := Option ValueShare)) := .ret (.inr ⟨rfl, ⟨l, rfl⟩, z⟩)
  split; swap; · exact no
  rename_i y e
  by_cases g : m.Free j ∧ ¬ (m.tries j B a).told
  swap; · rw [if_neg g, if_neg g]; exact no
  rw [if_pos g, if_pos g]
  have st := Step.tell (P := G.P) e g.1 g.2
  have r := z.good.grows st
  obtain ⟨d1, d2, d3, d4, -⟩ := z.good.chain.live e
  obtain ⟨⟨_, str, _, _, b⟩, W, o, p⟩ := y
  dsimp only at d1 d2 d3 d4; subst d1 d2 d3 d4
  rename_i j a
  set y : Live E := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, p⟩
  generalize hm : ({ m.put j W.toFixed a { m.tries j W.toFixed a with told := true } with
    book := m.book.send (Input.name G.P) Input.set (y.onValue G.P) j } : Memory E) = m' at st r
  have bk : m'.book = m.book.send (Input.name G.P) Input.set (y.onValue G.P) j := hm ▸ rfl
  by_cases bad : m'.book.bad
  · exact .lost (leaves_map (P := fun r => r.2.1 = m') _ fun _ => rfl) fun _ q _ _ => .inl (.inr (.inl (q ▸ bad)))
  have nb : ¬ m.book.bad := fun q => bad (r.book.bad q)
  have nx : G.Next m m' := ⟨r, hm ▸ live_put (m := m) rfl ⟨rfl, rfl⟩, hm ▸ rfl, by simp [bk]⟩
  have jH : j ∈ W.t.signers \ m.book.marked := mem_sdiff.2 ⟨(z.good.slots.signer (z.good.chain.live e).2.2.2.2.1).1, g.1.2⟩
  have new (x) (k : x.masked = .response) (c : Closed m' x) : Closed m x := closed_send (by rintro rfl; cases k) bk c
  obtain ⟨t₁, law, k⟩ : ∃ t₁, ((G.touched m.book (y.onValue G.P)).Last Input.set (y.onValue G.P) j → lawWith G.right
      (s.total G.P { m with freed := l } (y.onValue G.P) (W.t.signers \ m.book.marked)) t =
        .pure (∑ k ∈ W.t.signers \ m.book.marked, G.worth m' (y.onValue G.P) k, t₁)) ∧
      G.After m' s.tossed t (if (G.touched m.book (y.onValue G.P)).Last Input.set (y.onValue G.P) j then t₁ else t) := by
    by_cases c : (G.touched m.book (y.onValue G.P)).Last Input.set (y.onValue G.P) j
    swap; · exact ⟨t, (absurd · c), by rw [if_neg c]; exact ⟨rfl, rfl, z.flags.grows r (fun _ _ => id) nx.count nx.marked new⟩⟩
    obtain ⟨t₁, a1, a2⟩ := closing_value (M := { m with freed := l }) (a := a) (o := o) z nx rfl ⟨j, jH⟩ (fun k q => r.input (by
      by_cases d : k = j
      · subst d; simp only [Memory.input, e]; rfl
      · exact (before (x := y.onValue G.P) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2))
      (fun q => not_given (d := .value) z nb nofun (live_settled z e) jH (fun x a1 a2 a3 _ u => g.2 (by
        have := z.good.pads.sent _ _ u
        rw [Memory.Sent, if_neg (by simp [a3]), a1, a2] at this; exact this.2 a3)) (z.flags.told _ q)) ((last_closed bk).2 c) new
    exact ⟨t₁, fun _ => a2, by rwa [if_pos c]⟩
  refine J.map (J.left (run_value (fun z _ => G.left_read z) rfl) (J.map (J.send (M := { m with freed := l })
    (v := G.worth m' (y.onValue G.P)) z.tied.edge (by rw [z.tied.book]) (by rw [z.tied.book]) (honest_eq z.good g.1.1).symm fun c =>
    ⟨jH, fun k q => let u := before (x := y.onValue G.P) z.good g.1.1 nofun c q; z.tied.worth z.good r _ k u.1 u.2.1, law c⟩) (post := fun a b t' =>
      a.1 = b.1 ∧ G.Inv m' a.2 b.2 t') ?_)) fun _ _ _ q => .inr ⟨by rw [q.1], ⟨l, hm ▸ rfl⟩, q.2⟩
  rintro ⟨p, _⟩ ⟨_, _⟩ _ ⟨u, rfl, rfl, rfl, rfl⟩
  refine ⟨by simp only [worth, Memory.worthV, Live.onValue, Input.batch, Input.attempt, y, r.live e]; rfl, ?_⟩
  subst hm
  exact z.pads st rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j W.toFixed a with told := true }) rfl) rfl rfl rfl rfl
    (tries_put (m := m) ⟨rfl, rfl⟩) (by simp) z.tied.edge (by rw [z.tied.book])
    (inner_send z.good r (z.tied.worth z.good r) fun _ _ => z.good.pads.seen) k.1 k.2.1 k.2.2
end Graupel.Falls.Wide.Scene

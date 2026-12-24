import Gyre.Party.Proof.ReplayHop
/-! # Naming: the invariant of the replay -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {w : World} {c c' d : Lead} {i : ℕ} {y z : Member} {got : List Bytes} {M : Plan Two} {a : Answers}

/-- The parts of message `k`. -/
def partsOf (c : Lead) (k : ℕ) : Option (Bytes × List Bytes) := (c.log[k]?).map fun e => (e.common, e.own)
namespace World
variable (w)
structure Mem (c : Lead) (i : ℕ) (y : Member) : Prop where
  (fixed : w.Fixed c.batch i y) (spare : ∀ j, (i, j) ∈ c.batch.objections → j ∈ w.C) (seen : 1 ≤ y.seen ∧ y.seen ≤ c.log.length)
  sim : ∀ got, w.Keys c i got → w.Opens c i → w.Sim c i got y.seen y (w.again c i got (y.seen - 1)) ∧ (w.again c i got (y.seen - 1)).seen = y.seen
def answerOf (c : Lead) (i : ℕ) : Bytes := 12 :: (c.objections.filter (·.2 = i)).flatMap fun y => c.batch.fresh w.O ((w.cast c.batch).seed w.O i) i y.1
/-- The digest `r` is that of the replay's reply to message `k`. -/
def Note (c : Lead) (i n k : ℕ) (r : Bytes) : Prop := k < n ∧ (k = 2 → c.objections ≠ [] → r = w.O.digest 24 (w.answerOf c i)) ∧
  ∀ got, w.Keys c i got → w.Opens c i → ∃ b, ((w.again c i got (k - 1)).step w.O w.H w.E w.Ends none (c.frame k i)).1 = .ok b ∧ w.O.digest 24 b = r
def Notes (c : Lead) (i n : ℕ) : Prop := ∀ k, 1 ≤ k → ∀ r ∈ recorded c k i, w.Note c i n k r
def Binds (c : Lead) (j : ℕ) (b : Bytes) : Prop := ∀ y ∈ c.dealtAgain w.O [(j, b)] (c.members.idxOf j), ∀ i ∈ c.members, i ∉ w.C →
  c.brought j i = y.2.parcels.getD (c.place i) [] ∧ w.OpensAt c j i
structure Extra (c : Lead) : Prop where
  (plan : w.x.kind = .reshare → c.mode = .running ∨ c.mode = .answers → ∃ K, c.plan = .echo (.lock K))
  (vouched : c.vouched.1 ≠ 1 ∧ (c.objections ≠ [] → c.vouched.1 ≠ 3)) (three : c.objections ≠ [] → c.log.length = 3 → c.mode = .answers)
  (long : (c.mode = .votes → 3 ≤ c.log.length) ∧ (c.mode = .seeds → 4 ≤ c.log.length))
  (lack : c.side ≠ .none → ∀ i ∈ c.lacking, c.behind.getD (c.place i) false = false)
  (held : c.mode = .seeds → c.side ≠ .none → ∀ y ∈ c.held, y.1 ∈ w.C → w.Binds c y.1 y.2)
def Tracks (c : Lead) (xs : ℕ → Member) : Prop := c.mode = .over ∨ c.locked = true ∨ c.mode = .dealing ∨
  w.Logged c ∧ w.Extra c ∧ ∀ i ∈ c.members, i ∉ w.C → w.Mem c i (xs i) ∧ w.Notes c i (xs i).seen
end World
/-- The log has grown, and what the test and the answers brought stays. -/
structure Later (c c' : Lead) : Prop where
  (batch : c'.batch = c.batch) (members : c'.members = c.members) (headers : c'.headers = c.headers) (seals : c'.seals = c.seals)
  (length : c.log.length ≤ c'.log.length) (one : partsOf c' 1 = partsOf c 1) (same : 3 ≤ c.log.length → c'.objections = c.objections)
  (three : 4 ≤ c.log.length → c.objections ≠ [] → partsOf c' 3 = partsOf c 3)
theorem elim_parts {α : Type} (c : Lead) (k : ℕ) (F : Bytes × List Bytes → α) (z : α) :
    (c.log[k]?).elim z (fun e => F (e.common, e.own)) = (partsOf c k).elim z F := by unfold partsOf; cases c.log[k]? <;> rfl
theorem msg_parts {k : ℕ} (h : partsOf c' k = partsOf c k) (m : c'.members = c.members) (i : ℕ) : msg c' k i = msg c k i := by
  unfold msg
  rw [elim_parts c' k fun p => p.1 ++ p.2.getD (c'.members.idxOf i) [], elim_parts c k fun p => p.1 ++ p.2.getD (c.members.idxOf i) [], h, m]
theorem Later.brought (h : Later c c') (j i : ℕ) : c'.brought j i = c.brought j i := by
  unfold Lead.brought
  rw [h.batch, h.members, elim_parts c' 1 fun p => cut (p.2.getD _ []) _ _, elim_parts c 1 fun p => cut (p.2.getD _ []) _ _, h.one]
theorem Later.resealed (h : Later c c') (h4 : 4 ≤ c.log.length) (ho : c.objections ≠ []) (j i : ℕ) : c'.resealed j i = c.resealed j i := by
  unfold Lead.resealed
  dsimp only
  rw [h.members, h.same (by omega), elim_parts c' 3 fun p => cut (p.2.getD _ []) _ _, elim_parts c 3 fun p => cut (p.2.getD _ []) _ _, h.three h4 ho]
theorem Later.keys (h : Later c c') : w.Keys c' i got ↔ w.Keys c i got := by
  unfold World.Keys; simp only [h.brought, h.batch, h.members]
theorem Later.opensAt (h : Later c c') {j} (o : w.OpensAt c' j i) : w.OpensAt c j i := by
  unfold World.OpensAt at *
  rw [h.brought, h.batch] at o
  exact ⟨o.1, fun h4 m => h.resealed h4 (List.ne_nil_of_mem m) j i ▸ o.2 (h4.trans h.length) (h.same (by omega) ▸ m)⟩
theorem Later.opensAt' (h : Later c c') (h4 : 4 ≤ c.log.length) {j} (o : w.OpensAt c j i) : w.OpensAt c' j i := by
  unfold World.OpensAt at *
  rw [h.brought, h.batch, h.same (by omega)]
  exact ⟨o.1, fun _ m => (h.resealed h4 (List.ne_nil_of_mem m) j i).symm ▸ o.2 h4 m⟩
theorem Later.opens (h : Later c c') (o : w.Opens c' i) : w.Opens c i := fun j hj jC => h.opensAt (o j (h.members ▸ hj) jC)
theorem Later.again (h : Later c c') {n : ℕ} (hn : n ≤ c.log.length) (hm : ∀ k < n, msg c' k i = msg c k i) {k : ℕ} (hk : k < n) :
    c'.frame k i = c.frame k i ∧ w.again c' i got k = w.again c i got k := by
  have fr (k) (hk : k < n) : c'.frame k i = c.frame k i := by
    rw [frame_eq (by have := h.length; omega), frame_eq (by omega), hm k hk]
  refine ⟨fr k hk, ?_⟩
  induction k with
  | zero => unfold World.again; rw [h.batch]; rfl
  | succ k ih => rw [again_succ, again_succ, ih (by omega), fr _ hk]
theorem World.Mem.later (m : w.Mem c i y) (h : Later c c') (hm : ∀ k < y.seen, msg c' k i = msg c k i) : w.Mem c' i y := by
  refine ⟨h.batch ▸ m.fixed, h.batch ▸ m.spare, ⟨m.seen.1, m.seen.2.trans h.length⟩, fun got k o => ?_⟩
  rw [(h.again m.seen.2 hm (by have := m.seen.1; omega)).2, World.Sim, h.members, msg_parts h.one h.members]
  exact m.sim got (h.keys.1 k) (h.opens o)
theorem World.Note.later {n k r} (m : w.Note c i n k r) (h : Later c c') (hn : n ≤ c.log.length) (hm : ∀ k < n, msg c' k i = msg c k i) :
    w.Note c' i n k r := by
  refine ⟨m.1, fun e o => ?_, fun got k' o => ?_⟩
  · have := h.same (by have := m.1; omega)
    rw [World.answerOf, h.batch, this]; exact m.2.1 e (this ▸ o)
  · rw [(h.again (w := w) (got := got) hn hm m.1).1, (h.again hn hm (by have := m.1; omega)).2]
    exact m.2.2 got (h.keys.1 k') (h.opens o)
theorem World.Logged.later (l : w.Logged c) (h : Later c c') (k : ∀ e ∈ c'.log, e.common.head? ≠ some 6 ∧ (w.x.kind = .reshare → e.common.head? ≠ some 5))
    (t : ∀ (k : ℕ) (e : Entry), c'.log[k]? = some e → e.common.head? = some 12 → k = 3 ∧ c'.objections ≠ [] ∧ e.common = [12] ∧
      ∀ i ∈ c'.members, ∃ rest, e.own.getD (c'.members.idxOf i) [] = putParties (mine c' i) ++ rest) : w.Logged c' := by
  refine ⟨?_, k, t, ?_, ?_⟩
  · obtain ⟨e, he, q⟩ := l.test
    have := h.one
    rw [partsOf, partsOf, Option.mem_def.1 he] at this
    obtain ⟨e', h1, h2⟩ := Option.map_eq_some_iff.1 this
    exact ⟨e', h1, by rw [(Prod.mk.inj h2).1, h.members, h.batch]; exact q⟩
  · simp only [h.brought, h.batch, h.members, h.headers, h.seals, Lead.place]; exact l.honest
  · unfold Lead.Straight; simp only [h.brought, h.batch, h.members, h.headers]; exact l.straight
theorem dealtAgain_eq {O : Oracles} (h : Later c c') (h3 : 3 ≤ c.log.length) (hr : ∀ i, recorded c' 2 i = recorded c 2 i) (a k) :
    c'.dealtAgain O a k = c.dealtAgain O a k := by
  have e (c : Lead) (i) (P : Bytes → Prop) : (∀ e ∈ c.log[2]?, ∀ y ∈ e.replies.getD (c.place i) none, P y) ↔ ∀ y ∈ recorded c 2 i, P y := by
    unfold recorded; cases c.log[2]? <;> simp
  unfold Lead.dealtAgain
  simp only [e, hr, h.batch, h.members, h.headers, h.seals, h.same h3]
theorem World.Binds.later {j b} (m : w.Binds c j b) (h : Later c c') (h4 : 4 ≤ c.log.length) (hr : ∀ i, recorded c' 2 i = recorded c 2 i) :
    w.Binds c' j b := by
  unfold World.Binds Lead.place
  rw [dealtAgain_eq h (by omega) hr, h.members, h.batch]
  exact fun y hy i hi hC => ⟨h.brought .. ▸ (m y hy i hi hC).1, h.opensAt' h4 (m y hy i hi hC).2⟩
theorem World.Mem.congr (m : w.Mem c i y) (e : bare z = bare y) (s : z.seen = y.seen) : w.Mem c i z :=
  ⟨m.fixed.congr e, m.spare, s ▸ m.seen, fun got k o => s ▸ ⟨(m.sim got k o).1.congr e rfl, (m.sim got k o).2⟩⟩
section
variable (hw : w.Fine) (l : w.Logged c) (f : Firm w.O c) (ht : c.task = w.x) (hf : c.Framed) (hi : i ∈ c.members) (hC : i ∉ w.C)
include hw l f ht hf hi hC
theorem World.Mem.hop (m : w.Mem c i y) {rep last} (h : w.Hop c i y rep last z) : w.Mem c i z ∧ (last = true → (y.seen = 1 ∧ rep.head? = some 11) ∨
    ∀ got, w.Keys c i got → w.Opens c i →
      ((w.again c i got (y.seen - 1)).step w.O w.H w.E w.Ends none (c.frame y.seen i)).1 = .ok rep) := by
  have s (got k o) := sim_hop (got := got) hw l f ht hf hi hC m.spare k o m.fixed (m.sim got k o).1 (m.sim got k o).2 h
  obtain ⟨h1, h2, u, coins, v, e1, -, e3, e4⟩ := id h
  have x := m.fixed.congr e1
  obtain ⟨k1, k2⟩ := handle_kept e3 x.begun
  simp only [kept, Prod.mk.injEq] at k1
  refine ⟨⟨World.Fixed.congr (y := v) ⟨k1.1.trans x.task, k1.2.1.trans x.me, k1.2.2.1.trans x.link, k1.2.2.2.1.trans x.batch,
    k1.2.2.2.2.trans x.spare, k2⟩ e4, m.spare, by omega, fun got k o => ?_⟩, fun q => or_iff_not_imp_left.2 fun n got k o =>
      ((s got k o).2.2 q).resolve_right n⟩
  have := m.seen.1
  rw [show z.seen - 1 = (y.seen - 1) + 1 by omega, again_succ, show y.seen - 1 + 1 = y.seen by omega]
  exact ⟨(s got k o).1, (s got k o).2.1⟩
theorem World.Mem.walk (m : w.Mem c i y) (h : w.Walk c i y z) : w.Mem c i z ∧ y.seen ≤ z.seen := by
  induction h with
  | stay e s => exact ⟨m.congr e s, s.ge⟩
  | hop _ h ih => exact ⟨(ih.1.hop hw l f ht hf hi hC h).1, by have := h.2.1; omega⟩
end
theorem World.Notes.mono {n n'} (h : w.Notes c i n) (le : n ≤ n') : w.Notes c i n' := fun k hk r hr => ⟨(h k hk r hr).1.trans_le le, (h k hk r hr).2⟩
/-- The messages stay. -/
theorem later_of {c c' : Lead} (l : c'.log.map (fun e => (e.common, e.own)) = c.log.map fun e => (e.common, e.own)) (b : c'.batch = c.batch)
    (m : c'.members = c.members) (h : c'.headers = c.headers) (s : c'.seals = c.seals) (o : c.log.length ≠ 2 → c'.objections = c.objections) :
    Later c c' ∧ ∀ k, partsOf c' k = partsOf c k := by
  have p (k) : partsOf c' k = partsOf c k := by simpa only [List.getElem?_map, partsOf] using congrArg (·[k]?) l
  exact ⟨⟨b, m, h, s, (by simpa using congrArg List.length l : c'.log.length = _).ge, p 1, fun q => o (by omega), fun _ _ => p 3⟩, p⟩
theorem parts_some {k : ℕ} {e : Entry} (h : partsOf c' k = partsOf c k) (he : c'.log[k]? = some e) :
    ∃ e', c.log[k]? = some e' ∧ e'.common = e.common ∧ e'.own = e.own := by
  rw [partsOf, partsOf, he] at h
  obtain ⟨e', h1, h2⟩ := Option.map_eq_some_iff.1 h.symm
  exact ⟨e', h1, Prod.mk.inj h2⟩
theorem World.Logged.same (l : w.Logged c) (h : Later c c') (p : ∀ k, partsOf c' k = partsOf c k) : w.Logged c' :=
  l.later h (fun e he => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨e', h1, h2, -⟩ := parts_some (p k) hk
    exact h2 ▸ l.kinds e' (List.mem_of_getElem? h1)) fun k e he q => by
    obtain ⟨e', h1, h2, h3⟩ := parts_some (p k) he
    obtain ⟨rfl, t⟩ := l.twelve k e' h1 (h2 ▸ q)
    unfold mine
    rw [← h2, ← h3, h.members, h.same (List.getElem?_eq_some_iff.1 h1).1.le]
    exact ⟨rfl, t⟩
/-- A message goes out. -/
theorem grown {xs : ℕ → Member} (t : w.Takes d M a) (hm : d.mode ≠ .dealing) (ho : d.mode ≠ .over) (l : w.Logged d) (x : w.Extra d) {e} (g : Grows d a e)
    (fair : e.book.Fair w.C w.x) (m : ∀ i ∈ d.members, i ∉ w.C → w.Mem d i (xs i) ∧ ∀ k, 1 ≤ k → ∀ r ∈ recorded d k i,
      w.Note d i (xs i).seen k r ∨ k = 1 ∧ d.log.length = 2 ∧ ∃ b, (i, b) ∈ a ∧ b.head? = some 11) : w.Tracks e xs := by
  obtain ⟨d₁, common, own, mode, n, rfl, lk, m1, h6, rs, h12, ob, sd, vo, er⟩ := g
  have f := t.sorted.toFirm
  have l2 := (t.sorted.toOpen.tested hm).1
  obtain ⟨n1, p1⟩ := later_of n.log n.batch n.members n.headers n.seals n.objections
  have nl := n.length
  have old (k) (hk : k < d.log.length) : (d₁.send common own mode).2.log[k]? = d₁.log[k]? := List.getElem?_append_left (nl ▸ hk)
  have new : (d₁.send common own mode).2.log[d.log.length]? = some ⟨common, own, d₁.batch.listed.map fun _ => none⟩ := by
    rw [← nl]; exact List.getElem?_concat_length
  have len : (d₁.send common own mode).2.log.length = d.log.length + 1 := by simp [Lead.send, nl]
  have po (k) (hk : k < d.log.length) : partsOf (d₁.send common own mode).2 k = partsOf d k := by rw [partsOf, old k hk]; exact p1 k
  have lt : Later d (d₁.send common own mode).2 := { n1 with length := by omega, one := po 1 (by omega), three := fun _ _ => po 3 (by omega) }
  have cases (k : ℕ) (e : Entry) (he : (d₁.send common own mode).2.log[k]? = some e) : k < d.log.length ∨ k = d.log.length ∧ e.common = common ∧ e.own = own := by
    have := (List.getElem?_eq_some_iff.1 he).1
    rcases Nat.lt_or_ge k d.log.length with q | q
    · exact .inl q
    · obtain rfl : k = d.log.length := by omega
      cases new.symm.trans he; exact .inr ⟨rfl, rfl, rfl⟩
  have l1 := l.same n1 p1
  have vl : d.vouched.1 < d.log.length := t.sorted.tagged.elim (fun e => by omega) fun ⟨_, he, _⟩ => (List.getElem?_eq_some_iff.1 he).1
  refine .inr (.inr (.inr ⟨l.later lt (fun e he => ?_) fun k e he q => ?_, ⟨fun r q => ?_, ?_, fun o q => ob o (by omega), ⟨fun _ => by omega,
    fun q => by have := x.long.1 (sd q); omega⟩, fun q => absurd (n.side.trans t.sorted.side) q, fun _ q => absurd (n.side.trans t.sorted.side) q⟩,
    fun i hi hC => ?_⟩))
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    rcases cases k e hk with q | ⟨-, q, -⟩
    · exact l1.kinds e (List.mem_of_getElem? (old k q ▸ hk))
    · exact q ▸ ⟨h6, fun r => (rs (t.task ▸ r)).1⟩
  · rcases cases k e he with q' | ⟨rfl, q1, q2⟩
    · exact l1.twelve k e (old k q' ▸ he) q
    · obtain ⟨a1, a2, a3⟩ := h12 (q1 ▸ q)
      obtain ⟨-, b2, b3⟩ := (t.node (.inr a1)).first a1
      have := n.objections (by omega)
      exact ⟨b2, this ▸ b3, q1 ▸ a2, by unfold mine; rw [q2, lt.members, show (d₁.send common own mode).2.objections = _ from this]; exact a3⟩
  · obtain ⟨p, md⟩ := (rs (t.task ▸ r)).2 q
    exact (show d₁.plan = _ from p) ▸ x.plan r md
  · show d₁.vouched.1 ≠ 1 ∧ (d₁.objections ≠ [] → d₁.vouched.1 ≠ 3)
    have := x.vouched
    refine ⟨by omega, fun o => ?_⟩
    by_cases q : d.log.length = 2
    · omega
    rw [n.objections q] at o
    rcases vo with e | e | ⟨e, a⟩
    exacts [e ▸ this.2 o, by omega, fun q => a (x.three o (e ▸ q))]
  replace hi : i ∈ d.members := n.members ▸ hi
  obtain ⟨m1, m2⟩ := m i hi hC
  have ms (k) (hk : k < (xs i).seen) := msg_parts (po k (hk.trans_le m1.seen.2)) lt.members i
  refine ⟨m1.later lt ms, fun k hk r hr => ?_⟩
  have kl : k < d.log.length := by
    by_contra q
    rcases Nat.lt_or_ge d.log.length k with q | q'
    · rw [recorded, List.getElem?_eq_none (by omega)] at hr; cases hr
    · rw [recorded, show k = d.log.length by omega, new, Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_map] at hr
      cases q : d₁.batch.listed[(d₁.send common own mode).2.place i]? <;> simp [q] at hr
  have e1 : recorded (d₁.send common own mode).2 k i = recorded d₁ k i := by rw [recorded, old k kl]; rfl
  rw [e1] at hr
  have e2 := (n.notes k i).resolve_right fun q => by rw [q] at hr; cases hr
  refine ((m2 k hk r (e2 ▸ hr)).resolve_right ?_).later lt m1.seen.2 ms
  rintro ⟨rfl, q, b, hb, h11⟩
  have li := f.members.2 i hi
  have gd := (t.good _ hb hC).2
  have md : d.mode = .running := by
    cases q' : d.mode
    case running => rfl
    case dealing => exact absurd q' hm
    case answers => have := ((t.node (.inr q')).first q').2.1; omega
    case votes => have := x.long.1 q'; omega
    case seeds => have := x.long.2 q'; omega
    case «over» => exact absurd q' ho
  have nd := t.node (.inl md)
  rw [md] at gd
  refine (er md ?_ q _ hb h11 (by have := f.entry li; have := f.fits.1; dsimp only; omega)).elim (fun lie => ?_) fun q => by rw [q] at hr; cases hr
  · rw [nd.plan, tag_map]
    cases M <;> simp only [tagOf, ne_eq, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, not_false_eq_true, Nat.zero_ne_add_one]
    obtain ⟨_, e, -⟩ := gd
    rw [show b = _ from e] at h11; cases h11
  · have := fair.2.1 i (t.task ▸ f.within i li) hC
    rw [show (d₁.send common own mode).2.book = d₁.book from rfl, lie] at this; cases this
end Gyre.Party.Naming

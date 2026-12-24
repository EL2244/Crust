import Sylvanite.Proof.Math.Tokens.System
/-! The invariant of one client object, state by state. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type}

def Action.isKey : Action N A W → Bool | .validate .. | .load .. => true | _ => false

abbrev Past (N A W : Type) := List (Action N A W × Event N A W)

def blinds (l : Past N A W) : ℕ := (l.filter fun x => x.1.isBlind).length
def fins (l : Past N A W) : ℕ := (l.filter fun x => x.1.isFinalize).length
def Unsent (l : Past N A W) : Prop := ∀ x ∈ l, ¬ x.1.isPost ∧ ¬ x.1.isFinalize
def Quiet (l : Past N A W) : Prop := Unsent l ∧ ∀ x ∈ l, ¬ x.1.isBlind

def Walled (l : Past N A W) : Prop := ∀ x ∈ l, x.1.onWallet

variable (c : Config L) (o : Obj L N A W)

def NoFail : Prop := ¬ ∃ x ∈ o.cur, Failure c x

/-- What the start of the operation settles. -/
def Aim (p : Plan) : Prop := p.op = o.op ∧ p.now = o.now ∧
  (∃ y, o.For c p.cell y ∧ p.ext = y.ext ∧ p.digest = digest c y) ∧ p.till = till c o.now

def GoalOk (g : Plan) : Prop := Aim c o g ∧ o.op = 1 ∧ Quiet o.cur

def PlanOk (p : Plan) : Prop :=
  p.op = o.op ∧ p.now = o.now ∧ ∃ d, o.Uses c d ∧ (p.till = till c o.now ∧ ∀ e, p.key = some e → Picked c o.now d e) ∧
    requestUrl c (L.consUri d) = .ok p.url ∧ o.Chose c p.digest p.ext

def KeyOk (p : Plan) (e : Entry) : Prop :=
  PlanOk c o p ∧ p.key = some e ∧ (o.op = 1 ∧ o.Noted c p.cell) ∧ L.entryOk e = true ∧ e.kind = c.kind.value

/-- The write that notes the period. -/
def Marks (p : Plan) (old new : Bytes) : Prop :=
  ∃ t, L.readTimes old = some t ∧ t[p.cell]? ≠ some (tick c o.now) ∧
    new = L.writeTimes (marked t c.cells.length p.cell (tick c o.now))

def Posted : Prop := o.op = 1 ∧ ∃ x ∈ o.cur, x.1.isPost

def Held (p : Plan) (e : Entry) : Prop := KeyOk c o p e ∧ slot o.hist = some e.key

def Counted : Prop :=
  ∃ old t, L.readTimes old = some t ∧ (recent t o.now).length < c.failures ∧
    (.swap 3 old (L.writeTimes (recent t o.now ++ [o.now])), .flag true) ∈ o.cur

def Drawn (ns : List N) : Prop :=
  (.random (c.kind.outputs * c.count), .nonces ns) ∈ o.cur ∧ ns.length = c.kind.outputs * c.count

/-- The conclusion of `ShowOk`. -/
def Shown (x : Cred N A) : Prop :=
  o.op = 0 ∧ x.inp.kind = c.kind.value ∧ o.Chose c x.inp.digest x.ext ∧ ((∀ y ∈ o.cur, y.1.onWallet) ∧ o.now < x.ends) ∧
    ∃ old w, (.readW, .wallet old (some w)) ∈ o.cur ∧
      (pick c.kind.value ⟨0, o.now, 0, till c o.now, none, [], x.inp.digest, x.ext⟩ w.held).1 = some x ∧
      ∃ new, (.swapW old new, .flag true) ∈ o.cur ∧ new.held.Sublist w.held ∧
        new.held.length < w.held.length ∧ (x :: new.held).Subperm w.held ∧ new.version ≤ top

def EndOk (e : End N A) : Prop := o.op = 1 ∧ ∀ x, e ≠ .show x

def Signed (p : Plan) (got : List (Cred N A)) : Prop :=
  ∃ e, KeyOk c o p e ∧ ∀ x ∈ got, x.inp.kind = c.kind.value ∧ x.inp.digest = p.digest ∧
    x.inp.keyId = L.sha e.key ∧ x.ext = p.ext ∧ x.ends = till c o.now

def Inv (m : Memory) : At L N A → Action N A W → Prop
  | .idle, a => a.ends ∧ (¬ NoFail c o → ∃ e, a = .fail e) ∧ ∀ x, a = .header x → Shown c o x
  | .dueRead g, a => a = .read 0 ∧ GoalOk c o g
  | .list g old new, a => a = .list ∧ GoalOk c o g ∧ Marks c o g old new
  | .dueSwap g, a => (∃ x y, a = .swap 0 x y) ∧ GoalOk c o g ∧ PlanOk c o g ∧
      ∀ x y, a = .swap 0 x y → Marks c o g x y
  | .takeRead p, a => a = .readW ∧ (Aim c o p ∧ Walled o.cur) ∧ o.op = 0 ∧ Quiet o.cur
  | .takeSwap x, a => Walled o.cur ∧ o.op = 0 ∧ Quiet o.cur ∧ ∃ p old w, (Aim c o p ∧
      (.readW, .wallet old (some w)) ∈ o.cur ∧ w.version + 1 ≤ top) ∧ (pick c.kind.value p w.held).1 = some x ∧
        a = .swapW old ⟨w.version + 1, (pick c.kind.value p w.held).2⟩
  | .keyRead p e, a => a = .read 1 ∧ KeyOk c o p e ∧ m.loaded = [] ∧ Quiet o.cur
  | .keyCheck p e old, a =>
      a = .check (keyText L e) (tagOf old) ∧ KeyOk c o p e ∧ m.loaded = [] ∧ Quiet o.cur ∧ c.sealed = true
  | .keyOld p e old, a => KeyOk c o p e ∧ m.loaded = [] ∧ Quiet o.cur ∧ (a = .validate e.key old ∨
      a = .load e.key (body old) ∧ c.sealed = true ∧ (.check (keyText L e) (tagOf old), .flag true) ∈ o.cur)
  | .keyGet p e _, a => a = .get (keyUrl c e) c.kind.maxPublicKey ∧ KeyOk c o p e ∧ m.loaded = [] ∧ Quiet o.cur
  | .keyNew p e _ pk, a => a = .validate e.key pk ∧ KeyOk c o p e ∧ m.loaded = [] ∧ Quiet o.cur
  | .keySeal p e _ short, a => a = .seal (keyText L e) ∧ Held c o p e ∧ Quiet o.cur ∧
      ∃ pk, (.validate e.key pk, .bytes short) ∈ o.cur
  | .keySwap p e, a => (∃ x y, a = .swap 1 x y) ∧ Held c o p e ∧ Quiet o.cur
  | .beginRead p e _, a => a = .read 3 ∧ Held c o p e ∧ o.op = 1 ∧ Quiet o.cur
  | .beginSwap p e _, a => Held c o p e ∧ o.op = 1 ∧ Quiet o.cur ∧ ∃ old t, L.readTimes old = some t ∧
      (recent t o.now).length < c.failures ∧ a = .swap 3 old (L.writeTimes (recent t o.now ++ [o.now]))
  | .nonces p e, a => a = .random (c.kind.outputs * c.count) ∧ Held c o p e ∧ o.op = 1 ∧ Quiet o.cur ∧ Counted c o
  | .blind p e ns reqs, a => a = .blind (inputs c p e ns reqs.length) p.ext ∧ Held c o p e ∧ o.op = 1 ∧
      Unsent o.cur ∧ NoFail c o ∧ Counted c o ∧ Drawn c o ns ∧ blinds o.cur = reqs.length ∧
      reqs.length < max 1 c.count ∧ ∀ xs tag ev, (.blind xs tag, ev) ∈ o.cur →
        tag = p.ext ∧ ∀ x ∈ xs, x.keyId = L.sha e.key ∧ x.digest = p.digest
  | .post p e _, a => (∃ b l, a = .post p.url c.form b l) ∧ KeyOk c o p e ∧ o.op = 1 ∧ Unsent o.cur ∧ NoFail c o ∧
      blinds o.cur = max 1 c.count
  | .finalize p e _ _ parts i, a => (∃ r, a = .finalize r) ∧ KeyOk c o p e ∧ o.op = 1 ∧ NoFail c o ∧
      blinds o.cur = max 1 c.count ∧ fins o.cur = i ∧ (i = 0 ∨ i < parts.length) ∧
      ∃ u f b l ev, (.post u f b l, ev) ∈ o.cur ∧ responses c ev = .ok parts
  | .addRead p got, a => a = .readW ∧ Signed c o p got ∧ Posted o ∧ NoFail c o
  | .addSwap p got, a => (∃ x y, a = .swapW x y) ∧ Signed c o p got ∧ Posted o ∧ NoFail c o
  | .refundRead _ e _, a => a = .read 3 ∧ EndOk o e ∧ NoFail c o
  | .refundSwap _ e _, a => (∃ x y, a = .swap 3 x y) ∧ EndOk o e ∧ NoFail c o
  | .forgetRead, a => a = .readW ∧ Quiet o.cur ∧ o.op = 3
  | .forgetSwap, a => (∃ x y, a = .swapW x y) ∧ Quiet o.cur ∧ o.op = 3

def MemOk (m : Memory) : Prop := m.loaded ≠ [] → slot o.hist = some m.loaded

/-- `x` may follow the history of `o`. -/
def Good (x : Next L N A W) : Prop := MemOk o x.1 ∧ Inv c o x.1 x.2.1 x.2.2

/-- The history after an event. -/
def Obj.after (ev : Event N A W) : Obj L N A W :=
  { o with cur := (o.act, ev) :: o.cur, hist := (o.act, some ev) :: o.hist }

variable {c o} {ev : Event N A W}

@[simp] theorem after_op : (o.after ev).op = o.op := rfl
@[simp] theorem after_now : (o.after ev).now = o.now := rfl
@[simp] theorem after_field : (o.after ev).field = o.field := rfl
@[simp] theorem after_origin : (o.after ev).origin = o.origin := rfl
@[simp] theorem after_cur : (o.after ev).cur = (o.act, ev) :: o.cur := rfl
@[simp] theorem after_hist : (o.after ev).hist = (o.act, some ev) :: o.hist := rfl

theorem slot_skip {a : Action N A W} (h : a.isKey = false) (e l) : slot ((a, e) :: l) = slot l := by
  cases a <;> simp_all [Action.isKey, slot]

theorem Quiet.noFail (h : Quiet o.cur) : NoFail c o := by
  rintro ⟨⟨a, e⟩, hx, hf⟩
  have h1 := h.1 _ hx; have h2 := h.2 _ hx
  cases a <;> simp_all [Failure, Action.isBlind, Action.isFinalize]

theorem Quiet.cons {l : Past N A W} (h : Quiet l) {a} (h1 : a.isPost = false) (h2 : a.isFinalize = false)
    (h3 : a.isBlind = false) (e) : Quiet ((a, e) :: l) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rcases List.mem_cons.1 hx with rfl | hx
  · simp [h1, h2]
  · exact h.1 _ hx
  · simp [h3]
  · exact h.2 _ hx

theorem Quiet.blinds {l : Past N A W} (h : Quiet l) : blinds l = 0 := by
  simpa [Client.blinds, List.filter_eq_nil_iff] using fun a b hx => by simpa using h.2 _ hx

theorem Unsent.fins {l : Past N A W} (h : Unsent l) : fins l = 0 := by
  simpa [Client.fins, List.filter_eq_nil_iff] using fun a b hx => by simpa using (h _ hx).2

theorem NoFail.after (h : NoFail c o) (h' : ¬ Failure c (o.act, ev)) : NoFail c (o.after ev) := by
  rintro ⟨x, hx, hf⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h' hf
  · exact h ⟨x, hx, hf⟩

theorem Uses.after {d} (h : o.Uses c d) : (o.after ev).Uses c d := let ⟨t, a, b⟩ := h; ⟨t, .tail _ a, b⟩

theorem Noted.after {i} (h : o.Noted c i) : (o.after ev).Noted c i :=
  let ⟨y, old, t, a, b, d, e⟩ := h; ⟨y, old, t, a, b, d, .tail _ e⟩

theorem Posted.after (h : Posted o) : Posted (o.after ev) := ⟨h.1, h.2.imp fun _ x => ⟨.tail _ x.1, x.2⟩⟩

theorem PlanOk.after {p} (h : PlanOk c o p) : PlanOk c (o.after ev) p :=
  let ⟨h1, h2, d, h3, h4⟩ := h; ⟨h1, h2, d, Uses.after h3, h4⟩

theorem KeyOk.after {p e} (h : KeyOk c o p e) : KeyOk c (o.after ev) p e :=
  ⟨h.1.after, h.2.1, ⟨h.2.2.1.1, Noted.after h.2.2.1.2⟩, h.2.2.2⟩

theorem Held.after {p e} (h : Held c o p e) (ha : o.act.isKey = false) : Held c (o.after ev) p e :=
  ⟨h.1.after, (slot_skip ha _ _).trans h.2⟩

theorem MemOk.after {m} (h : MemOk o m) (ha : o.act.isKey = false) : MemOk (o.after ev) m :=
  fun hm => (slot_skip ha _ _).trans (h hm)

theorem Counted.after (h : Counted c o) : Counted c (o.after ev) :=
  let ⟨a, t, h1, h2, h3⟩ := h; ⟨a, t, h1, h2, .tail _ h3⟩

theorem Signed.after {p got} (h : Signed c o p got) : Signed c (o.after ev) p got :=
  let ⟨e, h1, h2⟩ := h; ⟨e, h1.after, h2⟩

theorem Aim.chose {p} (h : Aim c o p) : o.Chose c p.digest p.ext := let ⟨_, _, ⟨y, a, b⟩, _⟩ := h; ⟨_, y, a, b⟩

/-! ### Choosing -/

theorem Acceptable.serves {x origin y} (h : Acceptable c origin x y) : serves c x y = true := by
  have := h.ext; have := h.cell.2
  cases ht : c.kind.tagged <;> simp_all [Client.serves]; tauto

theorem fits_ok {x origin i} (ho : (∀ l ∈ c.origins, origin ∈ l) ∧ L.bare origin ≠ [])
    (h : fits c x origin = .ok i) : ∃ y, c.cells[i]? = some y ∧ Acceptable c origin x y ∧
      ∀ z ∈ c.cells.take i, ¬ Acceptable c origin x z := by
  unfold fits at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  cases h
  simp only [ne_eq, not_not, not_or, Bool.not_eq_false] at h1 h2
  have s := List.findIdx_getElem (w := h3)
  simp only [serves, decide_eq_true_eq] at s
  refine ⟨_, List.getElem?_eq_getElem h3, ⟨ho.1, h1, h2.1, ⟨List.getElem_mem _, s.1.symm⟩, s.1 ▸ h2.2.2, h2.2.1,
    fun t => by have := s.2; simp only [t, reduceCtorEq, false_or] at this; exact this.imp_right .symm, ho.2⟩, fun z hz A => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have := List.not_of_lt_findIdx (p := serves c x) (xs := c.cells) (i := j) (by rw [List.length_take] at hj; omega)
  have b := A.serves
  rw [List.getElem_take] at b
  rw [b] at this; cases this

theorem Acceptable.fits {x origin y} (h : Acceptable c origin x y) :
    fits c x origin = .ok (c.cells.findIdx (Client.serves c x)) := by
  unfold Client.fits
  dsimp only
  rw [if_neg (not_not.2 h.kind), if_neg (by simp [h.issuer, h.context, h.cell.2, h.info]),
    if_pos (List.findIdx_lt_length_of_exists ⟨y, h.cell.1, h.serves⟩)]

theorem first_ok {origin} (ho : (∀ l ∈ c.origins, origin ∈ l) ∧ L.bare origin ≠ []) {l e i}
    (h : first c origin l e = .ok i) : ∃ y, c.cells[i]? = some y ∧ First c origin l i y := by
  induction l generalizing e with
  | nil => cases h
  | cons x xs ih =>
    unfold first at h
    split at h
    · rename_i hx; cases h
      obtain ⟨y, a, b, d⟩ := fits_ok ho hx
      exact ⟨y, a, [], x, xs, rfl, b, d, nofun⟩
    · rename_i hx
      obtain ⟨w, q, pre, y, post, rfl, a, d, b⟩ := ih h
      refine ⟨w, q, x :: pre, y, post, rfl, a, d, fun z hz e A => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · rw [A.fits] at hx; cases hx
      · exact b z hz e A

theorem choose_ok {origin l i} (h : choose c l origin = .ok i) : ∃ y, c.cells[i]? = some y ∧ First c origin l i y := by
  unfold choose at h
  split_ifs at h with h1
  exact first_ok ⟨fun l hl => by_contra fun hn => h1 (.inl ⟨l, hl, hn⟩), fun e => h1 (.inr e)⟩ h

theorem First.choose {origin l i y} (hy : c.cells[i]? = some y) (h : First c origin l i y) : choose c l origin = .ok i := by
  obtain ⟨pre, x, post, rfl, a, b, d⟩ := h
  have ho : (∀ l ∈ c.origins, origin ∈ l) ∧ L.bare origin ≠ [] := ⟨a.origins, a.named⟩
  have e : fits c x origin = .ok i := by
    obtain ⟨y', a', b', d'⟩ := fits_ok ho a.fits
    rw [a.fits]; congr 1
    rcases lt_trichotomy (c.cells.findIdx (serves c x)) i with q | q | q
    · exact absurd b' (b _ (List.mem_iff_getElem?.2 ⟨_, (List.getElem?_take_of_lt q).trans a'⟩))
    · exact q
    · exact absurd a (d' _ (List.mem_iff_getElem?.2 ⟨_, (List.getElem?_take_of_lt q).trans hy⟩))
  unfold Client.choose
  rw [if_neg (by rintro (⟨l, hl, n⟩ | n); exacts [n (ho.1 l hl), ho.2 n])]
  generalize Err.unsupported = er
  induction pre generalizing er with
  | nil => simp [first, e]
  | cons z zs ih =>
    rw [List.cons_append, first]
    split
    · obtain ⟨y', -, A, -⟩ := fits_ok ho ‹_›; exact absurd A (d z (.head _) _)
    · exact ih (fun x hx => d x (.tail _ hx)) _

theorem pick_congr {k} {p q : Plan} (h1 : p.now = q.now) (h2 : p.digest = q.digest) (h3 : p.ext = q.ext)
    (h4 : p.till = q.till)
    (l : List (Cred N A)) : pick k p l = pick k q l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [pick, ih, Plan.Live, Plan.Fit, Plan.Takes, h1, h2, h3, h4]; rfl

theorem pick_sub (k) (p : Plan) (l : List (Cred N A)) : (pick k p l).2.Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold pick; split_ifs
    · exact (List.filter_sublist).cons _
    · exact ih.cons_cons _
    · exact ih.cons _

theorem pick_some {k} {p : Plan} {l : List (Cred N A)} {x} (h : (pick k p l).1 = some x) :
    p.Live k x ∧ p.Takes x ∧ (pick k p l).2.length < l.length := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold pick at h ⊢; split_ifs at h ⊢ with h1 h2
    · cases h; exact ⟨h1, h2, Nat.lt_succ_of_le (List.length_filter_le ..)⟩
    · obtain ⟨a, b, d⟩ := ih h; exact ⟨a, b, by simpa using d⟩
    · obtain ⟨a, b, d⟩ := ih h; exact ⟨a, b, by simp; omega⟩

theorem pick_subperm {k} {p : Plan} {l : List (Cred N A)} {x} (h : (pick k p l).1 = some x) :
    (x :: (pick k p l).2).Subperm l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold pick at h ⊢; split_ifs at h ⊢ with h1 h2
    · cases h; exact (List.filter_sublist.cons_cons _).subperm
    · exact (List.Perm.swap ..).subperm.trans ((List.subperm_cons _).2 (ih h))
    · exact (ih h).trans (List.sublist_cons_self ..).subperm

theorem toWallet_lt {ev : Event N A W} {old w} (h : ev.toWallet = .ok (old, w)) : w.version + 1 ≤ top := by
  rcases ev with _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> try cases h
  simp only [Event.toWallet] at h
  split at h <;> cases h
  assumption

end Sylvanite.Tok.Client

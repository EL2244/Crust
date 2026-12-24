import MoulinCores.Proof.Engine.First.SendsBook
import MoulinCores.Proof.Engine.SimLate

/-! # The steps after the message -/
noncomputable section
namespace MoulinCores.Run
namespace Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Over Core Client AfterMessage
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
open First (desk replies moved)
variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
  {N : Counts} {k₀ k : p.Party → F.Weights} {s : First.Copy F C C'} {V : Wire.Desk F.rings} {key : Key} {g : Wire.First.State F.rings} {m : Mem F}
  {x : MoulinCores.Call p} {reply : Tag F.rings}

/-- The sender and label of a message, with the request of its batch. -/
def aim {R : Wire.Rings p} (B : Book p) (sends : Option (p.Party × Label R)) : Option ((p.Party × Label R) × MoulinCores.Request p) :=
  sends.bind fun u => (B.requests[u.2.attempt.1]?).map (u, ·)
/-- The kept entries after a message. -/
def keep {R : Wire.Rings p} (kept : Name → p.Party → Tag R) (j : p.Party) : (l : Label R) → l.Msg → Name → p.Party → Tag R
  | .stage a .., u => update kept a (update (kept a) j (u.2.2 j)) | _, _ => kept
/-- A desk after a step with the result `e`. -/
def stepped (x : MoulinCores.Call p) (W : Wire.Desk F.rings) (e : x.Reply × Book p) : Wire.Desk F.rings :=
  { W with book := e.2, tested := (W.note (fun _ => default) (unmarked _) e.2 x e.1).1.tested }
variable (panel key) in
/-- The game, after the step of its book. -/
def restG {R : Wire.Rings p} (C C₁ : Finset p.Party) (x : MoulinCores.Call p) (reply : Tag R) (g : Wire.First.State R) (e : x.Reply × Book p) :
    Wire.First.Code R ((x.Reply × Option ((l : Label R) × l.Msg) × Prop) × Wire.First.State R) :=
  let o := g.desk.note (fun _ => {}) 0 e.2 x e.1; let g' : Wire.First.State R := { g with desk := o.1 }
  match aim e.2 o.2, testing e.2 x e.1 with
  | some ((j, l), req), _ => (fun u => ((e.1, some ⟨l, l.shown j u⟩, False), { g' with kept := keep g.kept j l u })) <$> g'.send panel C C₁ key req j l
  | none, some (a, j, v) => (fun K : p.Party → R.Weights =>
      let ok := reply + g.kept a j = tagOf (tagKey C₁ (o.1.at' none 0).tagKey K j) (fun y => R.upTop (R.digitsOf (o.1.lead a) v.top y)) fun i => R.upLow (v.low i)
      ((e.1, none, ok), { g' with desk := { o.1 with checked := if ok then insert (a, j) o.1.checked else o.1.checked } })) <$> Wire.First.look .tagKeys
  | none, none => pure ((e.1, none, False), g')
theorem move_late {R : Wire.Rings p} (C₁ : Finset p.Party) (g : Wire.First.State R) (reply) (hx : Late x) (ad : g.desk.Admits N x) :
    Wire.First.move panel C C₁ N key (.call x (fun _ => {}) 0 reply) g = (hashes x g.desk.book).via
      (fun z => call (R := Two (fun _ => Out) Wire.First.Table.Val) (.inl z)) >>= fun u => restG panel key C C₁ x reply g (effect C g.desk.book u x) := by
  rw [Wire.First.move, if_pos ad, serve_step C N (fun z => call (R := Two (fun _ => Out) Wire.First.Table.Val) (.inl z)) _ g.vault (fun _ => rfl)
    (fun z hz => by simp [hz]) hx, bind_map_left]
  refine congrArg _ (funext fun u => ?_)
  dsimp only [restG, aim]
  generalize effect C g.desk.book u x = e
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> (try exact hx.elim) <;> (try cases x) <;> first
    | exact hx.elim
    | (generalize Option.bind _ _ = o
       generalize testing _ _ _ = t
       rcases o with _ | ⟨⟨j, l⟩, r⟩
       · rcases t with _ | ⟨a, j, v⟩
         exacts [rfl, bind_pure_comp ..]
       · cases l <;> exact bind_pure_comp ..)
variable (panel key) in
/-- The client, after the step of the book. -/
def restC (f : F.Front) (x : MoulinCores.Call p) (reply : Tag F.rings) (m : Mem F) (e : x.Reply × Book p) :
    Client.Code F C C' ((x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop) × Mem F) :=
  let o := (desk f m.more).note (fun _ => {}) 0 e.2 x e.1
  match aim e.2 o.2, testing e.2 x e.1 with
  | some ((j, l), req), _ => (fun u => ((e.1, some ⟨l, l.shown j u⟩, False), { m with kept := keep m.kept j l u })) <$>
      send panel key { f with desk := { f.desk with book := e.2, tested := o.1.tested } } m.more req j l
  | none, some (a, j, v) => after (Wire.First.look .tagKeys) >>= fun K => (fun h : Held F =>
      let ok := reply + m.kept a j + replies h.shown a.2 j = tagOf (tagKey (R := F.rings) C'.1 m.more.key.tagKey K j)
        (fun y => F.rings.upTop (F.rings.digitsOf h.lead v.top y)) fun i => F.embQ (v.low i - moved h.shown a.2 i)
      ((e.1, none, ok), { m with more := { m.more with checked := if ok then insert (a, j) m.more.checked else m.more.checked } })) <$>
        extra (.signer j a 0 0)
  | none, none => pure ((e.1, none, False), m)
omit D in
theorem act_late (f : F.Front) (h : Late x ∧ (desk f m.more).Admits N x) :
    act (C := C) (C' := C') panel N key f (.late x reply) m = extra (.book x) >>= restC panel key f x reply m := by
  show (if _ then _ else _) = _
  rw [if_pos h]
  refine congrArg _ (funext fun ⟨r, B⟩ => ?_)
  dsimp only [restC, aim]
  generalize Option.bind _ _ = o
  generalize testing _ _ _ = t
  rcases o with _ | ⟨⟨j, l⟩, r⟩
  · rcases t with _ | ⟨a, j, v⟩
    · rfl
    · dsimp only; simp only [bind_pure_comp]
  · cases l <;> exact bind_pure_comp ..
theorem serve_book (hx : Late x) (c : F.Copy C C') (U y) : (extra (.book x)).serve (serviceT N X key) ((c, V, U, y), k) =
    (hashes x c.desk.book).via hashY >>= fun u => (hashes x V.book).via hashY >>= fun u' => pure (effect C c.desk.book u x,
      ({ c with desk := stepped x c.desk (effect C c.desk.book u x) }, stepped x V (effect C V.book u' x), U, y), k) := by
  have one (W : Wire.Desk F.rings) : Client.up (booked (C := C) (C' := C') N x W) =
      (fun u => (effect C W.book u x, stepped x W (effect C W.book u x))) <$> (hashes x W.book).via hashY := by
    rw [booked, if_pos hx, via_step C N hashed _ (fun _ => rfl) (fun _ => rfl) hx, Functor.map_map, Client.up, via_map, via_via]
    simp only [hashed, via_call]; rfl
  rw [extra, Client.core, serve_call]
  show Client.up (booked N x c.desk >>= fun r => booked N x V >>= fun r' => pure (r.1, ({ c with desk := r.2 }, r'.2, U, y), k)) = _
  rw [Client.up, via_bind]
  simp only [via_bind, via_pure]
  simp only [Client.up] at one
  erw [one, one]
  simp only [bind_map_left]
/-- The weighted shift for an attempt. -/
def weighedAt (s : First.Copy F C C') (B : Book p) (a : Name) : p.Party → p.Party → Tag F.rings := B.requests[a.1]?.elim 0 fun req => s.weighed req a
/-- The reply of Check that the translator hands on. -/
def handed (s : First.Copy F C C') (x : MoulinCores.Call p) (reply : Tag F.rings) (e : x.Reply × Book p) : Tag F.rings :=
  (testing e.2 x e.1).elim 0 fun (a, j, _) => reply + replies (s.shown j a.1) a.2 j - weighedAt s e.2 a j j + s.moveTag a j
/-- The message with the known shifts taken off. -/
def mended (s : First.Copy F C C') (B : Book p) : Option (p.Party × Label F.rings) → Option ((l : Label F.rings) × l.Msg) → Option ((l : Label F.rings) × l.Msg)
  | some (j, _), some ⟨.stage a t v, m⟩ => some ⟨.stage a t v, m.1, m.2.1, fun i =>
      if t = p.last ∧ i ≠ j ∧ ∃ req, B.requests[a.1]? = some req ∧ i ∈ p.signers req.crew then m.2.2 i - weighedAt s B a j i else m.2.2 i⟩
  | _, m => m
/-- The translator, after the reply of the game. -/
def restT (s : First.Copy F C C') (x : MoulinCores.Call p) (e : x.Reply × Book p) (r : x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop) :
    (x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop) × First.Copy F C C' :=
  let o := (desk s.base.toFront s.more).note (fun _ => {}) 0 e.2 x e.1
  ((r.1, mended s e.2 o.2 r.2.1, r.2.2), { s with
    base := { s.base with desk := { s.base.desk with book := e.2, tested := o.1.tested } }
    more := { s.more with checked := (testing e.2 x e.1).elim s.more.checked fun (a, j, _) => if r.2.2 then insert (a, j) s.more.checked else s.more.checked } })
theorem copy_late (h : Late x ∧ (desk s.base.toFront s.more).Admits N x) : First.Copy.move panel N X (.late x reply) s =
    (hashes x s.base.desk.book).via (fun z => First.relay (.inl z)) >>= fun u => let e := effect C s.base.desk.book u x
      restT s x e <$> First.relay (.inr (.call x (fun _ => {}) 0 (handed s x reply e))) := by
  show (if _ then _ else _) = _
  rw [if_pos h, via_step C N (fun z => First.relay (.inl z)) _ (fun _ => rfl) (fun _ => rfl) h.1, bind_map_left]
  exact congrArg _ (funext fun u => bind_pure_comp ..)
variable [E : FirstDraws]
theorem codeE_late (h : Late x ∧ (desk s.base.toFront s.more).Admits N x) (ad : g.desk.Admits N x) : codeE panel N X key (.inr (.late x reply)) (s, g) =
    (hashes x s.base.desk.book).via hashY >>= fun u => (hashes x g.desk.book).via hashY >>= fun u' => let e := effect C s.base.desk.book u x
      (fun r => ((restT s x e r.1).1, (restT s x e r.1).2, r.2)) <$> onFirst (restG panel key C C'.1 x (handed s x reply e) g (effect C g.desk.book u' x)) := by
  rw [codeE_move, copy_late h, serveE, serve_seq, serve_via, show (fun z g => (First.relay (F := F) (C := C) (C' := C') (.inl z)).serve _ g) =
    fun z g => (·, g) <$> hashY z from funext₂ fun _ _ => serve_call .., serve_still, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun u => ?_)
  dsimp only
  rw [← serveE, serveE_map, serveE_move, E.other _ _ _ _ _ _ _ (fun y _ _ _ z => by
    cases z; have := h.1; rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | trivial | (cases x <;> first | trivial | exact this.elim)),
    move_late _ _ _ h.1 ad, onFirst_bind, onFirst, via_via, Functor.map_map, _root_.map_bind]
  simp only [via_call]

omit E in
theorem fine_step (fi : Fine s.base V) (u) (t) (ht : (stepped x V (effect C V.book u x)).tested = t) :
    Fine { s.base with desk := { s.base.desk with book := (effect C s.base.desk.book u x).2, tested := t } } (stepped x V (effect C V.book u x)) := by
  have k := keeps_effect C s.base.desk.book u x
  have b : (stepped x V (effect C V.book u x)).book = graft (effect C s.base.desk.book u x).2 V.book :=
    (congrArg (fun B => (effect C B u x).2) fi.book).trans (congrArg Prod.snd (effect_graft C x _ _ u))
  exact { fi with
    book := by rw [b]; rfl
    tested := ht
    orders := by simp only [k.requests]; exact fi.orders
    named := by simp only [k.requests]; exact fi.named
    first := by simp only [k.requests, b]; exact fi.first
    passed := by simp only [k.passed]; exact fi.passed
    batch := by simp only [k.passed]; exact fi.batch
    key := by simp only [k.key]; exact fi.key }
omit E in
theorem boards_step (bd : Boards s V g.desk) (hx : Late x) (u) (t ch) :
    Boards { s with base := { s.base with desk := { s.base.desk with book := (effect C s.base.desk.book u x).2, tested := t } }
                    more := { s.more with checked := ch } } (stepped x V (effect C V.book u x))
      { (g.desk.note (fun _ => {}) 0 (effect C V.book u x).2 x (effect C V.book u x).1).1 with checked := ch } := by
  have k := keeps_effect C s.base.desk.book u x
  have t := note_tested (x := x) g.desk V bd.tested.symm (fun _ => {}) 0 (fun _ => default) (unmarked _) (effect C V.book u x).2 (effect C V.book u x).2
    (effect C V.book u x).1
  rw [note_desk _ hx]
  refine ⟨rfl, bd.lead, t.symm, rfl, bd.answered, bd.deposited, ?_, ?_, bd.named, ?_⟩
  · simp only [k.requests]; exact bd.pool
  · simp only [k.keyed]; exact bd.key
  · simp only [k.passed]; exact bd.passed
omit E in
theorem rel_step {T T' T₁ T₂} (R : Client.Rel k₀ ((m, (s.base, V, g.vault, g.noise), k), T) ((s, g), T')) (hx : Late x) (u) (t ch) (κ κ')
    (tb : Tables k₀ k s T₁ T₂) (kept : ∀ a j v q, (effect C s.base.desk.book u x).2.phase j a = some (.after p.last, v) →
      s.base.desk.book.requests[a.1]? = some q → κ' a j = κ a j + s.weighed q a j j + if j ∈ C'.1 then 0 else trueMove k s a j) :
    let c : F.Copy C C' := { s.base with desk := { s.base.desk with book := (effect C s.base.desk.book u x).2, tested := t } }
    Client.Rel k₀ (({ m with more := { m.more with checked := ch }, kept := κ }, (c, stepped x V (effect C V.book u x), g.vault, g.noise), k), T₁)
      (({ s with base := c, more := { s.more with checked := ch } },
        { g with desk := { (g.desk.note (fun _ => {}) 0 (effect C V.book u x).2 x (effect C V.book u x).1).1 with checked := ch }, kept := κ' }), T₂) := by
  intro c
  have K := keeps_effect C s.base.desk.book u x
  have mo : s.more = m.more := R.more
  refine ⟨rfl, by simp only [mo], rfl, rfl, boards_step R.boards hx u t ch, Tables.move tb (fun l => ?_) fun _ h => h, ?_, ?_, R.helps, fun j n e => ?_,
    ?_, R.owned.effect u x rfl rfl⟩
  · cases l <;> first | rfl | (funext z; simp only [padShift, c, K.requests]; rfl)
  · simp only [c, K.keyed, K.key]; exact R.unkeyed
  · simp only [c, K.keyed, K.key]; exact R.keyed
  · obtain ⟨a, o, b, d, f⟩ := R.taken j n e
    refine ⟨a, o, b, d, fun q y h h' => ?_⟩
    rw [note_desk _ hx]
    show y ∈ (effect C V.book u x).2.made
    rw [made_effect, ← R.boards.book]
    exact f q y (K.requests ▸ h) h'
  · simp only [c, K.requests]; exact kept
omit E in
theorem admits (bd : Boards s V g.desk) (fi : Fine s.base V) (ow : Owned C s.base.toFront) (hx : Late x)
    (h : (desk s.base.toFront s.more).Admits N x) : g.desk.Admits N x := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try trivial
  cases x <;> first | exact hx.elim | trivial | skip
  case «open» i j κ =>
    intro v r hp hr
    rw [requests_eq bd fi] at hr
    rw [bd.book, fi.book] at hp
    obtain ⟨o, -, a, -, ho, has, -⟩ := owned_at bd fi (ow.attempt (ow.phase j _ _ _ hp).1 hr).2
    obtain ⟨n', q, a₁, a₂, -⟩ := bd.pool _ o ho has.1
    rw [h v r hp hr]
    exact (show (s.base.orders[(r.nonce i).1]?.bind (First.poolOf s.base.toFront)).getD _ = n' by
      rw [show s.base.orders[(r.nonce i).1]? = some o from ho, Option.bind_some, a₁]; rfl).trans a₂.symm
  case release i j => exact ⟨bd.checked ▸ h.1, by rw [bd.tested, fi.tested]; exact h.2⟩

theorem agree_late (G : Given X) (tg : F.tagged) (x reply) : Client.Agree panel N X key k₀ (.late x reply) := by
  rintro m ⟨⟨c, V, U, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fi
  obtain rfl : s.base = c := R.base
  obtain rfl : g.vault = U := R.vault
  obtain rfl : g.noise = w := R.noise
  obtain ⟨mo, kept, helped, lost⟩ := m
  obtain rfl : s.more = mo := R.more
  have bd : Boards s V g.desk := R.boards
  replace fi : Fine s.base V := fi
  dsimp only
  by_cases h : Late x ∧ (desk s.base.toFront s.more).Admits N x
  swap
  · have e₁ (m : Mem F) (h : ¬ (Late x ∧ (desk s.base.toFront m.more).Admits N x)) :
        act (C := C) (C' := C') panel N key s.base.toFront (.late x reply) m = pure ((Wire.Call.refuse x, none, False), m) := if_neg h
    have e₂ : First.Copy.move panel N X (.late x reply) s = pure ((Wire.Call.refuse x, none, False), s) := if_neg h
    rw [codeE_move, e₁ _ h, e₂]
    exact Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
  have same : hashes x V.book = hashes x s.base.desk.book := (congrArg _ fi.book).trans (hashes_graft ..)
  rw [codeE_late h (admits bd fi R.owned h.1 h.2), act_late _ h, serve_seq, serve_book h.1, bd.book, same]
  simp only [bind_assoc, pure_bind]
  rw [← run, ← run, twice _ (hashes_noDraw ..), twice _ (hashes_noDraw ..), run, run, lawWith_seq, lawWith_seq]
  refine coupled_seq (Twins.hashes _ T T' R.tables) ?_
  rintro ⟨u, T₁⟩ ⟨_, T₂⟩ ⟨rfl, tb⟩
  dsimp only at tb ⊢
  have eV : effect C V.book u x = ((effect C s.base.desk.book u x).1, graft (effect C s.base.desk.book u x).2 V.book) :=
    (congrArg (fun B => effect C B u x) fi.book).trans (effect_graft C x _ _ u)
  have K := keeps_effect C s.base.desk.book u x
  have rel := fun ch κ κ' T₁ T₂ => rel_step (T₁ := T₁) (T₂ := T₂) R h.1 u ((desk s.base.toFront s.more).note (fun _ => {}) 0
    (effect C s.base.desk.book u x).2 x (effect C s.base.desk.book u x).1).1.tested ch κ κ'
  have bd₁ := boards_step bd h.1 u ((desk s.base.toFront s.more).note (fun _ => {}) 0
    (effect C s.base.desk.book u x).2 x (effect C s.base.desk.book u x).1).1.tested s.more.checked
  have fi₁ := fine_step fi u _ ((congrArg (fun e => (stepped x V e).tested) eV).trans
    (note_tested (desk s.base.toFront s.more) V fi.tested (fun _ => {}) 0 _ _ (effect C s.base.desk.book u x).2 _ _))
  have ow₁ := (rel s.more.checked kept (fun a j => kept a j + weighedAt s s.base.desk.book a j j + if j ∈ C'.1 then 0 else trueMove k s a j) _ _ tb
    fun a j v q _ hq => by simp only [weighedAt, hq, Option.elim_some]).owned
  have ch : (g.desk.note (fun _ => {}) 0 (effect C V.book u x).2 x (effect C V.book u x).1).1.checked = s.more.checked := by
    rw [note_desk _ h.1]; exact bd.checked
  have back := fun j n t v => after_from (x := x) C (desk s.base.toFront s.more) (fun _ => {}) 0 s.base.desk.book u (j := j) (n := n) (t := t) (v := v)
  have from' := fun j l => sends_from (x := x) C (desk s.base.toFront s.more) (fun _ => {}) 0 s.base.desk.book u (j := j) (l := l)
  have tst := fun j n v => testing_from (x := x) C s.base.desk.book u (fun a j z => (R.owned.last a j z).2) (j := j) (n := n) (v := v)
  obtain ⟨n₁, n₂⟩ := note_graft (x := x) (desk s.base.toFront s.more) g.desk (fun _ => {}) 0 (effect C s.base.desk.book u x).2 V.book
    (effect C s.base.desk.book u x).1
  have st : stepped x s.base.desk (effect C s.base.desk.book u x) = { s.base.desk with
      book := (effect C s.base.desk.book u x).2, tested := ((desk s.base.toFront s.more).note (fun _ => {}) 0
        (effect C s.base.desk.book u x).2 x (effect C s.base.desk.book u x).1).1.tested } :=
    congrArg (fun t => ({ s.base.desk with book := (effect C s.base.desk.book u x).2, tested := t } : Wire.Desk F.rings))
      (note_tested (x := x) (desk s.base.toFront s.more) s.base.desk rfl (fun _ => {}) 0 _ _ (effect C s.base.desk.book u x).2 _ _)
  rw [st]
  clear st
  simp only [restC, restG, restT]
  rw [eV] at rel bd₁ fi₁ ch ⊢
  dsimp only at rel bd₁ fi₁ ch ⊢
  rw [n₁, n₂, show ∀ z, aim (R := F.rings) (graft (effect C s.base.desk.book u x).2 V.book) z = aim (effect C s.base.desk.book u x).2 z from fun _ => rfl]
  generalize effect C s.base.desk.book u x = e at *
  generalize (desk s.base.toFront s.more).note (fun _ => {}) 0 e.2 x e.1 = o at *
  generalize g.desk.note (fun _ => {}) 0 (graft e.2 V.book) x e.1 = o' at *
  generalize hrp : handed s x reply e = rp
  obtain ⟨⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩, sd⟩ := o'
  obtain rfl : b₆ = s.more.checked := ch
  let s₁ : First.Copy F C C' := { s with base := { s.base with desk := { s.base.desk with book := e.2, tested := o.1.tested } } }
  let g₁ : Wire.First.State F.rings := { g with desk := ⟨b₁, b₂, b₃, b₄, b₅, s.more.checked, b₇, b₈⟩ }
  replace bd₁ : Boards s₁ (stepped x V (e.1, graft e.2 V.book)) g₁.desk := bd₁
  replace fi₁ : Fine s₁.base (stepped x V (e.1, graft e.2 V.book)) := fi₁
  replace ow₁ : Owned C s₁.base.toFront := ow₁
  have pad (l) : padShift k s₁ l = padShift k s l := by cases l <;> first | rfl | (funext z; simp only [padShift, s₁, K.requests]; rfl)
  have hk {n : ℕ} {r} (hr : e.2.requests[n]? = some r) : k = tagKey (R := F.rings) C'.1 s.more.key.tagKey k₀ := (R.keyed (has_key fi (K.requests ▸ hr))).2
  rcases ha : aim e.2 o.2 with _ | ⟨⟨j, l⟩, r⟩
  · have old (a j v q) (hp : e.2.phase j a = some (.after p.last, v)) (hq : s.base.desk.book.requests[a.1]? = some q) :
        g.kept a j = kept a j + s.weighed q a j j + if j ∈ C'.1 then 0 else trueMove k s a j := by
      rcases back j a _ v hp with z | z
      · exact R.kept a j v q z hq
      · simp [aim, z, Label.attempt, K.requests, hq] at ha
    have un : mended s e.2 o.2 none = none := by rcases o.2 with _ | _ <;> rfl
    rcases ht : testing e.2 x e.1 with _ | ⟨a, j, v⟩
    · exact Coupled.pure ⟨rfl, fun _ => ⟨by dsimp only; rw [un], rel _ _ _ _ _ tb old⟩⟩
    obtain ⟨v₀, hp₀⟩ := tst j a v ht
    obtain rfl : reply + replies (s.shown j a.1) a.2 j - weighedAt s e.2 a j j + s.moveTag a j = rp := by rw [← hrp, handed, ht]; rfl
    have hA : Owns s₁.base.toFront j a .attempts := owns_mono (R.owned.phase j a _ _ hp₀).1 (fun _ _ z => K.requests ▸ z) fun n => (K.passed j n).2
    obtain ⟨r, hr, -⟩ := hA.2
    obtain ⟨o₁, ea, ia, e₁, ho, has, na⟩ := owned_at bd₁ fi₁ hA
    obtain ⟨s₂, s₃⟩ := shown_eq bd₁ fi₁ hA.1
    have kp := R.kept a j v₀ r hp₀ (K.requests ▸ hr)
    have held : (extra (.signer j a 0 0)).serve (serviceT N X key) ((s₁.base, stepped x V (e.1, graft e.2 V.book), g.vault, g.noise), k) =
        pure (heldOf k s₁ (stepped x V (e.1, graft e.2 V.book)) key g.vault g.noise j a 0 0,
          ((s₁.base, stepped x V (e.1, graft e.2 V.book), g.vault, g.noise), k)) := serve_call ..
    dsimp only
    rw [serve_seq, serve_after, bind_map_left, onFirst_map, onFirst_look]
    simp only [serve_map]
    erw [held]
    simp only [map_pure, bind_pure_comp, Functor.map_map, lawWith_map]
    refine Coupled.map ((Twins.keys T₁ T₂ tb).mono ?_ le_rfl le_rfl)
    rintro ⟨κ₁, T₃⟩ ⟨κ₂, T₄⟩ ⟨⟨e₃, e₄⟩, t⟩
    obtain rfl : k₀ = κ₁ := e₃.symm
    obtain rfl : k₀ = κ₂ := e₄.symm
    have sh : (heldOf k s₁ (stepped x V (e.1, graft e.2 V.book)) key g.vault g.noise j a 0 0).shown = s.shown j a.1 := (if_pos hA).trans s₂
    have ld : (heldOf k s₁ (stepped x V (e.1, graft e.2 V.book)) key g.vault g.noise j a 0 0).lead = b₄ a :=
      (if_pos hA).trans (congrFun bd₁.lead a).symm
    have mv : moved (s.shown j a.1) a.2 = moved ((s.record a.1).elim 0 (·.2.named)) a.2 := e₁ ▸ s₃ o₁ ia ho has
    have ok (t) : (reply + replies (s.shown j a.1) a.2 j - weighedAt s e.2 a j j + s.moveTag a j + g.kept a j =
        tagOf (tagKey (R := F.rings) C'.1 (g₁.desk.at' none 0).tagKey k₀ j) t fun i => F.embQ (v.low i)) =
        (reply + kept a j + replies (s.shown j a.1) a.2 j = tagOf (tagKey (R := F.rings) C'.1 s.more.key.tagKey k₀ j) t
          fun i => F.embQ (v.low i - moved (s.shown j a.1) a.2 i)) := by
      rw [(at_key bd₁ (na ▸ Option.some_ne_none _ : s₁.more.named a.1 ≠ none)).1, show s₁.more = s.more from rfl, ← hk hr,
        tag_move _ _ _ (moved (s.shown j a.1) a.2), show g.kept a j = _ from kp, moveTag_eq (hk hr), weighedAt, show e.2.requests[a.1]? = some r from hr,
        Option.elim_some, show tagOf (R := F.rings) (k j) 0 (fun i => F.embQ (moved (s.shown j a.1) a.2 i)) = trueMove k s a j by rw [mv]; rfl]
      simp only [map_sub]
      generalize tagOf (R := F.rings) (k j) t (fun i => F.embQ (v.low i) - F.embQ (moved (s.shown j a.1) a.2 i)) = Z
      exact propext ⟨fun h => add_right_cancel (b := trueMove k s a j) (by rw [← h]; split_ifs <;> abel), fun h => by rw [← h]; split_ifs <;> abel⟩
    simp only [g₁] at ok
    simp only [sh, ld, Option.elim_some, un, ok]
    exact ⟨trivial, fun _ => ⟨trivial, rel _ _ _ _ _ t old⟩⟩
  · obtain ⟨⟨j', l'⟩, z₁, z₂⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨r', hr, z₃⟩ := Option.map_eq_some_iff.1 z₂
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (j' = j ∧ l' = l) ∧ r' = r := by simpa using z₃
    have fr := from' j' l' z₁
    have own : Owns s₁.base.toFront j' l'.attempt .attempts ∧ (Reads l' → Owns s₁.base.toFront j' l'.kit .kits) := by
      cases l' with
      | top a msg => obtain ⟨v, fr⟩ := fr; exact ⟨(ow₁.phase _ _ _ _ fr).1, nofun⟩
      | stage a t v => exact ⟨(ow₁.phase _ _ _ _ fr).1, fun z => (ow₁.phase _ _ _ _ fr).2 (.inl (congrArg _ z))⟩
      | «open» a v => exact ⟨(ow₁.releases _ _ _ fr).1, fun _ => (ow₁.releases _ _ _ fr).2⟩
      | answer => exact fr.elim
    have chk (t : Option (Name × p.Party × View)) : (t.elim s.more.checked fun _ => s.more.checked) = s.more.checked := by cases t <;> rfl
    dsimp only
    rw [serve_map]
    erw [serve_send (s := s₁) (g := g₁)]
    rw [onFirst_map]
    simp only [Functor.map_map, lawWith_map]
    refine Coupled.map ((send_twins G tg bd₁ fi₁ ow₁ (hk hr) l' hr own.1 own.2 T₁ T₂ (Tables.move tb pad fun _ h => h)).mono ?_ le_rfl le_rfl)
    rintro ⟨y, T₃⟩ ⟨_, T₄⟩ ⟨rfl, tb'⟩
    replace tb' : Tables k₀ k s T₃ T₄ := Tables.move (s' := s) tb' (fun l => (pad l).symm) fun _ h => h
    have sj := (mem_sdiff.1 (ow₁.attempt own.1 hr).1).1
    simp only [if_false, chk]
    refine ⟨trivial, fun _ => ⟨?_, rel _ _ _ _ _ tb' fun a j v q hp hq => ?_⟩⟩
    · rw [z₁]
      cases l' with
      | stage a t v =>
        refine congrArg (fun z : (Label.stage a t v : Label F.rings).Msg => (e.1, some (⟨_, z⟩ : (l : Label F.rings) × l.Msg), False))
          (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (funext fun i => ?_)))
        have hr' : e.2.requests[a.1]? = some r' := hr
        by_cases ij : i = j'
        · subst ij; simp [Label.shown]
        · simp only [Label.shown, update_of_ne ij, ne_eq, ij, not_false_eq_true, hr', Option.some.injEq, exists_eq_left', true_and, onTags, Prod.snd_add,
            Pi.add_apply, moves, Reads, Wire.First.Desk.crew, weighedAt, Option.elim_some, Label.attempt, false_and, if_false, add_zero]
          split_ifs
          · exact (add_sub_cancel_right _ _).symm
          · exact (add_zero _).symm
      | _ => simp only [onTags, add_zero]; rfl
    · by_cases z : ∃ t v', l' = .stage a t v' ∧ j' = j
      · obtain ⟨t, v', rfl, rfl⟩ := z
        obtain ⟨e₁, -⟩ := Prod.mk.inj (Option.some.inj ((show e.2.phase j' a = _ from fr).symm.trans hp))
        obtain rfl : t = p.last := by simpa using e₁
        cases (show e.2.requests[a.1]? = some r' from hr).symm.trans (K.requests ▸ hq)
        simp only [keep, update_self, onTags, Prod.snd_add, Pi.add_apply, moves, Reads, Wire.First.Desk.crew, sj, and_self, if_true, true_and,
          Label.attempt, ite_not, add_assoc]
        rfl
      · have same (κ : Name → p.Party → Tag F.rings) (y) : keep κ j' l' y a j = κ a j := by
          cases l' with
          | stage a' t v' =>
            by_cases w : a = a'
            · subst w; simp only [keep, update_self]; exact update_of_ne (fun w => z ⟨t, v', rfl, w.symm⟩) ..
            · simp only [keep, update_of_ne w]
          | _ => rfl
        rw [same, same]
        rcases back j a _ v hp with w | w
        · exact R.kept a j v q w hq
        · cases z₁.symm.trans w; exact (z ⟨_, _, rfl, rfl⟩).elim
end Sends
open Sends

theorem firstSends [Draws] [FirstDraws] : FirstSends := fun _ _ _ _ _ _ _ _ _ _ x G tg _ _ hx => by
  cases x <;> first | exact hx.elim | exact agree_late G tg _ _ | exact agree_deposit G _ _ _ | exact agree_answer G tg _ _ _

end MoulinCores.Run

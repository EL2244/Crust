import Graupel.Moves.Proof.JoinBase
import Graupel.Moves.Proof.Sealed
/-! # Across resharing, the join: the invariant -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Sums (Tries)
variable {E : Evaluator} {L : Line}

/-- A corrupted party binds to no new batch. -/
theorem Step.bound_old {P : Setting E} {m m' : Memory E L} (st : Step P m m') {k B} (h : (m'.bound k B).isSome)
    (l : k ∈ (m.book B.t.c).marked) : (m.bound k B).isSome := by
  cases st with
  | @bind j s B' _ f =>
    by_cases c : k = j
    · subst c
      by_cases c : B = B'
      · exact absurd l (c ▸ f.2)
      · simpa [update_of_ne c] using h
    · simpa [update_of_ne c] using h
  | _ => exact h
namespace Scene
variable (G : Scene E L)
abbrev Left (E : Evaluator) (L : Line) := Waiting L (Ideal E L) (Toss.Record Wide.coins)
abbrev Tossed (L : Line) := Job L × ByParty Digest → Option (List Digest × Digest × ℕ)
def seals (z : Commit.Own (Wide.seals caps engine)) : z.Ans := G.g (.own z)
abbrev gs := streamsOf G.seals
def worth (m : Memory E L) (x : Input E L) (i : Party) : Pads := m.worthV G.top G.coins G.P (G.κ.2 (x.batch.t.c, i)) x i
/-- The first part of the share of the nonce, modulo q. -/
def first (m : Memory E L) (B : Fixed E L) (a : Attempt) (k : Party) : Vec 5 Fq :=
  (m.at' k B a).elim 0 fun u => modq (u.1.nonceV G.coins G.P (G.κ.2 (B.t.c, k))).1
abbrev name (B : Fixed E L) (a : Attempt) : Name := (B.rid G.P, a)

/-- The blocks below are those of the coins that were kept. -/
structure Blocks (m : Memory E L) (c : Tossed L) (made : ℕ) (l : List Streams) : Prop where
  length : l.length = made
  rows : ∀ {y r}, c y = some r → r.2.2 + y.1.extra < made ∧ ∀ b : Fin 8, b ≤ y.1.extra → l[r.2.2 + b]? = some (streamsV G.top r.2.1 b)
  apart : ∀ {y r y' r'}, c y = some r → c y' = some r' → y = y' ∨ r.2.2 + y.1.extra < r'.2.2 ∨ r'.2.2 + y'.1.extra < r.2.2
  room : ∃ D : List (Job L × ByParty Digest), D.Nodup ∧ D ⊆ m.listed ∧ (∀ y, y ∈ D ↔ (c y).isSome) ∧ made = (D.map (·.1.extra.val + 1)).sum
  valid : ∀ {j s y B}, m.slot j s = some y → y.B = some B → ∃ r, c (B.t, B.l) = some r ∧ r.2.1 = B.coin ∧
    B.blocks = List.ofFn fun b : Fin (B.t.extra + 1) => E.eval G.P.T (streamsV G.top B.coin (b.castLE B.t.extra.2))
/-- What was fixed with w for the signers H: the view, the streams e behind the commitments, and the pick. -/
structure Fix (m : Memory E L) (s : Seals') (f : Handle → Option Stream) (kept : Option (Sums.Kept L (Vec 5 Fq))) (B : Fixed E L)
    (a : Attempt) (H : Finset Party) (W : Content E L) (x : Sums.Moment L) (α : Streams) (e : Party → Rounded) : Prop where
  (view : ∀ k ∈ H, (m.tries k B a).asked.map (·.1) = some W) (own : ∀ k ∈ H, ∀ u, m.at' k B a = some u → ∃ v, f u.2.1 = some v ∧ v.2 = e k)
  other : ∀ k ∈ B.t.signers \ H, k ∈ (m.book B.t.c).marked ∧ ∃ v, Stays G.gs s (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) v ∧ v.2 = e k
  kept : kept = (steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)).map fun p => ⟨x, W.μ, α, p.1, p.2, ∑ k ∈ H, G.first m B a k⟩
  (τ : x.τ = G.name B a) (set : x.S = B.t.signers) (who : ∀ k ∈ H, m.bound k B = some (x.who k))
  (block : B.blocks[a.val / 7]? = some (E.eval G.P.T α))
  pick : ∀ k o p, (m.tries k B a).steered = some (o, p) → p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)
  home : x.c = B.t.c
structure Picks (m : Memory E L) (s : Seals') (f : Handle → Option Stream) (kept : Name → Option (Sums.Kept L (Vec 5 Fq))) : Prop where
  fix : ∀ {B a H}, m.settled B a = some H → ∃ W x α e, G.Fix m s f (kept (G.name B a)) B a H W x α e
  steered : ∀ {k B a}, (m.tries k B a).steered.isSome → k ∈ (m.settled B a).getD ∅
  mu : ∀ {k B a w}, (m.tries k B a).asked = some w → w.1.μ = digestV G.top G.P.T.pk w.2
/-- All signers that count as honest on the input have sent, in the record of committee c. -/
def Closed (m : Memory E L) (c : L.Place) (x : Input E L) : Prop := x ∈ (m.book c).seen ∧ (m.book c).honest Input.set x ⊆ (m.book c).sent x
/-- The sum into which coins of this use go was given. -/
def Given (t : Tries L (Vec 5 Fq)) (τ : Name) : Use → Prop
  | .wideNoise | .narrowNoise => t.opened τ | .valueNoise => t.told τ | .unlock | .responseNoise => (t.sealed τ).isSome
  | .lockNoise => t.locked τ | _ => False
structure Flags (m : Memory E L) (c : Tossed L) (t : Low L) : Prop where
  count : t.1.used.length = m.count
  used : ∀ p ∈ t.1.used, ∃ B a r, (m.settled B a).isSome ∧ c (B.t, B.l) = some r ∧ p = (r.2.2 + a / 7, a.position)
  opened : ∀ τ, t.1.opened τ → ∃ B, B.rid G.P = τ.1 ∧ (m.settled B τ.2).isSome
  told : ∀ τ, t.1.told τ → ∃ x, x.masked = .value ∧ τ = G.name x.batch x.attempt ∧ Closed m x.batch.t.c x
  locked : ∀ τ, t.1.locked τ → ∃ x, x.masked = .lock ∧ τ = G.name x.batch x.attempt ∧ Closed m x.batch.t.c x
  sealed : ∀ τ keys, t.1.sealed τ = some keys → ∃ x, x.masked = .response ∧ τ = G.name x.batch x.attempt ∧ Closed m x.batch.t.c x ∧
    ∀ k ∈ (m.book x.batch.t.c).honest Input.set x, ∃ z, m.input G.P k x.batch x.attempt .lock = some z ∧ keys k = z.context G.P
  closed : ∀ r x, x.masked = .response → Closed m r x → (t.1.sealed (G.name x.batch x.attempt)).isSome
  taken : ∀ z ∈ t.1.taken, ∃ B, m.bound z.j B = some z.string ∧ Given t.1 (G.name B z.x.attempt) z.u
  (mus : t.1.mus ⊆ m.mus) (freed : t.2.2 ⊆ m.freed) (fallen : ∀ r, t.1.deal.fallen r = (m.book r).marked)
  (deal : t.1.deal = G.ρ.1) (stock : t.2.1 = G.ρ.2) (held : ∀ i, (m.held i).isSome → t.1.deal.held i)
/-- The layer holds the share of each corrupted party that bound to a batch. -/
def Shown (m : Memory E L) (f : Seat L → RQ) : Prop :=
  ∀ k B, (m.bound k B).isSome → k ∈ (m.book B.t.c).marked → f (B.t.c, k) = G.κ.2 (B.t.c, k)
/-- The states of the two codes. -/
structure Tied (m : Memory E L) (w : Left E L) (s : Store E L) : Prop where
  (seals : s.seals = w.seals) (body : s.body = w.body) (stream : s.stream = w.stream) (gate : s.gate = w.gate)
  (kept : w.kept = fun y => (s.tossed y).map fun r => (r.1, r.2.1)) (edge : s.edge = w.pads.2.1) (book : w.pads.1 = m.book)
  (share : G.Shown m s.share)
  inner : ∀ r x, ∀ k ∈ (m.book r).sent x, k ∈ (m.book r).honest Input.set x → s.inner x k = G.worth m x k + w.pads.2.2 r x k
structure Inv (m : Memory E L) (w : Left E L) (s : Store E L) (t : Low L) : Prop where
  (good : Good G.P m) (sealed : Sealing G.P G.gs m w.seals w.stream w.kept) (tied : G.Tied m w s)
  (blocks : G.Blocks m s.tossed s.made t.1.blocks) (picks : G.Picks m w.seals w.stream t.1.kept) (flags : G.Flags m s.tossed t)
/-- The left game has lost. -/
def Dead (m : Memory E L) (w : Left E L) : Prop := m.bad ∨ (∃ c, (m.book c).bad) ∨ w.seals.clash ∨ w.coins.bad
/-- The results of one request. -/
def Post {ρ : Type} (a : ρ × Memory E L × Left E L) (b : ρ × Memory E L × Store E L) (t : Low L) : Prop :=
  Dead a.2.1 a.2.2 ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ G.Inv a.2.1 a.2.2 b.2.2 t
/-- The ideal routines on pads, and the two codes. -/
def padding (P : Setting E) (x : Pads.Call (pads L P) L.Place) (s : Ideal E L) : Above L (x.Reply × Ideal E L) :=
  Pads.idealHost (pads L P) (fun c z => table (.pad c z)) x s
def codeL : Code (Two Nothing (Table'.Ans (L := L))) E L (Left E L) :=
  waiting G.P G.κ (padding G.P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
def codeR := imitating (L := L) G.P
/-- The scene with other values of resharing. -/
def after (ρ : Deal.Record L × Deal.Stock L) : Scene E L := { G with ρ := ρ }
/-- The request x keeps the invariant. -/
def Goal (x : Call E L) : Prop := ∀ m w s t l, G.Inv m w s t → ¬ Dead m w →
  G.J t (G.codeL.serve G.P x (m, w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) G.Post
/-- A corruption keeps it, with the new record of resharing. -/
def Marks (i : Seat L) : Prop := ∀ m w s t l, G.Inv m w s t →
  G.J t (G.codeL.serve G.P (.mark i) (m, w)) (G.codeR.serve G.P (.mark i) ({ m with freed := l }, s)) fun a b t' =>
    (G.after (marking G.ρ.1 (.mark i : Call E L) a.1, G.ρ.2)).Post a b t'
/-- A request on a run of resharing keeps it, with the new values. -/
def Deals (y : Deal.Call L) : Prop := ∀ m w s t, G.Inv m w s t →
  G.J t (Deal.serve G.P.T (fun z => table (.deal z)) none y G.ρ) (below (.deal y)) fun a b t' =>
    a.1 = b ∧ (G.after a.2).Inv (m.stored y a.1) w s t'
variable {G} {m m' : Memory E L} {s s' : Seals'} {f f' : Handle → Option Stream} {c c' : Tossed L} {t : Low L}

/-! ## What stays as the memory grows -/
theorem first_grows (w : Grows m m') {B a k} (h : (m.at' k B a).isSome) : G.first m' B a k = G.first m B a k := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h; rw [first, first, e, w.at' e]
theorem asked_at (g : Good G.P m) {k B a W} (h : (m.tries k B a).asked.map (·.1) = some W) :
    ∃ u, m.at' k B a = some u ∧ (W.x a).2 k = some u.2.2 := by
  obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact (g.chain.asked e).2.2.2.1
theorem sent_live (g : Good G.P m) {r x k} (h : k ∈ (m.book r).sent x) (n : x.masked ≠ .w) :
    m.input G.P k x.batch x.attempt x.masked = some x ∧ ∃ y, m.live k x.batch x.attempt = some y := by
  have := g.pads.sent r x k h
  rw [Memory.Sent, if_neg n] at this
  refine ⟨this.1, ?_⟩
  have i := this.1
  cases e : m.live k x.batch x.attempt with
  | some y => exact ⟨y, rfl⟩
  | none => generalize x.masked = d at i n; cases d <;> simp [Memory.input, e] at i n
/-- A party that sent on an input has committed on its attempt. -/
theorem sent_at (g : Good G.P m) {r x k} (h : k ∈ (m.book r).sent x) : ∃ u, m.at' k x.batch x.attempt = some u := by
  by_cases n : x.masked = .w
  · have := g.pads.sent r x k h
    rw [Memory.Sent, if_pos n] at this
    cases e : m.settled x.batch x.attempt with
    | none => simp [e] at this
    | some H =>
      obtain ⟨-, -, -, -, W, -, -, all⟩ := g.pads.settled e
      exact (asked_at g (all k (by simpa [e] using this))).imp fun _ => And.left
  · obtain ⟨-, y, e⟩ := sent_live g h n
    obtain ⟨u, _, _, _, d, -⟩ := Memory.live_eq.1 e; exact ⟨u, d⟩
theorem worth_grows (g : Good G.P m) (w : Grows m m') {r x k} (h : k ∈ (m.book r).sent x) : G.worth m' x k = G.worth m x k := by
  by_cases n : x.masked = .w
  · obtain ⟨u, d⟩ := sent_at g h
    cases x <;> cases n
    rename_i B a
    have d : m.at' k B a = some u := d
    simp only [worth, Memory.worthV, d, w.at' d]
  · obtain ⟨-, y, e⟩ := sent_live g h n
    have e' := w.live e
    cases x <;> first | exact absurd rfl n | simp only [worth, Memory.worthV, e, e']
theorem Blocks.grows {made l} (b : G.Blocks m c made l) (w : Grows m m')
    (new : ∀ {j s y B}, m'.slot j s = some y → y.B = some B → (∃ z, m.slot j s = some z ∧ z.B = some B) ∨
      ∃ r, c (B.t, B.l) = some r ∧ r.2.1 = B.coin ∧
        B.blocks = List.ofFn fun b : Fin (B.t.extra + 1) => E.eval G.P.T (streamsV G.top B.coin (b.castLE B.t.extra.2))) :
    G.Blocks m' c made l :=
  ⟨b.length, b.rows, b.apart, b.room.imp fun _ h => ⟨h.1, List.Subset.trans h.2.1 w.listed, h.2.2⟩,
    fun e q => (new e q).elim (fun ⟨_, u, v⟩ => b.valid u v) id⟩
theorem Fix.grows {k B a H W x α e} (h : G.Fix m s f k B a H W x α e) (g : Good G.P m) (w : Grows m m')
    (hs : ∀ j ∈ (m.book B.t.c).marked, ∀ c v, Stays G.gs s (.w (B.rid G.P) a j) c v → Stays G.gs s' (.w (B.rid G.P) a j) c v)
    (hf : ∀ h v, f h = some v → f' h = some v)
    (new : ∀ j o p, (m'.tries j B a).steered = some (o, p) → (m.tries j B a).steered = some (o, p) ∨
      p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)) : G.Fix m' s' f' k B a H W x α e := by
  refine ⟨fun j l => ?_, fun j l u d => ?_, fun j l => ?_, ?_, h.τ, h.set, fun j l => w.bound _ _ _ (h.who j l), h.block,
    fun j o p d => (new j o p d).elim (h.pick j o p) id, h.home⟩
  · obtain ⟨v, d, rfl⟩ := Option.map_eq_some_iff.1 (h.view j l); rw [(w.tries ..).asked v d]; rfl
  · obtain ⟨u', d', -⟩ := asked_at g (h.view j l)
    cases (w.at' d').symm.trans d
    exact (h.own j l u d').imp fun v q => ⟨hf _ _ q.1, q.2⟩
  · obtain ⟨q, v, a1, a2⟩ := h.other j l; exact ⟨(w.book _).marked q, v, hs j q _ _ a1, a2⟩
  · rw [h.kept, sum_congr rfl fun j l => first_grows w (let ⟨_, d, _⟩ := asked_at g (h.view j l); Option.isSome_of_mem d)]
/-- The picks stay if no w is fixed and no new pick or message is recorded. -/
theorem Picks.grows {k} (p : G.Picks m s f k) (g : Good G.P m) (w : Grows m m') (e : m'.settled = m.settled)
    (hs : ∀ B a, (m.settled B a).isSome → ∀ j ∈ (m.book B.t.c).marked, ∀ c v,
      Stays G.gs s (.w (B.rid G.P) a j) c v → Stays G.gs s' (.w (B.rid G.P) a j) c v)
    (e1 : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered)
    (e2 : ∀ {j B a v}, (m'.tries j B a).asked = some v → (m.tries j B a).asked = some v ∨ v.1.μ = digestV G.top G.P.T.pk v.2) :
    G.Picks m' s' f k :=
  ⟨fun h => let ⟨W, x, α, d, q⟩ := p.fix (e ▸ h)
    ⟨W, x, α, d, q.grows g w (hs _ _ (Option.isSome_of_mem (e ▸ h))) (fun _ _ => id) fun _ _ _ u => .inl (e1 .. ▸ u)⟩,
    fun h => e ▸ p.steered (e1 .. ▸ h), fun h => (e2 h).elim p.mu id⟩
theorem Closed.grows {r x} (h : Closed m r x) (w : Grows m m') : Closed m' r x :=
  ⟨(w.book r).seen h.1, (sdiff_subset_sdiff Subset.rfl ((w.book r).out x h.1)).trans (h.2.trans ((w.book r).sent x h.1))⟩
/-- The flags stay if the count and the shares stay and no input on z closes. -/
theorem Flags.grows (h : G.Flags m c t) (w : Grows m m') (hc : ∀ y r, c y = some r → c' y = some r) (e : m'.count = m.count)
    (e' : ∀ r, (m'.book r).marked = (m.book r).marked) (e'' : m'.held = m.held)
    (new : ∀ r x, x.masked = .response → Closed m' r x → Closed m r x) : G.Flags m' c' t := by
  have st {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
    let ⟨H, q⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (w.settled _ _ H q)
  refine ⟨e ▸ h.count, fun p l => ?_, fun τ l => (h.opened τ l).imp fun _ q => ⟨q.1, st q.2⟩,
    fun τ l => (h.told τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows w⟩, fun τ l => (h.locked τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows w⟩,
    fun τ keys l => (h.sealed τ keys l).imp fun x q => ⟨q.1, q.2.1, q.2.2.1.grows w, fun k u => ?_⟩,
    fun r x a b => h.closed r x a (new r x a b),
    fun z l => (h.taken z l).imp fun _ q => ⟨w.bound _ _ _ q.1, q.2⟩, List.Subset.trans h.mus w.mus, List.Subset.trans h.freed w.freed,
    fun r => (h.fallen r).trans (e' r).symm, h.deal, h.stock, e'' ▸ h.held⟩
  · obtain ⟨B, a, r, a1, a2, a3⟩ := h.used p l; exact ⟨B, a, r, st a1, hc _ _ a2, a3⟩
  · exact (q.2.2.2 k (sdiff_subset_sdiff Subset.rfl ((w.book _).out x q.2.2.1.1) u)).imp fun _ d => ⟨w.input d.1, d.2⟩
theorem Shown.step {v} (h : G.Shown m v) (st : Step G.P m m') (e : ∀ r, (m'.book r).marked = (m.book r).marked) : G.Shown m' v :=
  fun k B a b => h k B (st.bound_old a (e _ ▸ b)) (e _ ▸ b)
/-- The records on pads are the same, but for their flags. -/
structure Same (b b' : L.Place → Book (Input E L)) : Prop where
  (marked : ∀ r, (b' r).marked = (b r).marked) (seen : ∀ r, (b' r).seen = (b r).seen) (out : ∀ r, (b' r).out = (b r).out)
  (sent : ∀ r, (b' r).sent = (b r).sent)
theorem Same.refl (b : L.Place → Book (Input E L)) : Same b b := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem Same.flag (b : L.Place → Book (Input E L)) (r v) : Same b (update b r { b r with bad := v }) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> rw [update_apply] <;> split_ifs with e <;> first | rw [e] | rfl
theorem Same.closed (h : Same m.book m'.book) {r x} (c : Closed m' r x) : Closed m r x := by
  simpa only [Closed, Book.honest, h.seen, h.out, h.sent] using c
theorem Tied.worth {w : Left E L} {u : Store E L} (h : G.Tied m w u) (g : Good G.P m) (r : Grows m m') :
    ∀ c x, ∀ k ∈ (m.book c).sent x, k ∈ (m.book c).honest Input.set x → u.inner x k = G.worth m' x k + w.pads.2.2 c x k :=
  fun c x k a b => by rw [worth_grows g r a]; exact h.inner c x k a b
theorem Tied.inner_of {w : Left E L} {u : Store E L} (h : G.Tied m w u) (g : Good G.P m) (r : Grows m m') (q : Same m.book m'.book) :
    ∀ c x, ∀ k ∈ (m'.book c).sent x, k ∈ (m'.book c).honest Input.set x → u.inner x k = G.worth m' x k + w.pads.2.2 c x k :=
  fun c x k a b => by rw [q.sent] at a; rw [Book.honest, q.out] at b; exact h.worth g r c x k a b

/-! ## What a party that has picked shares with the game on sums -/
theorem Inv.live {w u} (z : G.Inv m w u t) {k B a y} (e : m.live k B a = some y) : ∃ H h, m.settled B a = some H ∧ k ∈ H ∧
    t.1.kept (G.name B a) = some h ∧ h.name = y.pick.1 ∧ h.c = y.pick.2 ∧ h.x.S = B.t.signers ∧ h.x.τ = G.name B a ∧ h.mu = y.W.μ ∧
    E.eval G.P.T h.α = y.b ∧ (∀ j ∈ H, m.bound j B = some (h.x.who j)) ∧ h.y = ∑ j ∈ H, G.first m B a j ∧ h.x.c = B.t.c := by
  obtain ⟨-, -, -, -, -, b, v, p⟩ := z.good.chain.live e
  have l := z.picks.steered (Option.isSome_of_mem p)
  cases d : m.settled B a with
  | none => simp [d] at l
  | some H =>
    rw [d] at l
    obtain ⟨W, x, α, r, q⟩ := z.picks.fix d
    have k := q.kept
    rw [← q.pick _ _ _ p] at k
    cases (q.view _ l).symm.trans v
    exact ⟨H, _, rfl, l, k, rfl, rfl, q.set, q.τ, rfl, Option.some.inj (q.block.symm.trans b), q.who, rfl, q.home⟩
theorem settled_at (g : Good G.P m) {B a} (h : (m.settled B a).isSome) : ∃ k u, m.at' k B a = some u := by
  obtain ⟨H, d⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, -, -, ⟨k, l⟩, _, -, -, all⟩ := g.pads.settled d
  exact ⟨k, (asked_at g (all k l)).imp fun _ => And.left⟩
theorem at'_bound {k B a u} (e : m.at' k B a = some u) : (m.bound k B).isSome := Option.isSome_of_mem (at'_data e).2.2.2.1
/-- Two batches with one identifier, on each of which some w is fixed, are one batch. -/
theorem batch_eq (g : Good G.P m) (n : ¬ m.bad) {B B' a a'} (h : (m.settled B a).isSome) (h' : (m.settled B' a').isSome)
    (e : B.rid G.P = B'.rid G.P) : B = B' :=
  let ⟨_, _, d⟩ := settled_at g h; let ⟨_, _, d'⟩ := settled_at g h'; g.slots.rids n (at'_bound d) (at'_bound d') e
/-- A party that bound to a batch holds a share. -/
theorem bound_held (g : Good G.P m) {k B} (h : (m.bound k B).isSome) : (m.held (B.t.c, k)).isSome := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨y, e1, e2⟩, -⟩ := g.slots.bound e
  rw [(g.slots.toss e1 e2).1, g.slots.held e1]; rfl
end Scene
end Graupel.Reshare.Moves.Wide

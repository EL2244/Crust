import Graupel.Adaptive.Whole.Proof.JoinBase
import Graupel.Adaptive.Whole.Proof.Sealed
/-! # The join: the invariant -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Sums (Tries)
variable {E : Evaluator} (G : Scene E)

abbrev Left (E : Evaluator) := Waiting (Ideal E) (Toss.Record Wide.coins)
abbrev Tossed := Task × ByParty Digest → Option (List Digest × Digest × ℕ)
def seals (z : Commit.Own (Wide.seals caps engine)) : z.Ans := G.g (.own z)
abbrev gs := streamsOf G.seals
def worth (m : Memory E) (x : Input E) (i : Party) : Pads := m.worthV G.top G.coins G.P (G.κ.2 i) x i
/-- The first part of the share of the nonce, modulo q. -/
def first (m : Memory E) (B : Fixed E) (a : Attempt) (k : Party) : Vec 5 Fq :=
  (m.at' k B a).elim 0 fun u => modq (u.1.nonceV G.coins G.P (G.κ.2 k)).1
abbrev name (B : Fixed E) (a : Attempt) : Name := (B.rid G.P, a)

/-- The blocks below are those of the coins that were kept. -/
structure Blocks (m : Memory E) (c : Tossed) (made : ℕ) (l : List Streams) : Prop where
  length : l.length = made
  rows : ∀ {y r}, c y = some r → r.2.2 + y.1.extra < made ∧ ∀ b : Fin 8, b ≤ y.1.extra → l[r.2.2 + b]? = some (streamsV G.top r.2.1 b)
  apart : ∀ {y r y' r'}, c y = some r → c y' = some r' → y = y' ∨ r.2.2 + y.1.extra < r'.2.2 ∨ r'.2.2 + y'.1.extra < r.2.2
  room : ∃ D : List (Task × ByParty Digest), D.Nodup ∧ D ⊆ m.listed ∧ (∀ y, y ∈ D ↔ (c y).isSome) ∧ made = (D.map (·.1.extra.val + 1)).sum
  valid : ∀ {j s y B}, m.slot j s = some y → y.B = some B → ∃ r, c (B.t, B.L) = some r ∧ r.2.1 = B.coin ∧
    B.blocks = List.ofFn fun b : Fin (B.t.extra + 1) => E.eval G.P.T (streamsV G.top B.coin (b.castLE B.t.extra.2))
/-- What was fixed with w for the signers H: the view, the streams e behind the commitments, and the pick. -/
structure Fix (m : Memory E) (s : Seals') (f : Handle → Option Stream) (kept : Option (Sums.Kept (Vec 5 Fq))) (B : Fixed E) (a : Attempt)
    (H : Finset Party) (W : Content E) (x : Sums.Moment) (α : Streams) (e : Party → Rounded) : Prop where
  (view : ∀ k ∈ H, (m.tries k B a).asked.map (·.1) = some W) (own : ∀ k ∈ H, ∀ u, m.at' k B a = some u → ∃ v, f u.2.1 = some v ∧ v.2 = e k)
  other : ∀ k ∈ B.t.signers \ H, k ∈ m.book.marked ∧ ∃ v, Stays G.gs s (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) v ∧ v.2 = e k
  kept : kept = (steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)).map fun p => ⟨x, W.μ, α, p.1, p.2, ∑ k ∈ H, G.first m B a k⟩
  (τ : x.τ = G.name B a) (set : x.S = B.t.signers) (who : ∀ k ∈ H, m.bound k B = some (x.who k))
  (block : B.blocks[a.val / 7]? = some (E.eval G.P.T α))
  pick : ∀ k o p, (m.tries k B a).steered = some (o, p) → p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)
structure Picks (m : Memory E) (s : Seals') (f : Handle → Option Stream) (kept : Name → Option (Sums.Kept (Vec 5 Fq))) : Prop where
  fix : ∀ {B a H}, m.settled B a = some H → ∃ W x α e, G.Fix m s f (kept (G.name B a)) B a H W x α e
  steered : ∀ {k B a}, (m.tries k B a).steered.isSome → k ∈ (m.settled B a).getD ∅
  mu : ∀ {k B a w}, (m.tries k B a).asked = some w → w.1.μ = digestV G.top G.P.T.pk w.2
/-- All signers that count as honest on the input have sent. -/
def Closed (m : Memory E) (x : Input E) : Prop := x ∈ m.book.seen ∧ m.book.honest Input.set x ⊆ m.book.sent x
/-- The sum into which coins of this use go was given. -/
def Given (t : Tries (Vec 5 Fq)) (τ : Name) : Use → Prop
  | .wideNoise | .narrowNoise => t.opened τ | .valueNoise => t.told τ | .unlock | .responseNoise => (t.sealed τ).isSome
  | .lockNoise => t.locked τ | _ => False
structure Flags (m : Memory E) (c : Tossed) (t : Low) : Prop where
  count : t.1.used.length = m.count
  used : ∀ p ∈ t.1.used, ∃ B a r, (m.settled B a).isSome ∧ c (B.t, B.L) = some r ∧ p = (r.2.2 + a / 7, a.position)
  opened : ∀ τ, t.1.opened τ → ∃ B, B.rid G.P = τ.1 ∧ (m.settled B τ.2).isSome
  told : ∀ τ, t.1.told τ → ∃ x, x.masked = .value ∧ τ = G.name x.batch x.attempt ∧ Closed m x
  locked : ∀ τ, t.1.locked τ → ∃ x, x.masked = .lock ∧ τ = G.name x.batch x.attempt ∧ Closed m x
  sealed : ∀ τ keys, t.1.sealed τ = some keys → ∃ x, x.masked = .response ∧ τ = G.name x.batch x.attempt ∧ Closed m x ∧
    ∀ k ∈ m.book.honest Input.set x, ∃ z, m.input G.P k x.batch x.attempt .lock = some z ∧ keys k = z.context G.P
  closed : ∀ x, x.masked = .response → Closed m x → (t.1.sealed (G.name x.batch x.attempt)).isSome
  taken : ∀ z ∈ t.1.taken, ∃ B, m.bound z.j B = some z.string ∧ Given t.1 (G.name B z.x.attempt) z.u
  (mus : t.1.mus ⊆ m.mus) (freed : t.2 ⊆ m.freed) (fallen : t.1.fallen = m.book.marked)
/-- The states of the two codes. -/
structure Tied (m : Memory E) (w : Left E) (s : Store E) : Prop where
  (seals : s.seals = w.seals) (body : s.body = w.body) (stream : s.stream = w.stream) (gate : s.gate = w.gate)
  (kept : w.kept = fun y => (s.tossed y).map fun r => (r.1, r.2.1)) (edge : s.edge = w.pads.2.1) (book : w.pads.1 = m.book)
  (share : ∀ i ∈ m.book.marked, s.share i = G.κ.2 i)
  inner : ∀ x, ∀ k ∈ m.book.sent x, k ∈ m.book.honest Input.set x → s.inner x k = G.worth m x k + w.pads.2.2 x k
structure Inv (m : Memory E) (w : Left E) (s : Store E) (t : Low) : Prop where
  (good : Good G.P m) (sealed : Sealing G.P G.gs m w.seals w.stream w.kept) (tied : G.Tied m w s)
  (blocks : G.Blocks m s.tossed s.made t.1.blocks) (picks : G.Picks m w.seals w.stream t.1.kept) (flags : G.Flags m s.tossed t)
/-- The left game has lost. -/
def Dead (m : Memory E) (w : Left E) : Prop := m.bad ∨ m.book.bad ∨ w.seals.clash ∨ w.coins.bad
/-- The results of one request. -/
def Post {ρ : Type} (a : ρ × Memory E × Left E) (b : ρ × Memory E × Store E) (t : Low) : Prop :=
  Dead a.2.1 a.2.2 ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ G.Inv a.2.1 a.2.2 b.2.2 t
/-- The ideal routines on pads, and the two codes. -/
def padding (P : Setting E) (x : Pad.Call (pads P)) (s : Ideal E) : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × Ideal E) :=
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩
def codeL : Code (Two Nothing Table'.Ans) E (Left E) :=
  waiting G.P G.κ (padding G.P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
def codeR := imitating G.P
/-- The request x keeps the invariant. -/
def Goal (x : Call E) : Prop := ∀ m w s t l, G.Inv m w s t → ¬ Dead m w →
  G.J t (G.codeL.serve G.P x (m, w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) G.Post
variable {G} {m m' : Memory E} {s s' : Seals'} {f f' : Handle → Option Stream} {c c' : Tossed} {t : Low}

/-! ## What stays as the memory grows -/
theorem first_grows (w : Grows m m') {B a k} (h : (m.at' k B a).isSome) : G.first m' B a k = G.first m B a k := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h; rw [first, first, e, w.at' e]
theorem asked_at (g : Good G.P m) {k B a W} (h : (m.tries k B a).asked.map (·.1) = some W) :
    ∃ u, m.at' k B a = some u ∧ (W.x a).2 k = some u.2.2 := by
  obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact (g.chain.asked e).2.2.2.1
theorem sent_live (g : Good G.P m) {x k} (h : k ∈ m.book.sent x) (n : x.masked ≠ .w) :
    m.input G.P k x.batch x.attempt x.masked = some x ∧ ∃ y, m.live k x.batch x.attempt = some y := by
  have := g.pads.sent x k h
  rw [Memory.Sent, if_neg n] at this
  refine ⟨this.1, ?_⟩
  have i := this.1
  cases e : m.live k x.batch x.attempt with
  | some y => exact ⟨y, rfl⟩
  | none => generalize x.masked = d at i n; cases d <;> simp [Memory.input, e] at i n
theorem worth_grows (g : Good G.P m) (w : Grows m m') {x k} (h : k ∈ m.book.sent x) : G.worth m' x k = G.worth m x k := by
  by_cases n : x.masked = .w
  · cases x <;> first | cases n | skip
    rename_i B a
    obtain ⟨H, e⟩ := Option.isSome_iff_exists.1 (g.pads.fresh _ _ (g.pads.seen h))
    obtain ⟨e1, -, -, -, W, -, -, all⟩ := g.pads.settled e
    obtain ⟨u, d, -⟩ := asked_at g (all k (e1 ▸ h))
    simp only [worth, Memory.worthV, d, w.at' d]
  · obtain ⟨-, y, e⟩ := sent_live g h n
    have e' := w.live e
    cases x <;> first | exact absurd rfl n | simp only [worth, Memory.worthV, e, e']
theorem Blocks.grows {made l} (b : G.Blocks m c made l) (w : Grows m m')
    (new : ∀ {j s y B}, m'.slot j s = some y → y.B = some B → (∃ z, m.slot j s = some z ∧ z.B = some B) ∨
      ∃ r, c (B.t, B.L) = some r ∧ r.2.1 = B.coin ∧
        B.blocks = List.ofFn fun b : Fin (B.t.extra + 1) => E.eval G.P.T (streamsV G.top B.coin (b.castLE B.t.extra.2))) :
    G.Blocks m' c made l :=
  ⟨b.length, b.rows, b.apart, b.room.imp fun _ h => ⟨h.1, List.Subset.trans h.2.1 w.listed, h.2.2⟩,
    fun e q => (new e q).elim (fun ⟨_, u, v⟩ => b.valid u v) id⟩
theorem Fix.grows {k B a H W x α e} (h : G.Fix m s f k B a H W x α e) (g : Good G.P m) (w : Grows m m')
    (hs : ∀ j ∈ m.book.marked, ∀ c v, Stays G.gs s (.w (B.rid G.P) a j) c v → Stays G.gs s' (.w (B.rid G.P) a j) c v)
    (hf : ∀ h v, f h = some v → f' h = some v)
    (new : ∀ j o p, (m'.tries j B a).steered = some (o, p) → (m.tries j B a).steered = some (o, p) ∨
      p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)) : G.Fix m' s' f' k B a H W x α e := by
  refine ⟨fun j l => ?_, fun j l u d => ?_, fun j l => ?_, ?_, h.τ, h.set, fun j l => w.bound _ _ _ (h.who j l), h.block,
    fun j o p d => (new j o p d).elim (h.pick j o p) id⟩
  · obtain ⟨v, d, rfl⟩ := Option.map_eq_some_iff.1 (h.view j l); rw [(w.tries ..).asked v d]; rfl
  · obtain ⟨u', d', -⟩ := asked_at g (h.view j l)
    cases (w.at' d').symm.trans d
    exact (h.own j l u d').imp fun v q => ⟨hf _ _ q.1, q.2⟩
  · obtain ⟨q, v, a1, a2⟩ := h.other j l; exact ⟨w.book.marked q, v, hs j q _ _ a1, a2⟩
  · rw [h.kept, sum_congr rfl fun j l => first_grows w (let ⟨_, d, _⟩ := asked_at g (h.view j l); Option.isSome_of_mem d)]
/-- The picks stay if no w is fixed and no new pick or message is recorded. -/
theorem Picks.grows {k} (p : G.Picks m s f k) (g : Good G.P m) (w : Grows m m') (e : m'.settled = m.settled)
    (hs : ∀ rid a, ∀ j ∈ m.book.marked, ∀ c v, Stays G.gs s (.w rid a j) c v → Stays G.gs s' (.w rid a j) c v)
    (e1 : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered)
    (e2 : ∀ {j B a v}, (m'.tries j B a).asked = some v → (m.tries j B a).asked = some v ∨ v.1.μ = digestV G.top G.P.T.pk v.2) :
    G.Picks m' s' f k :=
  ⟨fun h => let ⟨W, x, α, d, q⟩ := p.fix (e ▸ h); ⟨W, x, α, d, q.grows g w (hs _ _) (fun _ _ => id) fun _ _ _ u => .inl (e1 .. ▸ u)⟩,
    fun h => e ▸ p.steered (e1 .. ▸ h), fun h => (e2 h).elim p.mu id⟩
theorem Closed.grows {x} (h : Closed m x) (w : Grows m m') : Closed m' x :=
  ⟨w.book.seen h.1, (sdiff_subset_sdiff Subset.rfl (w.book.out x h.1)).trans (h.2.trans (w.book.sent x h.1))⟩
/-- The flags stay if the count stays and no input on z closes. -/
theorem Flags.grows (h : G.Flags m c t) (w : Grows m m') (hc : ∀ y r, c y = some r → c' y = some r) (e : m'.count = m.count)
    (e' : m'.book.marked = m.book.marked) (new : ∀ x, x.masked = .response → Closed m' x → Closed m x) : G.Flags m' c' t := by
  have st {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
    let ⟨H, q⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (w.settled _ _ H q)
  refine ⟨e ▸ h.count, fun p l => ?_, fun τ l => (h.opened τ l).imp fun _ q => ⟨q.1, st q.2⟩,
    fun τ l => (h.told τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows w⟩, fun τ l => (h.locked τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows w⟩,
    fun τ keys l => (h.sealed τ keys l).imp fun x q => ⟨q.1, q.2.1, q.2.2.1.grows w, fun k u => ?_⟩, fun x a b => h.closed x a (new x a b),
    fun z l => (h.taken z l).imp fun _ q => ⟨w.bound _ _ _ q.1, q.2⟩, List.Subset.trans h.mus w.mus, List.Subset.trans h.freed w.freed,
    e' ▸ h.fallen⟩
  · obtain ⟨B, a, r, a1, a2, a3⟩ := h.used p l; exact ⟨B, a, r, st a1, hc _ _ a2, a3⟩
  · exact (q.2.2.2 k (sdiff_subset_sdiff Subset.rfl (w.book.out x q.2.2.1.1) u)).imp fun _ d => ⟨w.input d.1, d.2⟩
/-- The record on pads is the same, but for its flag. -/
structure Same (b b' : Book (Input E)) : Prop where
  (marked : b'.marked = b.marked) (seen : b'.seen = b.seen) (out : b'.out = b.out) (sent : b'.sent = b.sent)
theorem Same.closed (h : Same m.book m'.book) {x} (c : Closed m' x) : Closed m x := by
  simpa only [Closed, Book.honest, h.seen, h.out, h.sent] using c
theorem Tied.inner_of {w : Left E} {u : Store E} (h : G.Tied m w u) (g : Good G.P m) (r : Grows m m') (q : Same m.book m'.book) :
    ∀ x, ∀ k ∈ m'.book.sent x, k ∈ m'.book.honest Input.set x → u.inner x k = G.worth m' x k + w.pads.2.2 x k := fun x k a b => by
  rw [q.sent] at a; rw [Book.honest, q.out] at b; rw [worth_grows g r a]; exact h.inner x k a b

/-! ## What a party that has picked shares with the game on sums -/
theorem Inv.live {w u} (z : G.Inv m w u t) {k B a y} (e : m.live k B a = some y) : ∃ H h, m.settled B a = some H ∧ k ∈ H ∧
    t.1.kept (G.name B a) = some h ∧ h.name = y.pick.1 ∧ h.c = y.pick.2 ∧ h.x.S = B.t.signers ∧ h.x.τ = G.name B a ∧ h.mu = y.W.μ ∧
    E.eval G.P.T h.α = y.b ∧ (∀ j ∈ H, m.bound j B = some (h.x.who j)) ∧ h.y = ∑ j ∈ H, G.first m B a j := by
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
    exact ⟨H, _, rfl, l, k, rfl, rfl, q.set, q.τ, rfl, Option.some.inj (q.block.symm.trans b), q.who, rfl⟩
/-- Two batches with one identifier, on which w is fixed for one attempt, are one batch. -/
theorem batch_eq (g : Good G.P m) (n : ¬ m.book.bad) {B B' a} (h : (m.settled B a).isSome) (h' : (m.settled B' a).isSome)
    (e : B.rid G.P = B'.rid G.P) : B = B' := by
  have seen {B} (h : (m.settled B a).isSome) : .w B a ∈ m.book.seen := by
    obtain ⟨H, d⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨d1, -, -, ⟨j, l⟩, -⟩ := g.pads.settled d
    exact g.pads.seen (d1 ▸ l)
  exact (Input.w.inj (g.pads.names n _ (seen h) _ (seen h') (by simp only [Input.name, Input.masked, Input.context, e]))).1
end Graupel.Falls.Wide.Scene

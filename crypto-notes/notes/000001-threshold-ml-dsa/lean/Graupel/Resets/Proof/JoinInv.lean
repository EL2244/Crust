import Graupel.Resets.Proof.JoinBase
/-! # The join under copies: the invariant -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law streamsV steerV digestV)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed)
variable {E : Evaluator} (G : Scene E)

abbrev Left (E : Evaluator) := Waiting (Ideal E) (Toss.Record coins)
/-- The value that party k sends on an input after step W1, before pads. -/
def worth (m : Memory E) (x : Input E) (k : Party) : Pads := match x with
  | .w .. => 0
  | .value W o a _ => (m.live ⟨k, W, o, a⟩).elim 0 fun y => (0, y.valueV G.coins G.P.toSetting (G.κ.2 k), 0)
  | .lock W o v' a .. => (m.live ⟨k, W, o, a⟩).elim 0 fun y =>
      (0, 0, y.lockV G.top G.coins G.P.toSetting (G.κ.2 k) v' ((v' a).getD 0), 0)
  | .response W o v' a _ => (m.live ⟨k, W, o, a⟩).elim 0 fun y =>
      (0, 0, 0, y.responseV G.top G.coins G.P.toSetting (G.κ.2 k) v' ((v' a).getD 0))
/-- The first part of the share of the nonce, modulo q. -/
def first (m : Memory E) (B : Fixed E) (a : Attempt) (k : Party) : Vec 5 Fq :=
  (m.at' k B a).elim 0 fun u => modq (u.1.nonceV G.coins G.P.toSetting (G.κ.2 k)).1
abbrev name (B : Fixed E) (a : Attempt) : Name := (B.rid G.P, a)
abbrev hon (B : Fixed E) : Finset Party := G.P.honest B.t.signers

/-- The coin of the batch was kept, and its blocks are those of the coin. -/
def Valid (c : Tossed) (B : Fixed E) : Prop := ∃ r, c (B.t, B.L) = some r ∧ r.2.1 = B.coin ∧
  B.blocks = List.ofFn fun b : Fin (B.t.extra + 1) => E.eval G.P.T (streamsV G.top B.coin (b.castLE B.t.extra.2))
/-- The blocks below are those of the coins that were kept. -/
structure Blocks (m : Memory E) (c : Tossed) (made : ℕ) (l : List Streams) : Prop where
  length : l.length = made
  rows : ∀ {y r}, c y = some r → r.2.2 + y.1.extra < made ∧ ∀ b : Fin 8, b ≤ y.1.extra → l[r.2.2 + b]? = some (streamsV G.top r.2.1 b)
  apart : ∀ {y r y' r'}, c y = some r → c y' = some r' → y = y' ∨ r.2.2 + y.1.extra < r'.2.2 ∨ r'.2.2 + y'.1.extra < r.2.2
  room : ∃ D : List (Task × ByParty Digest), D.Nodup ∧ D ⊆ m.listed ∧ (∀ y, y ∈ D ↔ (c y).isSome) ∧ made = (D.map (·.1.extra.val + 1)).sum
  valid : ∀ B ∈ m.born, G.Valid c B
/-- What was fixed with w on the view W: the streams e behind the commitments, and the pick. -/
structure Fix (m : Memory E) (s : Seals') (f : Handle → Option Stream) (kept : Option (Sums.Kept (Vec 5 Fq))) (B : Fixed E) (a : Attempt)
    (W : Content E) (x : Sums.Moment) (α : Streams) (e : Party → Rounded) : Prop where
  own : ∀ k ∈ G.hon B, ∀ u, m.at' k B a = some u → ∃ v, f u.2.1 = some v ∧ v.2 = e k
  other : ∀ k ∈ B.t.signers \ G.hon B, ∃ v, Stays G.gs s (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) v ∧ v.2 = e k
  kept : kept = (steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)).map fun p =>
    ⟨x, W.μ, α, p.1, p.2, ∑ k ∈ G.hon B, G.first m B a k⟩
  (τ : x.τ = G.name B a) (set : x.S = B.t.signers) (who : ∀ k ∈ G.hon B, ∃ n, m.bound (k, B) = some (x.who k, n))
  (block : B.blocks[a.val / 7]? = some (E.eval G.P.T α))
  pick : ∀ k o p, m.steered ⟨k, W, o, a⟩ = some p → p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)
structure Picks (m : Memory E) (s : Seals') (f : Handle → Option Stream) (kept : Name → Option (Sums.Kept (Vec 5 Fq))) : Prop where
  fix : ∀ {B a W}, m.settled (B, a) = some W → ∃ x α e, G.Fix m s f (kept (G.name B a)) B a W x α e
  steered : ∀ {z}, (m.steered z).isSome → (m.settled (z.W.toFixed, z.a)).isSome
  mu : ∀ {k W msg}, m.asked (k, W) = some msg → W.μ = digestV G.top G.P.T.pk msg
/-- The padded input whose context names the coins of this use. -/
def kind : Use → Masked | .valueNoise => .value | .lockNoise | .unlock => .lock | .responseNoise => .response | _ => .w
structure Flags (m : Memory E) (c : Tossed) (t : Low) : Prop where
  count : t.1.used.length = m.count
  used : ∀ p ∈ t.1.used, ∃ B a r, (m.settled (B, a)).isSome ∧ c (B.t, B.L) = some r ∧ p = (r.2.2 + a / 7, a.position)
  opened : ∀ τ, t.1.opened τ → ∃ B, B.rid G.P = τ.1 ∧ (m.settled (B, τ.2)).isSome
  told : ∀ τ, t.1.told τ → ∃ x : Input E, x.masked = .value ∧ τ = G.name x.batch x.attempt ∧ m.Closed G.P x
  locked : ∀ τ, t.1.locked τ → ∃ x : Input E, x.masked = .lock ∧ τ = G.name x.batch x.attempt ∧ m.Closed G.P x
  sealed : ∀ τ keys, t.1.sealed τ = some keys → ∃ W o v' a ct, τ = G.name W.toFixed a ∧ m.Closed G.P (.response W o v' a ct) ∧
    ∀ k ∈ G.hon W.toFixed, ∃ y, m.live ⟨k, W, o, a⟩ = some y ∧ keys k = (y.onLock G.P v' ((v' a).getD 0)).context G.P
  closed : ∀ x : Input E, x.masked = .response → m.Closed G.P x → (t.1.sealed (G.name x.batch x.attempt)).isSome
  taken : ∀ z ∈ t.1.taken, ∃ x ∈ m.book.seen, x.name G.P = (kind z.u, z.x) ∧ Falls.Wide.Scene.Given t.1 (G.name x.batch x.attempt) z.u
  (mus : t.1.mus ⊆ m.mus) (freed : t.2 ⊆ m.freed) (fallen : t.1.fallen = G.C)
/-- The states of the two codes. -/
structure Tied (m : Memory E) (w : Left E) (s : Store E) : Prop where
  (seals : s.seals = w.seals) (body : s.body = w.body) (stream : s.stream = w.stream) (gate : s.gate = w.gate)
  (kept : w.kept = fun y => (s.tossed y).map fun r => (r.1, r.2.1)) (book : w.pads.1 = m.book)
  inner : ∀ x : Input E, x.masked ≠ .w → ∀ k ∈ m.book.sent x, s.inner x k = G.worth m x k + w.pads.2.2 x k
/-- Once all honest signers have sent on a view, w is fixed on this view. -/
def Shows (P : Setting E) (m : Memory E) : Prop := ∀ (W : Content E) j, j ∈ P.honest W.t.signers →
  (∀ k ∈ P.honest W.t.signers, (m.sent (k, W)).isSome) → ∀ a ∈ W.I, m.settled (W.toFixed, a) = some W
structure Inv (m : Memory E) (w : Left E) (s : Store E) (t : Low) : Prop where
  (good : Good G.P m) (shows : Shows G.P m) (sealed : Sealing G.P G.gs m w.seals w.stream w.kept) (tied : G.Tied m w s)
  (blocks : G.Blocks m s.tossed s.made t.1.blocks) (picks : G.Picks m w.seals w.stream t.1.kept) (flags : G.Flags m s.tossed t)
/-- The results of one request. The left game is lost once a new commitment clashes. -/
def Post {ρ : Type} (a : ρ × Memory E × Left E) (b : ρ × Memory E × Store E) (t : Low) : Prop :=
  a.2.2.seals.clash ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ G.Inv a.2.1 a.2.2 b.2.2 t
/-- The ideal routines on pads, and the two codes. -/
def padding (P : Setting E) (x : Pad.Call (pads P)) (s : Ideal E) : Above (x.Reply × Ideal E) :=
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩
def codeL : Code (Two Nothing Table'.Ans) E (Left E) :=
  waiting G.P G.dealt (padding G.P) (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
def codeR := imitating G.P
/-- The request x keeps the invariant. -/
def Goal (x : Call E) : Prop := ∀ m w s t l, G.Inv m w s t →
  G.J t (G.codeL.serve G.P x (m, w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) G.Post
variable {G} {m m' : Memory E} {s s' : Seals'} {f f' : Handle → Option Stream} {c c' : Tossed} {t : Low}

/-! ## What stays as the memory grows -/
theorem Shows.step {P : Setting E} (h : Shows P m) (g : Good P m) (st : Step P m m') : Shows P m' := by
  have w := g.grows st
  have of (e : m'.sent = m.sent) : Shows P m' := fun W j l all a i => w.settled _ _ (h W j l (e ▸ all) a i)
  cases st with
  | @emit k V y _ _ _ last =>
    intro W j l all a i
    by_cases d : W = V
    · subst d
      exact (last (fun k' u => (upd_isSome.1 (all k' (mem_of_mem_erase u))).resolve_left
        fun e => ne_of_mem_erase u (Prod.mk.inj e).1) a i).1
    · exact h W j l (fun k' u => (upd_isSome.1 (all k' u)).resolve_left fun e => d (Prod.mk.inj e).2) a i
  | _ => exact of rfl
theorem first_grows (w : Grows m m') {B a k} (h : (m.at' k B a).isSome) : G.first m' B a k = G.first m B a k := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h; rw [first, first, e, w.at' e]
theorem worth_grows (g : Good G.P m) (w : Grows m m') {x k} (h : k ∈ m.book.sent x) : G.worth m' x k = G.worth m x k := by
  have := (g.pads.sent x k h).2
  cases x
  · rfl
  all_goals obtain ⟨y, e, -⟩ := this; simp only [worth, Option.mem_def.1 e, w.live e]
theorem Blocks.grows {made l} (b : G.Blocks m c made l) (w : Grows m m') (new : ∀ B ∈ m'.born, B ∈ m.born ∨ G.Valid c B) :
    G.Blocks m' c made l :=
  ⟨b.length, b.rows, b.apart, b.room.imp fun _ h => ⟨h.1, List.Subset.trans h.2.1 w.listed, h.2.2⟩,
    fun B e => (new B e).elim (b.valid B) id⟩
theorem corrupt {B : Fixed E} {k} (l : k ∈ B.t.signers \ G.hon B) : k ∈ G.C :=
  by_contra fun c => (mem_sdiff.1 l).2 (mem_sdiff.2 ⟨(mem_sdiff.1 l).1, c⟩)
theorem Fix.grows {k B a W x α e} (h : G.Fix m s f k B a W x α e) (g : Good G.P m) (w : Grows m m') (st : m.settled (B, a) = some W)
    (hs : ∀ j ∈ G.C, ∀ c v, Stays G.gs s (.w (B.rid G.P) a j) c v → Stays G.gs s' (.w (B.rid G.P) a j) c v)
    (hf : ∀ h v, f h = some v → f' h = some v)
    (new : ∀ j o p, m'.steered ⟨j, W, o, a⟩ = some p → m.steered ⟨j, W, o, a⟩ = some p ∨
      p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)) : G.Fix m' s' f' k B a W x α e := by
  refine ⟨fun j l u d => ?_, fun j l => ?_, ?_, h.τ, h.set, fun j l => (h.who j l).imp fun _ => w.bound _ _, h.block,
    fun j o p d => (new j o p d).elim (h.pick j o p) id⟩
  · obtain ⟨u', d', -⟩ := g.settled_at st l
    cases (w.at' d').symm.trans d
    exact (h.own j l u d').imp fun v q => ⟨hf _ _ q.1, q.2⟩
  · obtain ⟨v, a1, a2⟩ := h.other j l; exact ⟨v, hs j (corrupt l) _ _ a1, a2⟩
  · rw [h.kept, sum_congr rfl fun j l => first_grows w (let ⟨_, d, _⟩ := g.settled_at st l; Option.isSome_of_mem d)]
/-- The picks stay if no w is fixed and no new pick is recorded. -/
theorem Picks.grows {k} (p : G.Picks m s f k) (g : Good G.P m) (w : Grows m m') (e : m'.settled = m.settled)
    (hs : ∀ rid a, ∀ j ∈ G.C, ∀ c v, Stays G.gs s (.w rid a j) c v → Stays G.gs s' (.w rid a j) c v) (e1 : m'.steered = m.steered)
    (e2 : ∀ {j W v}, m'.asked (j, W) = some v → m.asked (j, W) = some v ∨ W.μ = digestV G.top G.P.T.pk v) : G.Picks m' s' f k :=
  ⟨fun h => let ⟨x, α, d, q⟩ := p.fix (e ▸ h); ⟨x, α, d, q.grows g w (e ▸ h) (hs _ _) (fun _ _ => id) fun _ _ _ u => .inl (e1 ▸ u)⟩,
    fun h => e ▸ p.steered (e1 ▸ h), fun h => (e2 h).elim p.mu id⟩
theorem closed_grows {x} (h : m.Closed G.P x) (w : Grows m m') : m'.Closed G.P x := ⟨w.book.seen h.1, h.2.trans (w.book.sent x h.1)⟩
/-- The flags stay if the count stays and no input on z closes. -/
theorem Flags.grows (h : G.Flags m c t) (w : Grows m m') (hc : ∀ y r, c y = some r → c' y = some r) (e : m'.count = m.count)
    (new : ∀ x : Input E, x.masked = .response → m'.Closed G.P x → m.Closed G.P x) : G.Flags m' c' t :=
  ⟨e ▸ h.count, fun p l => let ⟨B, a, r, a1, a2, a3⟩ := h.used p l; ⟨B, a, r, w.settled.isSome a1, hc _ _ a2, a3⟩,
    fun τ l => (h.opened τ l).imp fun _ q => ⟨q.1, w.settled.isSome q.2⟩,
    fun τ l => (h.told τ l).imp fun _ q => ⟨q.1, q.2.1, closed_grows q.2.2 w⟩,
    fun τ l => (h.locked τ l).imp fun _ q => ⟨q.1, q.2.1, closed_grows q.2.2 w⟩,
    fun τ keys l => let ⟨W, o, v', a, ct, a1, a2, a3⟩ := h.sealed τ keys l
      ⟨W, o, v', a, ct, a1, closed_grows a2 w, fun k u => (a3 k u).imp fun _ d => ⟨w.live d.1, d.2⟩⟩,
    fun x a b => h.closed x a (new x a b), fun z l => (h.taken z l).imp fun _ q => ⟨w.book.seen q.1, q.2⟩,
    List.Subset.trans h.mus w.mus, List.Subset.trans h.freed w.freed, h.fallen⟩
theorem Tied.worth {w : Left E} {u : Store E} (h : G.Tied m w u) (g : Good G.P m) (r : Grows m m') :
    ∀ x : Input E, x.masked ≠ .w → ∀ k ∈ m.book.sent x, u.inner x k = G.worth m' x k + w.pads.2.2 x k := fun x n k a => by
  rw [worth_grows g r a]; exact h.inner x n k a

/-! ## Names of attempts -/
theorem seen_bound (g : Good G.P m) {x : Input E} (h : x ∈ m.book.seen) : ∃ k, (m.bound (k, x.batch)).isSome := by
  obtain ⟨k, l⟩ := g.pads.used x h
  obtain ⟨a, b⟩ := g.pads.sent x k l
  refine ⟨k, ?_⟩
  cases x
  · obtain ⟨W, e⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨u, d, -⟩ := g.settled_at e a
    obtain ⟨-, -, -, ⟨_, q⟩, -⟩ := at'_data d; exact Option.isSome_of_mem q
  all_goals obtain ⟨y, e, -⟩ := b; exact (live_data e).2.2.2.2.2.1
/-- Two closed inputs of one kind under one name are one input. -/
theorem closed_eq (g : Good G.P m) {x y : Input E} (cx : m.Closed G.P x) (cy : m.Closed G.P y) (k : x.masked = y.masked)
    (e : G.name x.batch x.attempt = G.name y.batch y.attempt) : x = y :=
  let ⟨_, a⟩ := seen_bound g cx.1; let ⟨_, b⟩ := seen_bound g cy.1
  g.pads.once x y cx cy (g.slots.rid a b (Prod.mk.inj e).1) (Prod.mk.inj e).2 k
/-- Coins of a sum that was not given are not taken. -/
theorem unused (g : Good G.P m') (r : Grows m m') (f : G.Flags m c t) {x : Input E} (h : x ∈ m'.book.seen) {k str u y}
    (e : x.name G.P = (kind u, y)) (n : ¬ Falls.Wide.Scene.Given t.1 (G.name x.batch x.attempt) u) : (⟨k, str, u, y⟩ : Place) ∉ t.1.taken := fun l => by
  obtain ⟨x', d, q, v⟩ := f.taken _ l
  cases g.pads.names _ (r.book.seen d) _ h (q.trans e.symm)
  exact n v
/-- What a party that has picked on the settled view shares with the game on sums. -/
theorem Inv.live {w u} (z : G.Inv m w u t) {k W o a y} (st : m.settled (W.toFixed, a) = some W) (e : m.live ⟨k, W, o, a⟩ = some y) :
    ∃ h, t.1.kept (G.name W.toFixed a) = some h ∧ h.name = y.pick.1 ∧ h.c = y.pick.2 ∧ h.x.S = W.t.signers ∧
    h.x.τ = G.name W.toFixed a ∧ h.mu = W.μ ∧ E.eval G.P.T h.α = y.b ∧
    (∀ j ∈ G.hon W.toFixed, ∃ n, m.bound (j, W.toFixed) = some (h.x.who j, n)) ∧ h.y = ∑ j ∈ G.hon W.toFixed, G.first m W.toFixed a j := by
  obtain ⟨v, p, e1, e2, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨x, α, r, q⟩ := z.picks.fix st
  have k := q.kept
  rw [← q.pick _ _ _ e2] at k
  obtain ⟨-, -, -, -, _, d⟩ := at'_data e1
  exact ⟨_, k, rfl, rfl, q.set, q.τ, rfl, Option.some.inj (q.block.symm.trans (z.good.chain.fixed d).2), q.who, rfl⟩
end Graupel.Resets.Wide.Scene

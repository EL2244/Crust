import KeyMoves.Proof.FactsNames

/-! # Leaves, tags and the keys that stay unknown -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T} {x : Act T}

/-- Each signature in the log was made at a step of the course. -/
theorem Trace.sig_origin (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {w} (e : (q, D.H w) ∈ s.logs.sigs) :
    ∃ x s₀ s₁ pre, StepIn D C k tr s₀ x s₁ pre ∧ Before s₁ s ∧ Signs D s₀ s₁ q x w := by
  obtain ⟨x, s₀, s₁, pre, i, a, b, c⟩ := h.first (P := fun s => (q, D.H w) ∈ s.logs.sigs) (by simp) hs e
  obtain d | ⟨w', d, f⟩ := i.did.sigs b
  · exact (a d).elim
  · cases hH d; exact ⟨x, s₀, s₁, pre, i, c, f⟩
/-- A valid signature of a line outside `C` is in the log of its place. -/
theorem State.Signed.good {K : Com T} {j w} (e : s.Signed D K j w) (hj : j ∉ K.bad D) :
    ∃ q, K.line j = some (q, q) ∧ D.named q = false ∧ (q, D.H w) ∈ s.logs.sigs := by
  obtain ⟨⟨a, b⟩, hx, e⟩ := e
  obtain ⟨rfl, c⟩ : a = b ∧ D.named a = false := Com.good_line hx hj
  exact ⟨a, hx, c, e.resolve_left (by simp [c])⟩
/-- Each tag in the log was made at a step of the course. -/
theorem Trace.tag_origin (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {key w} (e : (key, D.H w) ∈ s.logs.tags) :
    ∃ x s₀ s₁ pre, StepIn D C k tr s₀ x s₁ pre ∧ Before s₁ s ∧ Tags D s₀ s₁ x key w := by
  obtain ⟨x, s₀, s₁, pre, i, a, b, c⟩ := h.first (P := fun s => (key, D.H w) ∈ s.logs.tags) (by simp) hs e
  obtain d | ⟨w', d, f⟩ := i.did.tags (fun p n r e g => (h.fine ⟨s₀, i.old, e⟩).old (.inr g)) b
  · exact (a d).elim
  · cases hH d; exact ⟨x, s₀, s₁, pre, i, c, f⟩

/-- A leaf from a line outside `C` is the leaf of the run whose nonce is listed. -/
theorem Trace.got_good (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) {l b} (e : r.got l = some b) (hl : r.Good D l) :
    ∃ q m r', Was tr q m r' ∧ r'.me = l ∧ r'.invite = r.invite ∧ (l, (q, m)) ∈ r.list ∧ r'.out r.me = some b := by
  refine h.run_ind (P := fun r => r.got l = some b → r.Good D l → ∃ q m r', Was tr q m r' ∧ r'.me = l ∧ r'.invite = r.invite ∧ (l, (q, m)) ∈ r.list ∧
    r'.out r.me = some b) (fun _ _ _ _ r _ c _ _ e => by rw [c.run] at e; cases e) (fun s₀ _ _ _ r r' i _ c _ ih e hl => ?_) a e hl
  cases c <;> first | exact ih e hl | skip
  rename_i list leaf _ _ _ _ leaves _
  dsimp only [Run.gets] at e ⊢
  split at e <;> cases e
  rename_i e₀
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e₀.1
  replace hy := List.mem_filter.1 hy
  obtain ⟨c1, c2, -, c4⟩ := leaves y hy.1 (by simpa using hy.2)
  obtain ⟨q, -, -, c4⟩ := c4.good hl
  obtain ⟨x, s₁, s₂, pre, j, -, f⟩ := h.sig_origin hH i.old c4
  generalize e1 : r.invite = v at f; generalize e2 : y.2 = nc at f; generalize e3 : leaf y.1 = a at f
  cases f with | @leaf r₀ l₀ _ starts run out =>
  have w : Was tr q _ r₀ := ⟨s₂, j.new, run⟩
  obtain ⟨d1, d2, -⟩ := (h.fine w).out _ _ out
  exact ⟨q, _, r₀, w, by rw [← d1, ← e3, c1], rfl, e2 ▸ hy.1, by rw [← c2, e3, d2, out]⟩
/-- Two honest peers under one name hold each other's leaves. -/
theorem Trace.leaves_meet (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) (hp : r'.me ∈ r.invite.peers r.me) : r.got r'.me = r'.out r.me ∧ (r.got r'.me).isSome := by
  obtain ⟨e1, e2, e3, -⟩ := h.same_rid hH a b h2 h2' e
  obtain ⟨t, -, -, -, c, -⟩ := (h.fine a).task h2
  obtain ⟨t', -, -, c', -⟩ := (h.fine b).task h2'
  have g := (c r'.me (by rwa [Run.cast, h.same_sets hH a b h2 h2' e])).2 hp
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨q', m', r'', d1, d2, d3, d4, d5⟩ := h.got_good hH a hy (by have := (h.fine b).good; rwa [Run.Good, ← e1] at this)
  cases nodup_fst ((h.fine a).list (by omega)).1 d4 (e2 ▸ ((h.fine b).list (by omega)).2.2)
  exact ⟨by rw [hy, (h.same_run d1 b).2.2.1, d5], g⟩
/-- Two honest peers under one name hold one run key. -/
theorem Trace.key_agree (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) (hp : r'.me ∈ r.invite.peers r.me) : r'.key D r.me = r.key D r'.me := by
  have i := (h.same_rid hH a b h2 h2' e).1
  obtain ⟨-, p1, p2⟩ := mem_peers.1 hp
  obtain ⟨c, d⟩ := h.leaves_meet hH a b h2 h2' e hp
  obtain ⟨c', d'⟩ := h.leaves_meet hH b a h2' h2 e.symm (mem_peers.2 ⟨i ▸ (h.fine a).me, p1.symm, fun x => p2 x.symm⟩)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 d
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 d'
  simp only [Run.key, ← c, ← c', hy, hz, ← e]
  rcases e1 : r.me with ⟨_ | _, u⟩ <;> rcases e2 : r'.me with ⟨_ | _, v⟩ <;> simp [e1, e2] at p1 p2 ⊢
  rcases lt_trichotomy u v with o | o | o
  · simp [o, o.not_gt]
  · exact (p1 o.symm).elim
  · simp [o, o.not_gt]

/-- The key is known, or it has the form of the key of a node or of a salt. -/
def Tame (D : Design T) (s : State T) (key : Key T) : Prop := s.Knows D key ∨
  ∃ a rid, (∃ W, key = .prf a (D.H (.top rid W)) ∨ key = .prf a (D.H (.down rid W))) ∨ ∃ K u, key = .prf a (D.H (.salt rid K u))
theorem Tame.mono {key} (h : Tame D s key) (b : Before s s') : Tame D s' key := h.imp_left b.knows
theorem Run.nodeKey_tame {y came} (h : ∀ W, Tame D s (came W)) (i W) : Tame D s (r.nodeKey D y came i W) := by
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    unfold Run.nodeKey; split
    · exact h W
    · split
      · exact .inr ⟨_, _, .inl ⟨_, .inr rfl⟩⟩
      · exact .inr ⟨_, _, .inl ⟨_, .inl rfl⟩⟩
theorem Trace.wrap_tame (h : Trace D C k tr) (hs : s ∈ tr) {w} (e : w ∈ s.logs.wraps) {key} (hk : key ∈ w.keys) : Tame D s key := by
  obtain ⟨x, s₀, s₁, pre, i, a, b, -⟩ := h.first (P := fun s => w ∈ s.logs.wraps) (by simp) hs e
  obtain d | d := i.did.wraps b
  · exact (a d).elim
  cases d with
  | part => obtain ⟨W, -, rfl⟩ := List.mem_map.1 hk; exact Run.nodeKey_tame (fun _ => .inl rfl) _ _
  | salt => cases List.mem_singleton.1 hk; exact .inr ⟨_, _, .inr ⟨_, _, rfl⟩⟩
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨u, v, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem Trace.node_tame (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (W) : Tame D st (r.node W) := by
  refine h.run_ind (P := fun r => ∀ W, Tame D st (r.node W)) (fun _ _ _ _ r _ c _ _ W => by rw [c.run]; exact .inl rfl)
    (fun s₀ _ _ _ r r' i _ c _ ih => ?_) a W
  cases c <;> first | exact ih | skip
  rename_i part y _ _ _ parts _
  refine Run.nodeKey_tame (fun W => ?_) _
  unfold Run.came
  rcases e : List.lookup W _ with _ | key
  · exact .inl rfl
  obtain ⟨g, hg, e⟩ := List.mem_flatMap.1 (mem_of_lookup e)
  have := (List.of_mem_zip e).2
  exact (parts g hg).2.2.1.elim (fun c => (h.wrap_tame i.old c this).mono (h.before i.old)) fun c => .inl ((h.before i.old).knows (c _ this))
theorem Trace.setup_tame (h : Trace D C k (st :: tr)) {su y} (e : (st.place p).setups su = some y) (U) : Tame D st (y.node U) := by
  refine h.all (P := fun s => ∀ y, (s.place p).setups su = some y → Tame D st (y.node U)) (by simp) (fun s₀ pre x s₁ f _ d ih y e => ?_) (.head _) y e
  rcases d.setups e with a | ⟨_, _, r, _, _, _, -, a, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, y₀, -, -, -, a, rfl, -⟩
  · exact ih y a
  · exact h.node_tame ⟨s₀, f.subset (by simp), a.run⟩ U
  · exact ih y₀ a

end KeyMoves

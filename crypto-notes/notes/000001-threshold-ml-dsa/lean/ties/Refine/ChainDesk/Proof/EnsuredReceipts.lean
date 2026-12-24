import Refine.ChainDesk.Proof.EnsuredShelf
/-! # Receipts are true in each state that a member reaches -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig partOf rank succ)
set_option linter.unusedSectionVars false

/-! ## Blocks -/

/-- Post, debts and show of each place. -/
def cores (c : Session) (i : ℕ) := (c.posts i).map fun a => (a.post, a.owed, a.shown)
def Stays (c c' : Session) : Prop := rank c.stage ≤ rank c'.stage ∧
  (c.stage = .heads → c'.stage = .heads → ∀ i, (c'.posts i).map (·.post) = (c.posts i).map (·.post)) ∧
  (c.stage = .bundles → ∀ i, cores c' i = cores c i)
def Moves (c c' : Session) : Prop := c'.round = succ c.round ∨ c'.round = c.round ∧ Stays c c'

theorem Stays.refl (c : Session) : Stays c c := ⟨le_rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem Stays.bundles {c c' : Session} (h : Stays c c') (b : c.stage = .bundles) : c'.stage = .bundles := by
  have := h.1
  rw [b] at this
  cases e : c'.stage <;> simp [e, rank] at this ⊢
theorem Stays.trans {a b c : Session} (h : Stays a b) (h' : Stays b c) : Stays a c := by
  refine ⟨h.1.trans h'.1, fun p q i => ?_, fun p i => (h'.2.2 (h.bundles p) i).trans (h.2.2 p i)⟩
  have e : b.stage = .heads := by
    have h1 := h.1
    have h2 := h'.1
    rw [p] at h1
    rw [q] at h2
    cases e : b.stage <;> simp [e, rank] at h1 h2 ⊢
  exact (h'.2.1 e q i).trans (h.2.1 p e i)
theorem Next.trans {a b c : Session} (h : Next a b) (h' : Next b c) : Next a c := by
  rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
  exacts [.inl (by omega), .inl (by omega), .inl (by omega), .inr ⟨e.trans e', Stays.trans h h'⟩]
theorem Next.chain {a b : Session} (h : Relation.ReflTransGen Next a b) : Next a b := by
  induction h with
  | refl => exact .inr ⟨rfl, Stays.refl a⟩
  | tail _ n ih => exact ih.trans n

theorem moves_apply {c c' : Session} {h : ℕ} {e : Entry} (H : c.apply h e = some c') : Moves c c' := by
  unfold Session.apply at H
  split_ifs at H with q
  have other : ∀ {r sg j}, e.place = some (r, sg, j) → sg ≠ .heads → sg ≠ .bundles → c'.round = c.round →
      c'.stage = c.stage → Moves c c' := fun p n1 n2 r g =>
    .inr ⟨r, g ▸ le_rfl, fun b => absurd ((q.1.1 _ p).2.1.trans b) n1, fun b => absurd ((q.1.1 _ p).2.1.trans b) n2⟩
  cases e with
  | post r j p s => exact other rfl (by simp) (by simp) (by cases H; rfl) (by cases H; rfl)
  | heads r j a b s =>
    have g := (q.1.1 _ rfl).2.1
    cases H
    refine .inr ⟨rfl, le_rfl, fun _ _ i => ?_, fun b => by rw [b] at g; cases g⟩
    simp only [Option.map_map]
    rfl
  | shows r j z d s => exact other rfl (by simp) (by simp) (by cases H; rfl) (by cases H; rfl)
  | bundles r j b s =>
    have g := (q.1.1 _ rfl).2.1
    cases H
    refine .inr ⟨rfl, le_rfl, fun b => (by rw [b] at g; cases g), fun b i => ?_⟩
    simp only [cores, Option.map_map]
    rfl
  | root r v p =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 H
    have : x.round = c.round := by
      unfold Session.name at hx
      split at hx
      · obtain ⟨z, -, hx⟩ := Option.bind_eq_some_iff.1 hx
        split_ifs at hx
        cases hx; rfl
      · split_ifs at hx
        cases hx; rfl
    exact .inl (this ▸ rfl)
theorem moves_advance (c : Session) (w h : ℕ) : Moves c (c.advance w h) := by
  have on : ∀ (c' : Session), c'.round = c.round → rank c.stage < rank c'.stage → c.stage ≠ .bundles → Moves c c' :=
    fun c' r lt n => .inr ⟨r, le_of_lt lt, fun p q => by rw [p, q] at lt; exact absurd lt (lt_irrefl _), fun b => absurd b n⟩
  unfold Session.advance
  by_cases q : c.Ends (c.since + w ≤ h)
  · rw [if_pos q]
    split
    · rename_i e; exact on _ rfl (by rw [e]; show 0 < 1; omega) (by simp [e])
    · rename_i e
      split_ifs
      exacts [.inl rfl, on _ rfl (by rw [e]; show 1 < 2; omega) (by simp [e])]
    · rename_i e
      split_ifs
      exacts [.inl rfl, on _ rfl (by rw [e]; show 2 < 3; omega) (by simp [e])]
    · exact .inl rfl
  · rw [if_neg q]; exact .inr ⟨rfl, Stays.refl c⟩
theorem Next.moves {a b c : Session} (ha : a.round < 65535) (h : Next a b) (m : Moves b c) : Next a c := by
  rcases h with h | ⟨e, h⟩ <;> rcases m with m | ⟨m, s⟩
  · exact .inl (by rw [m, succ]; omega)
  · exact .inl (by omega)
  · exact .inl (by rw [m, succ]; omega)
  · exact .inr ⟨e.trans m.symm, Stays.trans h s⟩

theorem blocks : Blocks := by
  intro c c' w h entries H hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 H
  refine Next.moves hc ?_ (moves_advance x w h)
  have : ∀ (l : List Entry) (t : Session), Next c t → l.foldlM (fun s e => Session.apply s h e) t = some x → Next c x := by
    intro l
    induction l with
    | nil => intro t ht e; cases e; exact ht
    | cons e l ih =>
      intro t ht q
      rw [List.foldlM_cons] at q
      obtain ⟨u, hu, q⟩ := Option.bind_eq_some_iff.1 q
      exact ih u (ht.moves hc (moves_apply hu)) q
  exact this entries { c with closed := none } (.inr ⟨rfl, Stays.refl c⟩) hx

/-! ## Receipts -/

variable {P : Type} [LinearOrder P] {st : setup.Setup} {void : Dig}

/-- The pieces of sessions that s holds stay as they are. -/
def Grows (s s' : Shelf P) : Prop := ∀ n b, n.kind < 3 → s.bytes n = some b → s'.bytes n = some b
theorem Grows.refl (s : Shelf P) : Grows s s := fun _ _ _ => id
theorem Grows.trans {a b c : Shelf P} (h : Grows a b) (h' : Grows b c) : Grows a c := fun n x k e => h' n x k (h n x k e)
theorem Grows.head {s s' : Shelf P} (g : Grows s s') {p : Post} {b : Bytes} (h : s.head st p = some b) :
    s'.head st p = some b := by
  obtain ⟨e, f⟩ := Option.filter_eq_some_iff.1 h
  exact Option.filter_eq_some_iff.2 ⟨g _ _ (by show 0 < 3; omega) e, f⟩
theorem Grows.holds {s s' : Shelf P} (g : Grows s s') {n : Name} (k : n.kind < 3) (h : s.Holds n) : s'.Holds n := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (Shelf.holds_iff.1 h)
  rw [Shelf.holds_iff, g n b k e]; rfl
theorem Grows.has {s s' : Shelf P} (g : Grows s s') {p : Post} {j : ℕ} (h : s.Has st void p j) : s'.Has st void p j := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, g.head hb, fun d hd => (h d hd).imp id (g.holds (by show 1 < 3; omega))⟩
theorem grows_put (s : Shelf P) (n b since) : Grows s (s.put n b since) := by
  intro m x _ e
  rw [Shelf.bytes_put, if_neg fun c => by rw [← c.1, e] at c; cases c.2]
  exact e
theorem put_bundles (s : Shelf P) (n b since) : (s.put n b since).bundles = s.bundles := by
  unfold Shelf.put; split_ifs <;> rfl
theorem put_turn (s : Shelf P) (n b since) : (s.put n b since).turn = s.turn := by
  unfold Shelf.put; split_ifs <;> rfl
theorem vote_turn (s : Shelf P) (v h d b) : (s.vote v h d b).turn = s.turn := by
  unfold Shelf.vote
  dsimp only
  split
  · split_ifs <;> rfl
  · rfl
theorem puts_turn (r : ℕ) (l : List (Bytes × Bytes)) (s : Shelf P) :
    (l.foldl (fun s x => s.put (toLex (1, x.1)) x.2 r) s).turn = s.turn :=
  foldl_ind (fun t : Shelf P => t.turn = s.turn) _ _ _ rfl fun _ ht _ _ => (put_turn ..).trans ht
theorem grows_vote (s : Shelf P) (v h d b) : Grows s (s.vote v h d b) := by
  intro m x k e
  have ne : ∀ z : Bytes, m ≠ toLex (5, z) := by rintro z rfl; exact absurd k (by show ¬ 5 < 3; omega)
  unfold Shelf.bytes at e ⊢
  rcases (s.vote_pieces v h d b).2 with q | ⟨old, q⟩ <;> rw [q]
  · rwa [look_put, if_neg (ne _)]
  · rwa [look_erase, if_neg (ne _), look_put, if_neg (ne _)]
theorem puts_spec (r : ℕ) (l : List (Bytes × Bytes)) (s : Shelf P) :
    Grows s (l.foldl (fun s x => s.put (toLex (1, x.1)) x.2 r) s) ∧
    (l.foldl (fun s x => s.put (toLex (1, x.1)) x.2 r) s).bundles = s.bundles ∧
    ∀ x ∈ l, (l.foldl (fun s x => s.put (toLex (1, x.1)) x.2 r) s).Holds (toLex (1, x.1)) := by
  induction l generalizing s with
  | nil => exact ⟨.refl s, rfl, by simp⟩
  | cons y l ih =>
    obtain ⟨a, b, c⟩ := ih (s.put (toLex (1, y.1)) y.2 r)
    refine ⟨Grows.trans (grows_put _ _ _ _) a, b.trans (put_bundles ..), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine a.holds (by show 1 < 3; omega) ?_
      rw [Shelf.holds_iff, Shelf.bytes_put]
      cases o : s.bytes (toLex (1, x.1)) <;> simp
    · exact c x hx

/-- The round is an earlier one, or the running one while bundles runs and Q holds. -/
def Past (c : Session) (round : ℕ) (Q : Prop) : Prop := round < c.round ∨ round = c.round ∧ c.stage = .bundles ∧ Q
/-- The test was begun for a place on the board. -/
def For (st : setup.Setup) (c : Session) (s : Shelf P) (t : Test) : Prop := ∃ i, ∃ a ∈ c.posts i, ∃ x ∈ a.shown,
  t.key = shown c.round i x.2 ∧ s.head st a.post = some t.signed ∧ t.owed = a.owed
structure Inv (st : setup.Setup) (void : Dig) (c : Session) (s : Shelf P) (ts : List Test) : Prop where
  keys : ∀ key, (look s.bundles key).isSome → Past c (ofLex key).1 True
  passed : ∀ i, ∀ a ∈ c.posts i, ∀ x ∈ a.shown, look s.bundles (shown c.round i x.2) = some (some true) →
    (s.head st a.post).isSome ∧ ∀ j ∈ a.owed, s.Has st void a.post j
  turns : ∀ t ∈ ts, t.turn ≤ s.turn
  tests : ∀ t ∈ ts, t.turn = s.turn → Past c (ofLex t.key).1 (For st c s t)

variable {c c' : Session} {s s' : Shelf P} {ts : List Test}
theorem For.grow {t : Test} (h : For st c s t) (g : Grows s s') : For st c s' t :=
  let ⟨i, a, ha, x, hx, e1, e2, e3⟩ := h; ⟨i, a, ha, x, hx, e1, g.head e2, e3⟩
theorem Past.imp {r : ℕ} {Q R : Prop} (h : Past c r Q) (f : Q → R) : Past c r R := 
  h.elim .inl fun x => .inr ⟨x.1, x.2.1, f x.2.2⟩
theorem backed_grow (g : Grows s s') {a : Place} (h : (s.head st a.post).isSome ∧ ∀ j ∈ a.owed, s.Has st void a.post j) :
    (s'.head st a.post).isSome ∧ ∀ j ∈ a.owed, s'.Has st void a.post j := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨by rw [g.head hb]; rfl, fun j hj => g.has (h.2 j hj)⟩
theorem Inv.grow (h : Inv st void c s ts) (g : Grows s s') (e : s'.bundles = s.bundles) (k : s'.turn = s.turn) :
    Inv st void c s' ts :=
  ⟨e ▸ h.keys, fun i a ha x hx q => backed_grow g (h.passed i a ha x hx (e ▸ q)), k ▸ h.turns,
    fun t ht q => (h.tests t ht (q.trans k)).imp (·.grow g)⟩

theorem cores_some {i : ℕ} {a : Place} (e : cores c i = cores c' i) (ha : a ∈ c.posts i) :
    ∃ b ∈ c'.posts i, b.post = a.post ∧ b.owed = a.owed ∧ b.shown = a.shown := by
  rw [cores, Option.mem_def.1 ha] at e
  obtain ⟨b, hb, q⟩ := Option.map_eq_some_iff.1 e.symm
  simp only [Prod.mk.injEq] at q
  exact ⟨b, hb, q⟩
theorem Past.next (n : Next c c') {r : ℕ} {Q R : Prop} (h : Past c r Q)
    (f : c.round = c'.round → (∀ i, cores c' i = cores c i) → Q → R) : Past c' r R := by
  rcases n with n | ⟨e, n⟩ <;> rcases h with h | ⟨h, b, q⟩
  exacts [.inl (by omega), .inl (by omega), .inl (by omega), .inr ⟨by omega, Stays.bundles n b, f e (n.2.2 b) q⟩]
theorem Inv.next (h : Inv st void c s ts) (n : Next c c') : Inv st void c' s ts := by
  refine ⟨fun k q => (h.keys k q).next n fun _ _ => id, fun i a ha x hx q => ?_, h.turns,
    fun t ht k => (h.tests t ht k).next n ?_⟩
  · have p : Past c c'.round True := h.keys (shown c'.round i x.2) (by rw [q]; rfl)
    rcases n with n | ⟨e, n⟩ <;> rcases p with p | ⟨p, b, -⟩
    iterate 3 omega
    obtain ⟨a', ha', e1, e2, e3⟩ := cores_some (n.2.2 b i) ha
    rw [← e1, ← e2]
    exact h.passed i a' ha' x (e3 ▸ hx) (e ▸ q)
  · rintro e same ⟨i, a, ha, x, hx, e1, e2, e3⟩
    obtain ⟨a', ha', f1, f2, f3⟩ := cores_some (same i).symm ha
    exact ⟨i, a', ha', x, f3 ▸ hx, e ▸ e1, f1 ▸ e2, f2 ▸ e3⟩
/-- After a clearing no earlier test counts. -/
theorem Inv.cleared (h : ∀ t ∈ ts, t.turn < s.turn) (e : s.bundles = []) : Inv st void c s ts :=
  ⟨by simp [e], by simp [e], fun t ht => le_of_lt (h t ht), fun t ht q => absurd q (ne_of_lt (h t ht))⟩

theorem look_marks (l : List Test) (m : List (Shown × Option Bool)) (k : Shown) :
    look (l.foldl (fun m t => put m t.key none) m) k = look m k ∨
      (look (l.foldl (fun m t => put m t.key none) m) k = some none ∧ ∃ t ∈ l, t.key = k) := by
  induction l generalizing m with
  | nil => exact .inl rfl
  | cons t l ih =>
    rw [List.foldl_cons]
    rcases ih (put m t.key none) with e | ⟨e, u, hu, q⟩
    · rw [e, look_put]
      split_ifs with q
      exacts [.inr ⟨rfl, t, by simp, q.symm⟩, .inl rfl]
    · exact .inr ⟨e, u, by simp [hu], q⟩
theorem test_for {t : Test} (h : t ∈ (placed c.posts).filterMap (s.test st c.round)) : For st c s t := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨y.1, y.2, (mem_placed hy).1, x, hx, rfl, hb, rfl⟩
theorem test_turn {t : Test} (h : t ∈ (placed c.posts).filterMap (s.test st c.round)) : t.turn = s.turn := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 e
  rfl
theorem For.round {t : Test} (h : For st c s t) : (ofLex t.key).1 = c.round := by
  obtain ⟨i, a, -, x, -, e, -⟩ := h
  rw [e]; rfl

/-- A result is marked under a key that stands. -/
theorem Inv.mark (h : Inv st void c s ts) {key : Shown} (hk : (look s.bundles key).isSome) (v : Bool) (g : Grows s s')
    (e : s'.bundles = put s.bundles key (some v)) (k : s'.turn = s.turn)
    (hv : v = true → ∀ i, ∀ a ∈ c.posts i, ∀ x ∈ a.shown, key = shown c.round i x.2 →
      (s'.head st a.post).isSome ∧ ∀ j ∈ a.owed, s'.Has st void a.post j) : Inv st void c s' ts := by
  refine ⟨fun z q => ?_, fun i a ha x hx q => ?_, k ▸ h.turns, fun t ht q => (h.tests t ht (q.trans k)).imp (·.grow g)⟩
  · rw [e, look_put] at q
    split_ifs at q with w
    exacts [w ▸ h.keys _ hk, h.keys z q]
  · rw [e, look_put] at q
    split_ifs at q with w
    exacts [hv (by simpa using q) i a ha x hx w.symm, backed_grow g (h.passed i a ha x hx q)]

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) :
    ∀ a ∈ l, ∃ b ∈ r, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [⟨_, by simp, h⟩, let ⟨b, hb, q⟩ := ih a ha; ⟨b, by simp [hb], q⟩]

theorem Reached.inv {hash : ℕ → List ℕ → Dig} {me : ℕ} (h : Reached hash st me c s ts) : Inv st (hash 1 []) c s ts := by
  induction h with
  | @opens c s ts h w _ ht e1 e2 =>
    exact s.finalized_ind st c h me w (fun u => ∀ t ∈ ts, t.turn ≤ u.turn) (Inv st _ c · ts) ht (fun _ _ _ a => a)
      (fun _ _ _ a => .cleared (fun t m => Nat.lt_succ_of_le (a t m)) rfl) (fun q => absurd ⟨e1, e2⟩ q)
      fun t _ _ _ a => a.grow (.refl t) rfl rfl
  | @final c c' s ts h w _ n ih =>
    exact s.finalized_ind st c' h me w (Inv st _ c' · ts) (Inv st _ c' · ts) (ih.next n)
      (fun t m r a => a.grow (fun k b _ e => (t.bytes_renew m r k).trans e) rfl rfl)
      (fun _ _ _ a => .cleared (fun t m => Nat.lt_succ_of_le (a.turns t m)) rfl) (fun _ _ a => a)
      fun t _ _ _ a => a.grow (.refl t) rfl rfl
  | close _ ih => exact .cleared (fun t m => Nat.lt_succ_of_le (ih.turns t m)) rfl
  | put _ _ ih => exact ih.grow (grows_put _ _ _ _) (put_bundles ..) (put_turn ..)
  | @grant _ s _ _ _ _ _ ih => exact ih.grow (.refl s) rfl rfl
  | @vote _ s _ v h d b _ ih => exact ih.grow (grows_vote _ _ _ _ _) (s.vote_pieces v h d b).1 (vote_turn ..)
  | @fragment _ s _ n b _ ih =>
    exact ih.grow (fun k x _ e => (s.bytes_change n (fun x => { x with fragment := some b }) (fun _ => rfl) k).trans e) rfl rfl
  | @streams _ s _ _ _ ih => exact ih.grow (.refl s) rfl rfl
  | @reply c s ts _ ih =>
    rcases s.reply_shelf st (hash 1 []) c me with e | ⟨b, e1, e2⟩
    · rw [e.1, e.2, List.append_nil]; exact ih
    · rw [e1, e2]
      refine ⟨fun k q => ?_, fun i a ha x hx q => ?_, fun t ht => ?_, fun t ht k => ?_⟩
      · rcases look_marks _ s.bundles k with e | ⟨-, t, ht, rfl⟩
        exacts [ih.keys k (e ▸ q), .inr ⟨(test_for ht).round, b, trivial⟩]
      · rcases look_marks _ s.bundles (shown c.round i x.2) with e | ⟨e, -⟩
        · exact ih.passed i a ha x hx (e.symm.trans q)
        · cases e.symm.trans q
      · rcases List.mem_append.1 ht with ht | ht
        exacts [ih.turns t ht, le_of_eq (test_turn (s := s) ht)]
      · rcases List.mem_append.1 ht with ht | ht
        exacts [ih.tests t ht k, .inr ⟨(test_for ht).round, b, test_for (s := s) ht⟩]
  | @failed c s ts key turn _ ih =>
    unfold Shelf.unbundled
    split_ifs with q
    exacts [ih.mark q.2 false (.refl s) rfl rfl (by simp), ih]
  | @passed c s ts t parts _ ht hp ih =>
    unfold Shelf.unbundled
    split_ifs with q
    · obtain ⟨g, e, held⟩ := puts_spec (ofLex t.key).1 (parts.map fun b => (List.ofFn (hash 1 (nums b)), b))
        { s with bundles := ChainStreams.Spec.put s.bundles t.key (some true) }
      refine ih.mark q.2 true g e (puts_turn ..) fun _ i a ha x hx k => ?_
      rcases ih.tests t ht q.1 with p | ⟨-, -, i', a', ha', x', -, e1, e2, e3⟩
      · rw [k] at p; exact absurd p (lt_irrefl _)
      · have : i' = i := congrArg (fun z : Shown => (ofLex (ofLex z).2).1) (e1.symm.trans k)
        subst this
        cases Option.some.inj ((Option.mem_def.1 ha').symm.trans ha)
        refine ⟨Option.isSome_of_mem (Grows.head (s := s) g e2), fun j hj => ⟨t.signed, Grows.head (s := s) g e2, fun d hd => .inr ?_⟩⟩
        obtain ⟨p, hp', -, r⟩ := forall₂_left hp.2.2 j ((Finset.mem_sort _).2 (e3 ▸ hj))
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp'
        rw [Option.mem_def.1 hd, Option.getD_some] at r
        exact r ▸ held _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    · exact ih

theorem Reached.sound {hash : ℕ → List ℕ → Dig} {me : ℕ} (h : Reached hash st me c s ts) : s.Sound hash := by
  induction h with
  | opens a => exact (digests P hash _ a).2.2.2.2.2.1 _ _ _ _ _
  | final _ _ a => exact (digests P hash _ a).2.2.2.2.2.1 _ _ _ _ _
  | close _ a => exact (digests P hash _ a).2.2.1 _
  | put _ n a => exact (digests P hash _ a).1 _ _ _ n
  | grant _ a => exact a
  | vote _ a => exact (digests P hash _ a).2.2.2.1 _ _ _ _
  | fragment _ a => exact (digests P hash _ a).2.2.2.2.1 _ _
  | streams _ a => exact a
  | reply _ a => exact (digests P hash _ a).2.2.2.2.2.2.1 _ _ _ _
  | failed _ a => exact (digests P hash _ a).2.2.2.2.2.2.2 _ _ none
  | passed _ _ _ a => exact (digests P hash _ a).2.2.2.2.2.2.2 _ _ (some _)

theorem receipts : Receipts := by
  intro P _ hash st me c s ts h
  refine ⟨h.sound, h.inv.turns, fun e w q c' n r g => ?_⟩
  obtain ⟨-, n⟩ := (Next.chain n).resolve_left (by omega)
  obtain ⟨-, -, ⟨sg, rfl⟩ | ⟨sg, rfl⟩⟩ := Shelf.reply_receipt st _ q
  · have same : ∀ i, ∀ a ∈ c'.posts i, ∀ b ∈ c.posts i, a.post = b.post := by
      intro i a ha b hb
      have := n.2.1 sg (g.trans sg) i
      rw [Option.mem_def.1 ha, Option.mem_def.1 hb] at this
      exact Option.some.inj this
    refine ⟨fun i hi a ha => ?_, fun i hi a ha => ?_⟩
    · obtain ⟨-, b, hb, z⟩ := mem_those.1 hi
      exact same i a ha b hb ▸ z
    · obtain ⟨-, b, hb, z⟩ := mem_those.1 (Finset.mem_inter.1 hi).1
      exact same i a ha b hb ▸ z
  · intro i hi a ha
    obtain ⟨-, b, hb, x, hx, z⟩ := Shelf.mem_passed hi
    obtain ⟨b', hb', e1, e2, -⟩ := cores_some (n.2.2 sg i) ha
    cases Option.mem_unique hb hb'
    rw [← e1, ← e2]
    exact h.inv.passed i _ hb x hx z

theorem bridge : Bridge := by
  intro P _ st void E es s honest had H k hk e he
  cases e with
  | heads r j a b z =>
    intro hj
    obtain ⟨t, ht, h1, h2⟩ := H k hk _ he _ rfl hj
    exact ⟨fun i hi x hx => ⟨t, ht, h1 i hi x hx⟩,
      fun i hi x hx => let ⟨_, q⟩ := h2 i hi x hx; ⟨t, ht, Shelf.part_ok st void q⟩⟩
  | bundles r j b z =>
    intro hj i hi x hx
    obtain ⟨t, ht, h⟩ := H k hk _ he _ rfl hj
    exact ⟨⟨t, ht, (h i hi x hx).1⟩, fun y hy => ⟨t, ht, (h i hi x hx).2 y hy⟩⟩
  | _ => trivial

end Refine.ChainDesk.Spec

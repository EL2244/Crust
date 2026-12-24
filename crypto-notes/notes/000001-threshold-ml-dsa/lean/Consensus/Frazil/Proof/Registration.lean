import Consensus.Frazil.Proof.Blocks
/-! `Registers` from the least premises on the hash, and the lists of a turn. -/
namespace Consensus.Frazil.Registration

theorem mem_takeWhile_of_before {t : State} {p q : Post × ℕ} {l r : List (Post × ℕ)} (one : t.posts.Pairwise
    fun p q => p.1.id ≠ q.1.id) (e : t.posts = l ++ r) (hp : p ∈ l) (hq : q ∈ r) :
    p ∈ t.posts.takeWhile (·.1.id ≠ q.1.id) := by
  rw [e] at one ⊢
  rw [List.takeWhile_append_of_pos fun a ha => by simpa using (List.pairwise_append.1 one).2.2 a ha q hq]
  exact List.mem_append_left _ hp

theorem pairwise_ne {α β : Type} (f : α → β) {l : List α} (h : l.Pairwise fun a b => f a ≠ f b) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (ne : a ≠ b) : f a ≠ f b :=
  haveI : Std.Symm fun a b => f a ≠ f b := ⟨fun _ _ h => h.symm⟩
  h.forall ha hb ne

section core
variable {R : Rules} {s : State} {v : Honest} {early late : List Block} (hp : Path R s v early late)
include hp

/-- The state lies on the path, after the items xs. -/
structure On (R : Rules) (s : State) (path : List Block) (xs : List Item) (t : State) : Prop where
  reach : Reach R s xs t
  rest : ∃ ys, path.flatten = xs ++ ys ∧ Grows t (flat R s path)

omit hp in
theorem On.sub {path xs t} (h : On R s path xs t) : xs ⊆ path.flatten := by
  obtain ⟨ys, e, -⟩ := h.rest
  rw [e]; exact List.subset_append_left _ _

theorem On.signed {xs t} (h : On R s (early ++ late) xs t) {q} (hq : q ∈ t.posts) (e : q.1.id = v.id) :
    Signed R s v q.1 := by
  obtain ⟨a, b, c, o, h1, h2, h3⟩ := (h.reach.kept hp.fresh).posts q hq
  obtain ⟨ys, -, g⟩ := h.rest
  have := hp.owner o (by rw [run_owners hp.fresh hp.length.2 hp.length.1]; exact g.owners.subset h1) (h2.trans e)
  exact hp.unforged _ (h.sub a) b c e (this ▸ h3)

/-- A post lies in an early block, or after the post of the identity. -/
theorem On.order {xs t} (h : On R s (early ++ late) xs t) {q} (hq : q ∈ t.posts) :
    .post q.1 ∈ early.flatten ∨ ∃ p ∈ t.posts.takeWhile (·.1.id ≠ q.1.id), p.1.id = v.id := by
  have K := h.reach.kept hp.fresh
  rcases hp.final with rfl | ⟨p, hp1, hp2⟩
  · exact .inl (by simpa using h.sub (K.posts q hq).1)
  have hlt : early.length < R.term := by
    by_contra hn
    have hl := hp.length.1
    simp only [List.length_append] at hl
    rw [run_turn hp.fresh hp.length.2 (by omega)] at hp1
    simp [turned] at hp1
  rw [run_flat hp.fresh hlt] at hp1
  have KE := (reach_flat (R := R) s early).kept hp.fresh
  have g1 : Grows (flat R s early) (flat R s (early ++ late)) := by
    have : flat R s (early ++ late) = flat R (flat R s early) late := by simp [flat]
    rw [this]; exact (reach_flat _ late).grows
  obtain ⟨ys, -, g⟩ := h.rest
  rcases List.prefix_or_prefix_of_prefix g.posts g1.posts with a | ⟨r, a⟩
  · exact .inl (KE.posts q (a.subset hq)).1
  · rcases List.mem_append.1 (a ▸ hq) with b | b
    · exact .inl (KE.posts q b).1
    · exact .inr ⟨p, mem_takeWhile_of_before K.onePost a.symm hp1 b, hp2⟩

variable (second : ∀ p w, .post p ∈ (early ++ late).flatten → .showing w ∈ (early ++ late).flatten → p.id = v.id →
      w.id = v.id → R.hash (R.setting, s.opens, v.id, w.key) = R.hash (own R s v w.kind) → w.key = v.key w.kind)
    (first : ∀ p w b b', .post p ∈ early.flatten → .showing w ∈ (early ++ late).flatten → p.id ≠ v.id →
      w.key = v.key b → p.hash b' ≠ R.hash (R.setting, s.opens, p.id, v.key b))

include second in
theorem On.mine {xs t} (h : On R s (early ++ late) xs t) {u} (hu : u ∈ t.taken) (e : u.1.id = v.id) :
    u.1.key = v.key u.1.kind := by
  have K := h.reach.kept hp.fresh
  obtain ⟨a, ⟨p, b1, b2, b3⟩, -⟩ := K.taken u hu
  refine second p.1 u.1 (h.sub (K.posts p b1).1) (h.sub a) (b2.trans e) e ?_
  rw [← (h.signed hp b1 (b2.trans e)).2.2.2, b3, mark, e]

include first in
theorem On.theirs {xs t} (h : On R s (early ++ late) xs t) {u} (hu : u ∈ t.taken) (e : u.1.id ≠ v.id) (b : Kind) :
    u.1.key ≠ v.key b := by
  intro k
  have K := h.reach.kept hp.fresh
  obtain ⟨a, ⟨p, b1, b2, b3⟩, c, -⟩ := K.taken u hu
  rcases h.order hp b1 with o | ⟨q, q1, q2⟩
  · exact first p.1 u.1 b u.1.kind o (h.sub a) (b2 ▸ e) k (by rw [b3, mark, b2, k])
  · refine c q (b2 ▸ q1) b ?_
    rw [(h.signed hp (List.takeWhile_subset _ q1) q2).2.2.2, mark, q2, k]
    rfl

theorem Meets.on {x t} (h : Meets R s (early ++ late) x t) :
    ∃ xs, On R s (early ++ late) xs t ∧ x ∈ (early ++ late).flatten ∧ Grows (take R t x) (flat R s (early ++ late)) := by
  obtain ⟨xs, ys, e, a, b⟩ := h.reach hp.fresh hp.length.1
  have g : Grows t (flat R s (early ++ late)) := (((Reach.start (R := R) (s := t)).take x).trans b).grows
  exact ⟨xs, ⟨a, _, e, g⟩, by rw [e]; simp, b.grows⟩

omit hp in
theorem on_flat (path : List Block) : On R s path path.flatten (flat R s path) :=
  ⟨reach_flat s path, [], by simp, (Reach.start (R := R)).grows⟩
end core

theorem served_of (R : Rules) (s : State) (v : Honest) (early late : List Block) (hp : Path R s v early late)
    (formed : (∀ b, R.form b (v.key b)) ∧ v.key false ≠ v.key true)
    (unlisted : ∀ l ∈ s.voters ++ s.next, ∀ b, ¬ l.Shows (v.key b))
    (second : ∀ p w, .post p ∈ (early ++ late).flatten → .showing w ∈ (early ++ late).flatten → p.id = v.id →
      w.id = v.id → R.hash (R.setting, s.opens, v.id, w.key) = R.hash (own R s v w.kind) → w.key = v.key w.kind)
    (first : ∀ p w b b', .post p ∈ early.flatten → .showing w ∈ (early ++ late).flatten → p.id ≠ v.id →
      w.key = v.key b → p.hash b' ≠ R.hash (R.setting, s.opens, p.id, v.key b)) :
    Served R s v (early ++ late) := by
  have kinds : ∀ b b', v.key b = v.key b' → b = b' := by
    intro b b' e
    cases b <;> cases b'
    · rfl
    · exact absurd e formed.2
    · exact absurd e.symm formed.2
    · rfl
  have E := on_flat (R := R) (s := s) (early ++ late)
  refine ⟨fun p t hm hs hv ⟨o, o1, o2, o3⟩ => ?_, fun b t hm ⟨q, q1, q2, q3⟩ => ?_, fun hl l hm e => ?_,
    fun hl l hm e b hk => ?_⟩
  · obtain ⟨xs, h, -, -⟩ := hm.on hp
    by_cases n : ∃ q ∈ t.posts, q.1.id = v.id
    · obtain ⟨q, q1, q2⟩ := n
      exact .inr ⟨q, q1, h.signed hp q1 q2⟩
    obtain ⟨ys, -, g⟩ := h.rest
    have := hp.owner o (by rw [run_owners hp.fresh hp.length.2 hp.length.1]; exact g.owners.subset o1) o2
    exact .inl ⟨hs.1, hs.2.1.trans h.reach.grows.opens.symm, fun q hq e => n ⟨q, hq, e.trans hs.2.2.1⟩, o, o1,
      o2.trans hs.2.2.1.symm, o3, this ▸ hv⟩
  · obtain ⟨xs, h, hx, -⟩ := hm.on hp
    have g := h.reach.grows
    have K := h.reach.kept hp.fresh
    by_cases n : ∃ u ∈ t.taken, u.1 = ⟨v.id, b, v.key b⟩
    · exact .inr n
    refine .inl ⟨⟨q, q1, q2, q3, ?_⟩, fun u hu => ⟨fun ⟨e1, e2⟩ => ?_, fun e => ?_⟩, formed.1 b, fun r hr b' => ?_, ?_⟩
    · rw [(h.signed hp q1 q2).2.2.2, g.mark]; rfl
    · have := h.mine hp second hu e1
      obtain ⟨⟨i, k, y⟩, m⟩ := u
      simp only at e1 e2 this
      subst e1 e2 this
      exact n ⟨_, hu, rfl⟩
    · by_cases e1 : u.1.id = v.id
      · have := h.mine hp second hu e1
        have e2 := kinds _ _ (this.symm.trans e)
        obtain ⟨⟨i, k, y⟩, m⟩ := u
        simp only at e1 e2 this
        subst e1 e2 this
        exact n ⟨_, hu, rfl⟩
      · exact h.theirs hp first hu e1 b e
    · have r1 := List.takeWhile_subset _ hr
      have r2 : r.1.id ≠ v.id := by simpa using List.mem_takeWhile_imp hr
      rcases h.order hp r1 with o | ⟨p, p1, p2⟩
      · rw [g.mark]; exact first r.1 _ b b' o hx r2 rfl
      · -- the post of the identity would lie before r, and r before it
        exfalso
        obtain ⟨l₁, e₁⟩ := List.takeWhile_prefix (l := t.posts) (fun x : Post × ℕ => decide (x.1.id ≠ r.1.id))
        obtain ⟨l₂, e₂⟩ := List.takeWhile_prefix (l := t.posts) (fun x : Post × ℕ => decide (x.1.id ≠ v.id))
        rcases List.prefix_or_prefix_of_prefix ⟨l₁, e₁⟩ ⟨l₂, e₂⟩ with a | a
        · have := List.mem_takeWhile_imp (a.subset p1)
          simp [p2] at this
        · have := List.mem_takeWhile_imp (a.subset hr)
          simp at this
    · rw [g.voters, g.next]; exact fun l hl => unlisted l hl b
  · rw [run_turn hp.fresh hp.length.2 hl] at hm
    have hm' : l ∈ Registration.formed R (flat R s (early ++ late)) := hm
    have true_ : ∀ {b key}, ripe R (flat R s (early ++ late)) v.id b = some key → key = v.key b := fun h => by
      obtain ⟨n, hn⟩ := ripe_mem h
      exact E.mine hp second hn rfl
    have el := mem_formed hm'
    rw [e] at el
    refine ⟨?_, fun all => ?_⟩
    · rcases hk : l.keys with _ | k
      · exact .inl rfl
      · rw [el] at hk
        obtain ⟨a, b⟩ := line_keys.1 hk
        exact .inr (by rw [← true_ a, ← true_ b])
    · have got : ∀ b, ripe R (flat R s (early ++ late)) v.id b = some (v.key b) := fun b => by
        obtain ⟨t, m, ps, hh⟩ := all b
        obtain ⟨xs, -, -, g⟩ := m.on hp
        have : (⟨v.id, b, v.key b⟩, t.height) ∈ (take R t (.showing ⟨v.id, b, v.key b⟩)).taken := by
          simp [take, ps]
        obtain ⟨key, hk⟩ := ripe_some (R := R) (g.taken.subset this) (by rw [E.reach.grows.closing]; exact hh)
        rw [← true_ hk]; exact hk
      rw [el]
      exact line_keys.2 ⟨got false, got true⟩
  · rw [run_turn hp.fresh hp.length.2 hl] at hm
    obtain ⟨k, n, hn⟩ := shows_taken (show l ∈ Registration.formed R (flat R s (early ++ late)) from hm) hk
    exact E.theirs hp first hn e b rfl

theorem registers_holds : Registers := by
  intro R s v early late before all hp hc
  refine served_of R s v early late hp hc.formed hc.unknown.2 (fun p w h1 h2 e1 e2 e => ?_) fun p w b b' h1 h2 e1 e2 => ?_
  · have := hc.noCollision _ (e1 ▸ hc.tested p w h1 h2) w.kind e
    exact congrArg (·.2.2.2) this
  · have h1' : Item.post p ∈ (early ++ late).flatten := by simp only [List.flatten_append]; exact List.mem_append_left _ h1
    have hx := hc.tested p w h1' h2
    rw [e2] at hx
    exact (hc.noMeeting p h1 b _ hx rfl (fun hb => e1 (congrArg (·.2.2.1) (hc.unknown.1 _ hb b rfl))) b').symm

theorem formed_nodup {R : Rules} {t : State} (h : (t.next.map (·.id)).Nodup)
    (c : ∀ l, R.committee l → (l.map (·.id)).Nodup) : ((formed R t).map (·.id)).Nodup := by
  have ids : ∀ l : List Str, (l.map (line R t)).map (·.id) = l := fun l => by simp [Function.comp_def, line]
  rw [formed, ids]
  generalize t.next.map (·.id) = l at h
  induction (t.changes.filter (·.2 ≤ closingHeight R t)).map (·.1) generalizing l with
  | nil => exact h
  | cons x xs ih =>
    refine ih _ ?_
    unfold change
    split
    · rename_i e; have := c _ e.2; rwa [ids] at this
    · exact h

theorem apart_holds : Apart := by
  intro R s path hs h0 hl
  simp only [run_turn hs h0 hl]
  have H := reach_flat (R := R) s path
  have g := H.grows
  have K := H.kept hs
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by simp [turned, g.number], g.next, fun d => formed_nodup (g.next ▸ d.1) d.2,
    fun l hm k hk => ?_⟩
  have hm' : l ∈ formed R (flat R s path) := hm
  have hk' : (line R (flat R s path) l.id).keys = some k := by rw [← mem_formed hm']; exact hk
  obtain ⟨⟨n₀, a⟩, ⟨n₁, b⟩⟩ := (line_keys.1 hk').imp ripe_mem ripe_mem
  have sym : ∀ {u w}, u ∈ (flat R s path).taken → w ∈ (flat R s path).taken → u ≠ w → u.1.key ≠ w.1.key :=
    fun hu hw ne => pairwise_ne (fun u : Showing × ℕ => u.1.key) (K.oneKey.imp fun h => h.2) hu hw ne
  refine ⟨sym a b (by simp), fun l' hl' ne => ⟨fun sh => ?_, fun sh => ?_⟩, fun l' hl' =>
    ⟨(K.taken _ a).2.2.2 l' hl', (K.taken _ b).2.2.2 l' hl'⟩, ?_⟩
  · obtain ⟨c, n, hn⟩ := shows_taken (show l' ∈ formed R (flat R s path) from hl') sh
    exact sym hn a (by simp [ne]) rfl
  · obtain ⟨c, n, hn⟩ := shows_taken (show l' ∈ formed R (flat R s path) from hl') sh
    exact sym hn b (by simp [ne]) rfl
  · obtain ⟨-, ⟨p, p1, p2, p3⟩, -⟩ := K.taken _ a
    obtain ⟨-, ⟨q, q1, q2, q3⟩, -⟩ := K.taken _ b
    have : p = q := by
      by_contra ne
      exact pairwise_ne (fun p : Post × ℕ => p.1.id) K.onePost p1 q1 ne (p2.trans q2.symm)
    subst this
    obtain ⟨c1, c2, c3, o, c4, c5, c6⟩ := K.posts p p1
    exact ⟨p.1, c1, c2, c3, p2, p3, q3, o, c4, c5.trans p2, c6⟩

end Consensus.Frazil.Registration

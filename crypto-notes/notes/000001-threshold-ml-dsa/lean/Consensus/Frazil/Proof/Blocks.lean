import Consensus.Frazil.Statement.Registration
/-! States that the blocks of one term reach, and what their tests keep true. -/
namespace Consensus.Frazil.Registration
variable {R : Rules}

/-- From s, new blocks begin and the items xs are tested in order, with no turn. -/
inductive Reach (R : Rules) (s : State) : List Item → State → Prop
  | start : Reach R s [] s
  | bump {xs t} : Reach R s xs t → Reach R s xs { t with height := t.height + 1 }
  | take {xs t} (x : Item) : Reach R s xs t → Reach R s (xs ++ [x]) (take R t x)

theorem Reach.trans {s t u : State} {xs ys : List Item} (h : Reach R s xs t) (h' : Reach R t ys u) :
    Reach R s (xs ++ ys) u := by
  induction h' with
  | start => simpa using h
  | bump _ ih => exact ih.bump
  | take x _ ih => rw [← List.append_assoc]; exact ih.take x

theorem reach_fold (s : State) (a : List Item) : Reach R s a (a.foldl (take R) s) := by
  induction a using List.reverseRecOn with
  | nil => exact .start
  | append_singleton a x ih => rw [List.foldl_append]; exact ih.take x

theorem reach_within (s : State) (a : Block) : Reach R s a (within R s a) := by
  simpa [within] using (Reach.start (R := R) (s := s)).bump.trans (reach_fold _ a)

/-- The blocks with no turn. -/
def flat (R : Rules) (s : State) (path : List Block) : State := path.foldl (within R) s

theorem reach_flat (s : State) (path : List Block) : Reach R s path.flatten (flat R s path) := by
  induction path using List.reverseRecOn with
  | nil => exact .start
  | append_singleton path b ih =>
    simp only [flat, List.foldl_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ih.trans (reach_within _ b)

theorem take_fixed (t : State) (x : Item) : (take R t x).height = t.height ∧ (take R t x).turn = t.turn ∧
    (take R t x).number = t.number ∧ (take R t x).voters = t.voters ∧ (take R t x).next = t.next ∧
    t.owners <+: (take R t x).owners ∧ t.posts <+: (take R t x).posts ∧ t.taken <+: (take R t x).taken := by
  unfold take
  split
  · cases x <;> simp
  · simp

structure Grows (s t : State) : Prop where
  height : s.height ≤ t.height
  turn : t.turn = s.turn
  number : t.number = s.number
  voters : t.voters = s.voters
  next : t.next = s.next
  owners : s.owners <+: t.owners
  posts : s.posts <+: t.posts
  taken : s.taken <+: t.taken

theorem Reach.grows {s t : State} {xs : List Item} (h : Reach R s xs t) : Grows s t := by
  induction h with
  | start => exact ⟨le_rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
  | bump _ ih => exact ⟨ih.height.trans (Nat.le_succ _), ih.turn, ih.number, ih.voters, ih.next, ih.owners, ih.posts, ih.taken⟩
  | @take xs t x _ ih =>
    obtain ⟨a, b, c, d, e, f, g, h⟩ := take_fixed (R := R) t x
    exact ⟨a ▸ ih.height, b.trans ih.turn, c.trans ih.number, d.trans ih.voters, e.trans ih.next, ih.owners.trans f,
      ih.posts.trans g, ih.taken.trans h⟩

theorem Grows.opens {s t : State} (h : Grows s t) : t.opens = s.opens := by simp [State.opens, h.number]
theorem Grows.mark {s t : State} (h : Grows s t) (id key : Str) : mark R t id key = mark R s id key := by
  simp [Registration.mark, h.opens]
theorem Grows.closing {s t : State} (h : Grows s t) : closingHeight R t = closingHeight R s := by
  simp [closingHeight, h.turn]

theorem within_height (s : State) (a : Block) : (within R s a).height = s.height + 1 := by
  unfold within
  generalize hs : ({ s with height := s.height + 1 } : State) = s'
  have : s'.height = s.height + 1 := by rw [← hs]
  rw [← this]
  clear hs this
  induction a generalizing s' with
  | nil => rfl
  | cons x a ih => rw [List.foldl_cons, ih, (take_fixed s' x).1]

theorem flat_height (s : State) (path : List Block) : (flat R s path).height = s.height + path.length := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton path b ih =>
    simp only [flat, List.foldl_append, List.foldl_cons, List.foldl_nil, within_height, List.length_append,
      List.length_singleton]
    rw [show List.foldl (within R) s path = flat R s path from rfl, ih, Nat.add_assoc]

theorem run_flat {s : State} (hs : s.Fresh) {path : List Block} (hl : path.length < R.term) :
    run R s path = flat R s path := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton path b ih =>
    simp only [List.length_append, List.length_singleton] at hl
    simp only [run, flat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl (block R) s path = run R s path from rfl, ih (by omega),
      show List.foldl (within R) s path = flat R s path from rfl]
    have h1 := within_height (R := R) (flat R s path) b
    have h2 := flat_height (R := R) s path
    have h3 := ((reach_flat (R := R) s path).trans (reach_within _ b)).grows.turn
    have h4 := hs.1
    simp only [block]
    rw [if_neg (by omega)]

/-- The state above a turn. -/
def turned (R : Rules) (t : State) : State :=
  { t with turn := t.height, number := t.number + 1, voters := t.next, next := formed R t, posts := [], taken := [],
           changes := [] }

theorem run_turn {s : State} (hs : s.Fresh) {path : List Block} (h0 : 0 < R.term) (hl : path.length = R.term) :
    run R s path = turned R (flat R s path) := by
  induction path using List.reverseRecOn with
  | nil => simp at hl; omega
  | append_singleton path b _ =>
    simp only [List.length_append, List.length_singleton] at hl
    simp only [run, flat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl (block R) s path = run R s path from rfl, run_flat hs (by omega),
      show List.foldl (within R) s path = flat R s path from rfl]
    have h1 := within_height (R := R) (flat R s path) b
    have h2 := flat_height (R := R) s path
    have h3 := ((reach_flat (R := R) s path).trans (reach_within _ b)).grows.turn
    have h4 := hs.1
    simp only [block]
    rw [if_pos (by omega)]
    rfl

theorem run_owners {s : State} (hs : s.Fresh) {path : List Block} (h0 : 0 < R.term) (hl : path.length ≤ R.term) :
    (run R s path).owners = (flat R s path).owners := by
  rcases hl.lt_or_eq with h | h
  · rw [run_flat hs h]
  · rw [run_turn hs h0 h]; rfl

/-- An item on the path: what lies before it, and what follows. -/
theorem Meets.reach {s t : State} (hs : s.Fresh) {path : List Block} (hl : path.length ≤ R.term) {x : Item}
    (h : Meets R s path x t) :
    ∃ xs ys, path.flatten = xs ++ x :: ys ∧ Reach R s xs t ∧ Reach R (take R t x) ys (flat R s path) := by
  obtain ⟨below, a, b, above, rfl, rfl⟩ := h
  simp only [List.length_append, List.length_cons] at hl
  rw [run_flat hs (by omega)]
  refine ⟨below.flatten ++ a, b ++ above.flatten, by simp, (reach_flat s below).trans (reach_within _ a), ?_⟩
  have e : flat R s (below ++ (a ++ x :: b) :: above) =
      flat R (b.foldl (take R) (take R (within R (flat R s below) a) x)) above := by
    simp [flat, within, List.foldl_append]
  rw [e]
  exact (reach_fold _ b).trans (reach_flat _ above)

theorem takeWhile_grow {α : Type} {p : α → Bool} {l m : List α} (h : l <+: m) (hx : ∃ x ∈ l, ¬ p x) :
    m.takeWhile p = l.takeWhile p := by
  obtain ⟨r, rfl⟩ := h
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : p a
    · simp only [List.cons_append, List.takeWhile_cons, ha, if_true]
      rw [ih]
      obtain ⟨x, hx, hn⟩ := hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd ha hn
      · exact ⟨x, hx, hn⟩
    · simp [ha]

/-- What the tests keep true in a term that started at s, after the items xs. -/
structure Kept (R : Rules) (s : State) (xs : List Item) (t : State) : Prop where
  posts : ∀ q ∈ t.posts, .post q.1 ∈ xs ∧ q.1.setting = R.setting ∧ q.1.number = s.opens ∧
    ∃ o ∈ t.owners, o.1 = q.1.id ∧ R.verify o.2.1 q.1
  onePost : t.posts.Pairwise fun p q => p.1.id ≠ q.1.id
  taken : ∀ u ∈ t.taken, .showing u.1 ∈ xs ∧ (∃ p ∈ t.posts, p.1.id = u.1.id ∧ p.1.hash u.1.kind = mark R s u.1.id u.1.key) ∧
    (∀ q ∈ t.posts.takeWhile (·.1.id ≠ u.1.id), ∀ b, q.1.hash b ≠ mark R s q.1.id u.1.key) ∧
    ∀ l ∈ s.voters ++ s.next, ¬ l.Shows u.1.key
  oneKey : t.taken.Pairwise fun u w => ¬ (u.1.id = w.1.id ∧ u.1.kind = w.1.kind) ∧ u.1.key ≠ w.1.key

theorem Reach.kept {s t : State} (hs : s.Fresh) {xs : List Item} (h : Reach R s xs t) : Kept R s xs t := by
  induction h with
  | start => exact ⟨by simp [hs.2.1], by simp [hs.2.1], by simp [hs.2.2.1], by simp [hs.2.2.1]⟩
  | bump _ ih => exact ⟨ih.posts, ih.onePost, ih.taken, ih.oneKey⟩
  | @take xs t x hr ih =>
    have g := hr.grows
    have old : ∀ {t' : State}, t.owners <+: t'.owners → t'.posts = t.posts → t'.taken = t.taken →
        Kept R s (xs ++ [x]) t' := fun ho hp ht =>
      ⟨fun q hq => by
          obtain ⟨a, b, c, o, h1, h2⟩ := ih.posts q (hp ▸ hq)
          exact ⟨List.mem_append_left _ a, b, c, o, ho.subset h1, h2⟩,
        hp ▸ ih.onePost,
        fun u hu => by
          obtain ⟨a, b⟩ := ih.taken u (ht ▸ hu)
          exact ⟨List.mem_append_left _ a, hp ▸ b⟩,
        ht ▸ ih.oneKey⟩
    unfold Registration.take
    split
    swap
    · exact old List.prefix_rfl rfl rfl
    rename_i hp
    cases x with
    | listing id owner => exact old (List.prefix_append _ _) rfl rfl
    | change c => exact old List.prefix_rfl rfl rfl
    | post p =>
      obtain ⟨h1, h2, h3, o, h4, h5, -, h6⟩ := hp
      refine ⟨fun q hq => ?_, ?_, fun u hu => ?_, ih.oneKey⟩
      · rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨a, b⟩ := ih.posts q hq
          exact ⟨List.mem_append_left _ a, b⟩
        · obtain rfl := List.mem_singleton.1 hq
          exact ⟨by simp, h1, h2.trans g.opens, o, h4, h5, h6⟩
      · exact List.pairwise_append.2 ⟨ih.onePost, by simp, fun a ha b hb => by
          obtain rfl := List.mem_singleton.1 hb; exact h3 a ha⟩
      · obtain ⟨a, ⟨p', b1, b2, b3⟩, c, d⟩ := ih.taken u hu
        refine ⟨List.mem_append_left _ a, ⟨p', List.mem_append_left _ b1, b2, b3⟩, ?_, d⟩
        rw [takeWhile_grow (List.prefix_append _ _) ⟨p', b1, by simp [b2]⟩]
        exact c
    | showing w =>
      obtain ⟨⟨p, h1, h2, -, h3⟩, h4, -, h5, h6⟩ := hp
      refine ⟨fun q hq => ?_, ih.onePost, fun u hu => ?_, ?_⟩
      · obtain ⟨a, b⟩ := ih.posts q hq
        exact ⟨List.mem_append_left _ a, b⟩
      · rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, b⟩ := ih.taken u hu
          exact ⟨List.mem_append_left _ a, b⟩
        · obtain rfl := List.mem_singleton.1 hu
          refine ⟨by simp, ⟨p, h1, h2, h3.trans (g.mark _ _)⟩, fun q hq b => ?_, ?_⟩
          · rw [← g.mark]; exact h5 q hq b
          · rw [← g.voters, ← g.next]; exact h6
      · exact List.pairwise_append.2 ⟨ih.oneKey, by simp, fun a ha b hb => by
          obtain rfl := List.mem_singleton.1 hb; exact h4 a ha⟩

/-- Each line of a formed list is the line of its identity. -/
theorem mem_formed {t : State} {l : Line} (h : l ∈ formed R t) : l = line R t l.id := by
  obtain ⟨id, -, rfl⟩ := List.mem_map.1 h
  rfl

theorem ripe_mem {t : State} {id key : Str} {b : Kind} (h : ripe R t id b = some key) :
    ∃ n, (⟨id, b, key⟩, n) ∈ t.taken := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.find?_some hu
  simp only [decide_eq_true_eq] at h1
  refine ⟨u.2, ?_⟩
  obtain ⟨⟨i, k, y⟩, n⟩ := u
  obtain ⟨rfl, rfl, -⟩ := h1
  exact List.mem_of_find?_eq_some hu

theorem ripe_some {t : State} {w : Showing} {n : ℕ} (h : (w, n) ∈ t.taken) (hn : n ≤ closingHeight R t) :
    ∃ key, ripe R t w.id w.kind = some key := by
  have : (t.taken.find? fun u => u.1.id = w.id ∧ u.1.kind = w.kind ∧ u.2 ≤ closingHeight R t).isSome :=
    List.find?_isSome.2 ⟨_, h, by simp [hn]⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this
  exact ⟨u.1.key, by simp only [ripe, hu, Option.map_some]⟩

theorem line_keys {t : State} {id : Str} {k : Str × Str} :
    (line R t id).keys = some k ↔ ripe R t id false = some k.1 ∧ ripe R t id true = some k.2 := by
  simp only [line]
  cases ripe R t id false <;> cases ripe R t id true <;> simp [Prod.ext_iff]

theorem shows_taken {t : State} {l : Line} (h : l ∈ formed R t) {key : Str} (hk : l.Shows key) :
    ∃ b n, (⟨l.id, b, key⟩, n) ∈ t.taken := by
  obtain ⟨k, h1, h2⟩ := hk
  rw [mem_formed h] at h1
  obtain ⟨a, b⟩ := line_keys.1 h1
  rcases h2 with rfl | rfl
  · exact ⟨_, ripe_mem a⟩
  · exact ⟨_, ripe_mem b⟩

end Consensus.Frazil.Registration

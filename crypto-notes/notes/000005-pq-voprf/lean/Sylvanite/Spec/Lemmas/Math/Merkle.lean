import Sylvanite.Spec.Merkle
import Sylvanite.Spec.Lemmas.Eqns.Spec.Merkle
/-!
Merkle multi-openings: accepted ones give paths to the root, honest ascending ones are accepted, and two paths from
one node give equal starts or a `Collision`; cost bounds.
-/
namespace Sylvanite.Merkle
variable {D : Type}

/-! ## Paths -/

theorem Path.up {node : ℕ → D → D → Option D} {i : ℕ} {a c d r : D} (hi : 1 ≤ i / 2)
    (h : parent node i a c = some d) (p : Path node (i / 2) d r) : Path node i a r := by
  unfold parent at h
  split at h
  · have := Path.left hi h p
    rwa [show 2 * (i / 2) = i by omega] at this
  · have := Path.right hi h p
    rwa [show 2 * (i / 2) + 1 = i by omega] at this

theorem rootLevel_step {node : ℕ → D → D → Option D} {cur next : List (ℕ × D)} {s s' : List D}
    (h : rootLevel node cur s = some (some (next, s'))) :
    ∀ p ∈ cur, ∃ d c, (p.1 / 2, d) ∈ next ∧ parent node p.1 p.2 c = some d := by
  fun_induction rootLevel node cur s generalizing next s' with
  | case1 => simp
  | case2 => simp at h
  | case3 x c s =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨d, hd, rfl, rfl⟩ := h
    simp only [List.mem_singleton, forall_eq]
    exact ⟨d, c, rfl, hd⟩
  | case4 x y r s hc ih =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨d, hd, o, ho, ⟨n1, s1⟩, rfl, rfl, rfl⟩ := h
    simp only [List.forall_mem_cons]
    refine ⟨⟨d, y.2, by simp, by simp [parent, hc.1, hd]⟩, ⟨d, x.2, ?_, ?_⟩, fun p hp => ?_⟩
    · rw [show y.1 / 2 = x.1 / 2 by omega]; simp
    · unfold parent
      rw [if_neg (by omega), show y.1 / 2 = x.1 / 2 by omega, hd]
    · obtain ⟨d', c, h1, h2⟩ := ih ho p hp
      exact ⟨d', c, List.mem_cons_of_mem _ h1, h2⟩
  | case5 => simp at h
  | case6 x y r hc c s ih =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨d, hd, o, ho, ⟨n1, s1⟩, rfl, rfl, rfl⟩ := h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨d, c, by simp, hd⟩
    · obtain ⟨d', c, h1, h2⟩ := ih ho p hp
      exact ⟨d', c, List.mem_cons_of_mem _ h1, h2⟩

theorem climb_path {node : ℕ → D → D → Option D} {k : ℕ} {cur fin : List (ℕ × D)} {s s' : List D}
    (h : climb node k cur s = some (some (fin, s'))) :
    ∀ p ∈ cur, 1 ≤ p.1 / 2 ^ k → ∃ d, (p.1 / 2 ^ k, d) ∈ fin ∧
      ∀ r, Path node (p.1 / 2 ^ k) d r → Path node p.1 p.2 r := by
  induction k generalizing cur s with
  | zero =>
    simp only [climb, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro p hp _
    exact ⟨p.2, by simpa using hp, by simp⟩
  | succ k ih =>
    simp only [climb, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | ⟨next, s1⟩
    · simp at h
    intro p hp h1
    obtain ⟨d, c, hm, hd⟩ := rootLevel_step ho p hp
    have e : p.1 / 2 ^ (k + 1) = p.1 / 2 / 2 ^ k := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e] at h1 ⊢
    obtain ⟨d', h2, h3⟩ := ih h _ hm h1
    exact ⟨d', h2, fun r hr => Path.up (h1.trans (Nat.div_le_self _ _)) hd (h3 r hr)⟩

/-- An accepted multi-opening gives every opened position a path to the root, along node calls
that have an answer. -/
theorem root_path {node : ℕ → D → D → Option D} {logN : ℕ} {opened : List (ℕ × D)} {sibs : List D}
    {r : D} (h : root (m := Option) node logN opened sibs = some (some r))
    (hb : ∀ p ∈ opened, p.1 < 2 ^ logN) : ∀ p ∈ opened, Path node (2 ^ logN + p.1) p.2 r := by
  simp only [root, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨o, ho, h⟩ := h
  split at h
  · rename_i x
    obtain rfl : x.2 = r := by simpa using h
    intro p hp
    have e : (2 ^ logN + p.1) / 2 ^ logN = 1 := by
      rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt (hb p hp)]
    obtain ⟨d, h1, h2⟩ := climb_path ho (2 ^ logN + p.1, p.2)
      (List.mem_map.2 ⟨p, hp, rfl⟩) (by simp [e])
    simp only [e] at h1 h2
    obtain rfl : (1, d) = x := by simpa using h1
    exact h2 _ (Path.top _)
  · simp at h

/-- Two different inputs, one answered by `f` and one by `g`, at one node and with one answer. -/
def Collision (f g : ℕ → D → D → Option D) : Prop :=
  ∃ i a b a' b' c, (a, b) ≠ (a', b') ∧ f i a b = some c ∧ g i a' b' = some c

theorem Path.inv {f : ℕ → D → D → Option D} {i : ℕ} {a r : D} (h : Path f i a r) :
    (i = 1 ∧ a = r) ∨ (2 ≤ i ∧ ∃ c d, parent f i a c = some d ∧ Path f (i / 2) d r) := by
  cases h with
  | top => exact .inl ⟨rfl, rfl⟩
  | @left i _ b c _ h1 h2 h3 =>
    refine .inr ⟨by omega, b, c, ?_, ?_⟩
    · simp [parent, h2]
    · simpa using h3
  | @right i a _ c _ h1 h2 h3 =>
    have e : (2 * i + 1) / 2 = i := by omega
    refine .inr ⟨by omega, a, c, ?_, ?_⟩
    · unfold parent; rw [if_neg (by omega), e, h2]
    · rwa [e]

/-- Two paths from one node to one root start with the same value, or show a collision. -/
theorem Path.eq_or_collision {f g : ℕ → D → D → Option D} {i : ℕ} {a a' r : D}
    (h : Path f i a r) (h' : Path g i a' r) : a = a' ∨ Collision f g := by
  induction i using Nat.strong_induction_on generalizing a a' with
  | _ i ih =>
    rcases h.inv with ⟨h1, rfl⟩ | ⟨h1, c, d, h2, h3⟩ <;>
      rcases h'.inv with ⟨h1', e⟩ | ⟨h1', c', d', h2', h3'⟩
    · exact .inl e.symm
    · omega
    · omega
    · rcases ih _ (by omega) h3 h3' with rfl | hc
      · by_cases e : a = a'
        · exact .inl e
        · right
          unfold parent at h2 h2'
          split at h2
          · rw [if_pos ‹_›] at h2'
            exact ⟨_, _, _, _, _, _, by simp [e], h2, h2'⟩
          · rw [if_neg ‹_›] at h2'
            exact ⟨_, _, _, _, _, _, by simp [e], h2, h2'⟩
      · exact .inr hc

/-! ## Trees -/

/-- `t` holds the leaves and every inner node is the hash of its children. -/
structure IsTree (node : ℕ → D → D → D) (logN : ℕ) (leaf : ℕ → D) (t : ℕ → D) : Prop where
  leaf : ∀ x < 2 ^ logN, t (2 ^ logN + x) = leaf x
  inner : ∀ i, 1 ≤ i → i < 2 ^ logN → t i = node i (t (2 * i)) (t (2 * i + 1))

theorem build_isTree (node : ℕ → D → D → D) (logN : ℕ) (leaf : ℕ → D) :
    IsTree node logN leaf (build (m := Id) node logN leaf) := by
  have key : ∀ n, n ≤ 2 ^ logN - 1 → ∀ t : ℕ → D, t = (List.range n).foldl
      (fun t k => Function.update t (2 ^ logN - 1 - k)
        (node (2 ^ logN - 1 - k) (t (2 * (2 ^ logN - 1 - k))) (t (2 * (2 ^ logN - 1 - k) + 1))))
      (fun i => leaf (i - 2 ^ logN)) →
      (∀ x, t (2 ^ logN + x) = leaf x) ∧
      ∀ i, 2 ^ logN - n ≤ i → i < 2 ^ logN → t i = node i (t (2 * i)) (t (2 * i + 1)) := by
    intro n
    induction n with
    | zero => rintro _ t rfl; exact ⟨fun x => by simp, fun i h1 h2 => by omega⟩
    | succ n ih =>
      rintro hn t rfl
      rw [List.range_succ, List.foldl_append]
      obtain ⟨h1, h2⟩ := ih (by omega) _ rfl
      generalize List.foldl _ _ (List.range n) = t at h1 h2 ⊢
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨fun x => by rw [Function.update_of_ne (by omega), h1], fun i h3 h4 => ?_⟩
      rw [Function.update_of_ne (a := 2 * i) (by omega),
        Function.update_of_ne (a := 2 * i + 1) (by omega)]
      by_cases e : i = 2 ^ logN - 1 - n
      · subst e; simp
      · rw [Function.update_of_ne e]; exact h2 i (by omega) h4
  have hp : 0 < 2 ^ logN := by positivity
  obtain ⟨h1, h2⟩ := key _ le_rfl (build (m := Id) node logN leaf) (by
    unfold build; exact List.foldlM_pure (m := Id) ..)
  exact ⟨fun x _ => h1 x, fun i h3 h4 => h2 i (by omega) h4⟩

/-! ## Completeness -/

theorem IsTree.parent {node : ℕ → D → D → D} {logN : ℕ} {leaf t : ℕ → D}
    (h : IsTree node logN leaf t) {i : ℕ} (h1 : 2 ≤ i) (h2 : i < 2 * 2 ^ logN) :
    parent (m := Id) node i (t i) (t (sibling i)) = t (i / 2) := by
  rw [h.inner (i / 2) (by omega) (by omega)]
  unfold Merkle.parent sibling
  split <;> congr 2 <;> omega

theorem rootLevel_complete {node : ℕ → D → D → D} {logN : ℕ} {leaf t : ℕ → D}
    (h : IsTree node logN leaf t) (cur : List ℕ) (hb : ∀ i ∈ cur, 2 ≤ i ∧ i < 2 * 2 ^ logN)
    (s : List D) :
    rootLevel (m := Id) node (cur.map fun i => (i, t i)) ((openLevel cur).1.map t ++ s) =
      some ((openLevel cur).2.map fun i => (i, t i), s) := by
  fun_induction openLevel cur with
  | case1 => rfl
  | case2 i =>
    obtain ⟨h1, h2⟩ := hb i (by simp)
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, rootLevel,
      h.parent h1 h2]
    rfl
  | case3 i j r hc ih =>
    obtain ⟨h1, h2⟩ := hb i (by simp)
    obtain ⟨h3, rfl⟩ := hc
    simp only [List.map_cons, rootLevel]
    rw [if_pos ⟨h3, trivial⟩, ih fun k hk => hb k (by simp [hk])]
    have := h.parent h1 h2
    simp only [Merkle.parent, sibling, if_pos h3] at this
    rw [this]; rfl
  | case4 i j r hc ih =>
    obtain ⟨h1, h2⟩ := hb i (by simp)
    have := ih fun k hk => hb k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, List.cons_append] at this ⊢
    simp only [rootLevel]
    rw [if_neg hc, this, h.parent h1 h2]; rfl

theorem mem_openLevel_snd {cur : List ℕ} {k : ℕ} :
    k ∈ (openLevel cur).2 ↔ ∃ i ∈ cur, k = i / 2 := by
  fun_induction openLevel cur with
  | case1 => simp
  | case2 i => simp
  | case3 i j r hc ih =>
    have : j / 2 = i / 2 := by omega
    simp [ih, this]
  | case4 i j r hc ih => rw [List.mem_cons, ih]; simp

theorem openLevel_sorted {cur : List ℕ} (h : cur.Pairwise (· < ·)) :
    (openLevel cur).2.Pairwise (· < ·) := by
  fun_induction openLevel cur with
  | case1 => simp
  | case2 i => simp
  | case3 i j r hc ih =>
    simp only [List.pairwise_cons] at h ⊢
    refine ⟨fun k hk => ?_, ih h.2.2⟩
    obtain ⟨a, h1, rfl⟩ := mem_openLevel_snd.1 hk
    have := h.2.1 a h1
    omega
  | case4 i j r hc ih =>
    rw [List.pairwise_cons] at h ⊢
    refine ⟨fun k hk => ?_, ih h.2⟩
    obtain ⟨a, h1, rfl⟩ := mem_openLevel_snd.1 hk
    have h2 := h.1 j (by simp)
    rcases List.mem_cons.1 h1 with rfl | h1
    · omega
    · have := (List.pairwise_cons.1 h.2).1 a h1
      omega

theorem length_openLevel (cur : List ℕ) :
    (openLevel cur).1.length ≤ cur.length ∧ (openLevel cur).2.length ≤ cur.length := by
  fun_induction openLevel cur <;> simp_all
  omega

theorem climb_complete {node : ℕ → D → D → D} {logN : ℕ} {leaf t : ℕ → D}
    (h : IsTree node logN leaf t) (k : ℕ) (hk : k ≤ logN) (cur : List ℕ) (hne : cur ≠ [])
    (hs : cur.Pairwise (· < ·)) (hb : ∀ i ∈ cur, 2 ^ k ≤ i ∧ i < 2 * 2 ^ k) :
    climb (m := Id) node k (cur.map fun i => (i, t i)) ((openFrom k cur).map t) =
      some ([(1, t 1)], []) := by
  induction k generalizing cur with
  | zero =>
    match cur, hne with
    | [i], _ =>
      obtain rfl : i = 1 := by have := hb i (by simp); omega
      rfl
    | i :: j :: r, _ =>
      have h1 := hb i (by simp)
      have h2 := hb j (by simp)
      have := (List.pairwise_cons.1 hs).1 j (by simp)
      omega
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    have hle : 2 ^ (k + 1) ≤ 2 ^ logN := Nat.pow_le_pow_right (by omega) hk
    simp only [climb, openFrom, List.map_append]
    rw [rootLevel_complete h cur fun i hi => by have := hb i hi; omega]
    refine ih (by omega) _ ?_ (openLevel_sorted hs) fun i hi => ?_
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      exact List.ne_nil_of_mem (mem_openLevel_snd.2 ⟨a, ha, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_openLevel_snd.1 hi
      have := hb a ha
      omega

/-- The honest opening of ascending positions is accepted and gives the root. -/
theorem IsTree.root_complete {node : ℕ → D → D → D} {logN : ℕ} {leaf t : ℕ → D}
    (h : IsTree node logN leaf t) {pos : List ℕ} (hne : pos ≠ []) (hs : pos.Pairwise (· < ·))
    (hb : ∀ x ∈ pos, x < 2 ^ logN) :
    root (m := Id) node logN (pos.map fun x => (x, leaf x)) (siblings logN t pos) = some (t 1) := by
  have e : (pos.map fun x => (x, leaf x)).map (fun p => (2 ^ logN + p.1, p.2)) =
      (pos.map (2 ^ logN + ·)).map fun i => (i, t i) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x hx => by simp [h.leaf x (hb x hx)]
  unfold root siblings
  rw [e, climb_complete h logN le_rfl _ (by simpa using hne)
    (List.pairwise_map.2 (hs.imp fun h => by omega)) (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      have := hb x hx
      omega)]
  rfl

theorem root_complete (node : ℕ → D → D → D) (logN : ℕ) (leaf : ℕ → D) {pos : List ℕ}
    (hne : pos ≠ []) (hs : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ logN) :
    root (m := Id) node logN (pos.map fun x => (x, leaf x))
      (siblings logN (build (m := Id) node logN leaf) pos) =
      some (build (m := Id) node logN leaf 1) :=
  (build_isTree node logN leaf).root_complete hne hs hb

theorem length_openFrom (k : ℕ) (cur : List ℕ) : (openFrom k cur).length ≤ cur.length * k := by
  induction k generalizing cur with
  | zero => simp [openFrom]
  | succ k ih =>
    have h1 := length_openLevel cur
    have h2 := (ih (openLevel cur).2).trans (Nat.mul_le_mul_right k h1.2)
    simp only [openFrom, List.length_append, Nat.mul_succ]
    omega

theorem length_siblings (logN : ℕ) (t : ℕ → D) (pos : List ℕ) :
    (siblings logN t pos).length ≤ pos.length * logN := by
  simpa [siblings] using length_openFrom logN (pos.map (2 ^ logN + ·))

/-! ## Changing the monad -/

/-- A relation between programs of two monads that `pure` and `bind` keep. -/
structure Sim (m : Type → Type*) (n : Type → Type*) [Monad m] [Monad n] where
  rel : ∀ {α}, m α → n α → Prop
  pure : ∀ {α} (a : α), rel (pure a) (pure a)
  bind : ∀ {α β} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    rel x y → (∀ a, rel (f a) (g a)) → rel (x >>= f) (y >>= g)

section
variable {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n] (S : Sim m n)
  {f : ℕ → D → D → m D} {g : ℕ → D → D → n D} (h : ∀ i a b, S.rel (f i a b) (g i a b))
include h

theorem Sim.parent (i : ℕ) (a c : D) : S.rel (parent f i a c) (parent g i a c) := by
  unfold Merkle.parent; split <;> exact h ..

theorem Sim.rootLevel (cur : List (ℕ × D)) (s : List D) :
    S.rel (rootLevel f cur s) (rootLevel g cur s) := by
  fun_induction Merkle.rootLevel f cur s with
  | case1 => exact S.pure _
  | case2 => exact S.pure _
  | case3 x c s => exact S.bind (S.parent h ..) fun _ => S.pure _
  | case4 x y r s hc ih =>
    rw [Merkle.rootLevel.eq_def g]; dsimp only; rw [if_pos hc]
    exact S.bind (h ..) fun _ => S.bind ih fun _ => S.pure _
  | case5 x y r hc => simp only [Merkle.rootLevel, if_neg hc]; exact S.pure _
  | case6 x y r hc c s ih =>
    rw [Merkle.rootLevel, if_neg hc]
    exact S.bind (S.parent h ..) fun _ => S.bind ih fun _ => S.pure _

theorem Sim.climb (k : ℕ) (cur : List (ℕ × D)) (s : List D) :
    S.rel (climb f k cur s) (climb g k cur s) := by
  induction k generalizing cur s with
  | zero => exact S.pure _
  | succ k ih =>
    refine S.bind (S.rootLevel h ..) fun o => ?_
    cases o
    · exact S.pure _
    · exact ih ..

theorem Sim.root (logN : ℕ) (o : List (ℕ × D)) (s : List D) :
    S.rel (root f logN o s) (root g logN o s) := by
  refine S.bind (S.climb h ..) fun o => ?_
  split <;> exact S.pure _

theorem Sim.build (logN : ℕ) (leaf : ℕ → D) : S.rel (build f logN leaf) (build g logN leaf) := by
  unfold Merkle.build
  generalize (fun i => leaf (i - 2 ^ logN)) = t
  induction List.range (2 ^ logN - 1) generalizing t with
  | nil => exact S.pure _
  | cons k l ih => exact S.bind (S.bind (h ..) fun _ => S.pure _) ih
end

/-- The graph of a monad morphism. -/
def Sim.ofHom {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n] (φ : ∀ {α}, m α → n α)
    (hp : ∀ {α} (a : α), φ (Pure.pure a) = Pure.pure a)
    (hb : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a)) : Sim m n where
  rel x y := φ x = y
  pure := hp
  bind h1 h2 := by rw [hb, h1]; congr 1; funext a; exact h2 a

/-! ## Number of node calls -/

/-- A cost bound on programs that `pure` and `bind` keep. -/
structure Graded (m : Type → Type*) [Monad m] where
  le : ∀ {α}, m α → ℕ → Prop
  pure : ∀ {α} (a : α) (k : ℕ), le (pure a) k
  bind : ∀ {α β} {x : m α} {f : α → m β} {j k : ℕ},
    le x j → (∀ a, le (f a) k) → le (x >>= f) (j + k)
  mono : ∀ {α} {x : m α} {j k : ℕ}, le x j → j ≤ k → le x k

section
variable {m : Type → Type*} [Monad m] [LawfulMonad m] (G : Graded m)
  {f : ℕ → D → D → m D} (h : ∀ i a b, G.le (f i a b) 1)
include h

theorem Graded.rootLevel {β : Type} (cur : List (ℕ × D)) (s : List D) (k : ℕ)
    (c : Option (List (ℕ × D) × List D) → m β)
    (hc : ∀ o, (∀ p ∈ o, p.1.length ≤ cur.length) → G.le (c o) k) :
    G.le (rootLevel f cur s >>= c) (cur.length + k) := by
  have hp : ∀ i a b, G.le (parent f i a b) 1 := fun i a b => by
    unfold parent; split <;> exact h ..
  fun_induction Merkle.rootLevel f cur s generalizing c with
  | case1 => rw [pure_bind]; exact G.mono (hc _ (by simp)) (by omega)
  | case2 => rw [pure_bind]; exact G.mono (hc _ (by simp)) (by omega)
  | case3 x c s =>
    simp only [bind_assoc, pure_bind]
    exact G.bind (hp ..) fun _ => hc _ (by simp)
  | case4 x y r s _ ih =>
    simp only [bind_assoc, pure_bind]
    refine G.mono (G.bind (h ..) fun d => ih _ fun o ho => hc _ ?_) (by simp; omega)
    rcases o with _ | o
    · simp
    · have := ho o rfl
      simp; omega
  | case5 => rw [pure_bind]; exact G.mono (hc _ (by simp)) (by omega)
  | case6 x y r _ c s ih =>
    simp only [bind_assoc, pure_bind]
    refine G.mono (G.bind (hp ..) fun d => ih _ fun o ho => hc _ ?_) (by simp; omega)
    rcases o with _ | o
    · simp
    · simpa using ho o rfl

theorem Graded.climb (k : ℕ) (cur : List (ℕ × D)) (s : List D) :
    G.le (climb f k cur s) (cur.length * k) := by
  induction k generalizing cur s with
  | zero => exact G.pure ..
  | succ k ih =>
    refine G.mono (G.rootLevel h cur s (cur.length * k) _ fun o ho => ?_) (by rw [Nat.mul_succ]; omega)
    rcases o with _ | o
    · exact G.pure ..
    · exact G.mono (ih ..) (Nat.mul_le_mul_right k (ho o rfl))

/-- Checking an opening of `l` positions takes at most `l * logN` node calls. -/
theorem Graded.root (logN : ℕ) (o : List (ℕ × D)) (s : List D) :
    G.le (root f logN o s) (o.length * logN) := by
  refine G.mono (G.bind (k := 0) (G.climb h ..) fun o => ?_) (by simp)
  split <;> exact G.pure ..

omit [LawfulMonad m] in
theorem Graded.build (logN : ℕ) (leaf : ℕ → D) : G.le (build f logN leaf) (2 ^ logN - 1) := by
  unfold Merkle.build
  generalize (fun i => leaf (i - 2 ^ logN)) = t
  suffices ∀ l : List ℕ, ∀ t, G.le (l.foldlM _ t) l.length by
    simpa using this (List.range (2 ^ logN - 1)) t
  intro l
  induction l with
  | nil => intro t; exact G.pure ..
  | cons k l ih =>
    intro t
    exact G.mono (G.bind (G.bind (k := 0) (h ..) fun _ => G.pure ..) ih) (by simp; omega)
end

end Sylvanite.Merkle

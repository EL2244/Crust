import Ogive.Proof.Three.TidyShape
/-! # An attempt leaves a list only behind the called place -/
noncomputable section
namespace Ogive.Three.Proof.MarksStep
open Classical Finset Function Common Three.Front
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ}

/-- The showing on the list passed or was made under an open seal, and the place k lies behind the called one. -/
def Freed (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) (k : ℕ) : Prop := (i, d) ∈ e.shown ∧ (β.sealed (i, d)).isSome ∧ called β i d < k
structure Once (β : Books Γ) (e : Extra Γ) : Prop where
  marked : ∀ i y d l (k : ℕ), (e.mark i y).isSome → β.lists (i, d) = some l → l.more.places[k]? = some y → Freed β e i d k
  twice : ∀ i y d d' l l' (k k' : ℕ), d ≠ d' → β.lists (i, d) = some l → β.lists (i, d') = some l' → l.more.places[k]? = some y →
    l'.more.places[k']? = some y → Freed β e i d k ∨ Freed β e i d' k'
theorem Once.start : Once (.start : Books Γ) .start := ⟨fun _ _ _ _ _ h => by simp [Extra.start] at h, fun _ _ _ _ _ _ _ _ _ h => by simp [Books.start] at h⟩
theorem Once.frame (h : Once β e) (l : β'.lists = β.lists) (m : e'.mark = e.mark) (f : ∀ i d k, Freed β e i d k → Freed β' e' i d k) : Once β' e' :=
  ⟨fun i y d x k a b c => f _ _ _ (h.marked i y d x k (m ▸ a) (l ▸ b) c),
   fun i y d d' x x' k k' n a b c c' => (h.twice i y d d' x x' k k' n (l ▸ a) (l ▸ b) c c').imp (f _ _ _) (f _ _ _)⟩
theorem called_congr {i d} (g : β'.gave (i, d) = β.gave (i, d)) (s : β'.stages (i, d) = β.stages (i, d)) : called β' i d = called β i d := by
  unfold called; rw [g, s]
/-- A step on a list with no Release so far frees nothing less. -/
theorem Freed.step (t : TidyLists v β e) {x : Γ.Party × Hash} (n : β.gave x = none) (g : ∀ y, y ≠ x → β'.gave y = β.gave y)
    (s : ∀ y, y ≠ x → β'.stages y = β.stages y) (z : ∀ y, (β.sealed y).isSome → (β'.sealed y).isSome) (w : e'.shown = e.shown) {i d k}
    (h : Freed β e i d k) : Freed β' e' i d k := by
  have ne : (i, d) ≠ x := fun q => by have := t.shown _ h.1; rw [q, n] at this; exact absurd this (by simp)
  exact ⟨w ▸ h.1, z _ h.2.1, by rw [called_congr (g _ ne) (s _ ne)]; exact h.2.2⟩
theorem unsealed_some {P : Pool Γ} {d₁ sealed y} (h : (β.sealed y).isSome) : ((unsealed β P d₁ sealed).sealed y).isSome := by
  simp only [unsealed]; split_ifs <;> simp [h]
theorem free_mark {i j : Γ.Party} {l : List Attempt} {y} (h : ((e.free i l).mark j y).isSome) :
    (j = i ∧ ∃ a ∈ l, (a.pid, a.j) = y) ∨ (e.mark j y).isSome := by
  by_cases c : j = i
  · subst c
    simp only [Extra.free, update_self] at h
    cases f : l.find? fun a => (a.pid, a.j) = y with
    | none => rw [f] at h; exact .inr (by simpa using h)
    | some a => exact .inl ⟨rfl, a, List.mem_of_find?_eq_some f, by simpa using List.find?_some f⟩
  · exact .inr (by simpa [Extra.free, update_of_ne c] using h)
/-- A listed attempt lies in a block that was taken, so not in a block that was not. -/
theorem not_listed (t : Tidy v β e) {i pid b K o} (ho : β.opens (i, pid, b) = some o) (hK : o.K = K) (new : (i, pid, b) ∉ e.taken) {d l} {k : ℕ} {j : ℕ}
    (hl : β.lists (i, d) = some l) (hy : l.more.places[k]? = some (pid, b + j)) (hj : j < K) : False := by
  obtain ⟨P, -, -, -, -, -, -, -, same, -, held⟩ := t.lists.lists _ _ _ hl
  rw [← same, List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨x, hx, ex⟩ := hy
  obtain ⟨a, o', w, P', s, ta, oa, -, -, lt, eq⟩ := (held x (List.mem_of_getElem? hx)).1
  have e1 : x.pid = pid := congrArg Prod.fst ex
  have e2 : x.j = b + j := congrArg Prod.snd ex
  have e3 : x.j = a + s := congrArg Attempt.j eq
  rw [e1] at ta oa
  obtain ⟨x1, -, s1, -⟩ := t.blocks.opens _ _ _ _ ho
  obtain ⟨x2, -, s2, -⟩ := t.blocks.opens _ _ _ _ oa
  rcases lt_trichotomy a b with c | c | c
  · have := t.blocks.ranges _ _ _ b _ _ s2 (by simp [s1]) c; omega
  · exact new (c ▸ ta)
  · have := t.blocks.ranges _ _ _ a _ _ s1 (by simp [s2]) c; omega
theorem at_lists {i d l P} (h : β.at i d = some (l, P)) : β.lists (i, d) = some l ∧ β.seat i l.pid = some P := by
  unfold Books.at at h
  cases a : β.lists (i, d) with
  | none => simp [a] at h
  | some l' =>
    cases b : β.seat i l'.pid with
    | none => simp [a, b] at h
    | some P' => simp [a, b] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, b⟩
theorem Once.listed (h : Once β e) {i d₁} {l : Listed (Ask .three Γ)} (new : β.lists (i, d₁) = none) (all : ∀ y ∈ l.more.places, (e.mark i y).isSome)
    (hl : β'.lists = update β.lists (i, d₁) (some l)) (hm : e'.mark = (e.unmark i l.more.places).mark) (f : ∀ i d k, Freed β e i d k → Freed β' e' i d k) :
    Once β' e' := by
  have old {j d x} (a : β'.lists (j, d) = some x) : ((j, d) = (i, d₁) ∧ x = l) ∨ ((j, d) ≠ (i, d₁) ∧ β.lists (j, d) = some x) := by
    by_cases c : (j, d) = (i, d₁)
    · rw [hl, c, update_self] at a; exact .inl ⟨c, (Option.some.inj a).symm⟩
    · rw [hl, update_of_ne c] at a; exact .inr ⟨c, a⟩
  refine ⟨fun j y d x k a b c => ?_, fun j y d d' x x' k k' n a b c c' => ?_⟩
  · have m : (e.mark j y).isSome ∧ (j = i → y ∉ l.more.places) := by
      rw [hm] at a
      by_cases q : j = i
      · subst q; simp only [Extra.unmark, update_self] at a; split_ifs at a with r
        · simp at a
        · exact ⟨a, fun _ => r⟩
      · simp only [Extra.unmark, update_of_ne q] at a; exact ⟨a, fun r => absurd r q⟩
    rcases old b with ⟨q, rfl⟩ | ⟨-, b⟩
    · exact absurd (List.mem_of_getElem? c) (m.2 (congrArg Prod.fst q))
    · exact f _ _ _ (h.marked j y d x k m.1 b c)
  · rcases old a with ⟨q, rfl⟩ | ⟨q, a⟩ <;> rcases old b with ⟨q', rfl⟩ | ⟨q', b⟩
    · exact absurd ((congrArg Prod.snd q).trans (congrArg Prod.snd q').symm) n
    · obtain rfl : j = i := congrArg Prod.fst q
      exact .inr (f _ _ _ (h.marked j y d' x' k' (all y (List.mem_of_getElem? c)) b c'))
    · obtain rfl : j = i := congrArg Prod.fst q'
      exact .inl (f _ _ _ (h.marked j y d x k (all y (List.mem_of_getElem? c')) a c))
    · exact (h.twice j y d d' x x' k k' n a b c c').imp (f _ _ _) (f _ _ _)
theorem marked_of_pre {i} {r : Ask .three Γ} {places} (p : Pre β e (.list i r places)) : ∀ y ∈ r.places, (e.mark i y).isSome := by
  obtain ⟨P, -, -, -, -, -, same, -, all⟩ := p
  intro y hy
  rw [← same, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [(all x hx).1]; rfl
theorem Once.next {a x₀ x r} (h : Once β e) (t : Tidy v β e) (p : Pre β e x) (n : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Once β' e' := by
  have stage {i d₁ rq} {β' : Books Γ} {e' : Extra Γ} (p : Pre β e (.score i d₁ rq)) (l : β'.lists = β.lists) (g : β'.gave = β.gave) (z : β'.sealed = β.sealed)
      (s : ∀ y, y ≠ (i, d₁) → β'.stages y = β.stages y) (m : e'.mark = e.mark) (w : e'.shown = e.shown) : Once β' e' := by
    obtain ⟨_, -, n, -⟩ := p
    exact h.frame l m fun _ _ _ => Freed.step t.lists n (fun _ _ => by rw [g]) s (fun _ q => by rw [z]; exact q) w
  have give {i d₁ n told} {β' : Books Γ} {e' : Extra Γ} (p : Pre β e (.release i d₁ n told)) {y} (l : β'.lists = β.lists)
      (g : β'.gave = update β.gave (i, d₁) y) (z : ∀ y, (β.sealed y).isSome → (β'.sealed y).isSome) (s : β'.stages = β.stages) (m : e'.mark = e.mark)
      (w : e'.shown = e.shown) : Once β' e' :=
    h.frame l m fun _ _ _ => Freed.step t.lists p.2.1 (fun _ c => by rw [g, update_of_ne c]) (fun _ _ => by rw [s]) z w
  have still {β' : Books Γ} {e' : Extra Γ} (l : β'.lists = β.lists) (g : β'.gave = β.gave) (z : β'.sealed = β.sealed) (s : β'.stages = β.stages)
      (m : e'.mark = e.mark) (w : e'.shown = e.shown) : Once β' e' :=
    h.frame l m fun _ _ _ q => ⟨w ▸ q.1, z ▸ q.2.1, by rw [called_congr (congrFun g _) (congrFun s _)]; exact q.2.2⟩
  cases n with
  | dead d => exact absurd fine d
  | idle _ => exact h
  | take l w hP ho pl =>
    rename_i i pid b K sd P o
    obtain ⟨⟨o', ho', hK⟩, new⟩ := p
    obtain rfl : o' = o := Option.some.inj (Eq.symm ho' ▸ ho : some o' = some o)
    refine ⟨fun j y d x k a b c => ?_, h.twice⟩
    rcases free_mark a with ⟨rfl, z, hz, rfl⟩ | a
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      exact (not_listed t ho hK new b c (by simpa using (List.mem_filter.1 hs).2)).elim
    · exact h.marked j y d x k a b c
  | list mu d₁ mine _ _ _ same _ => exact h.listed same.1 (marked_of_pre p) rfl rfl fun _ _ _ q => q
  | opening mu d₁ mine y _ _ _ same _ _ => exact h.listed same.1 (marked_of_pre p) rfl rfl fun _ _ _ q => q
  | scoreDigest => exact stage p rfl rfl rfl (fun _ c => update_of_ne c _ _) rfl rfl
  | scoreName => exact stage p rfl rfl rfl (fun _ c => update_of_ne c _ _) rfl rfl
  | close => exact stage p rfl rfl rfl (fun _ c => update_of_ne c _ _) rfl rfl
  | releaseDigest => exact give p rfl rfl (fun _ q => q) rfl rfl rfl
  | releaseName => exact give p rfl rfl (fun _ q => q) rfl rfl rfl
  | releaseLast => exact give p rfl rfl (fun _ q => unsealed_some (β := noteGave ..) q) rfl rfl rfl
  | releaseEvent => exact give p rfl rfl (fun _ q => unsealed_some (β := noteGave ..) q) rfl rfl rfl
  | showsNo => exact h.frame rfl rfl fun _ _ _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
  | shows hat hs =>
    rename_i i d₁ value l P
    have hl := (at_lists hat).1
    have grow {j d k} (q : Freed β e j d k) : Freed β (Extra.free { e with shown := (i, d₁) :: e.shown } i (l.places.drop (called β i d₁ + 1))) j d k :=
      ⟨List.mem_cons_of_mem _ q.1, q.2⟩
    refine ⟨fun j y d x k a b c => ?_, fun j y d d' x x' k k' n a b c c' => (h.twice j y d d' x x' k k' n a b c c').imp grow grow⟩
    rcases free_mark a with ⟨rfl, z, hz, rfl⟩ | a
    · obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
      rw [List.getElem?_drop] at hm
      obtain ⟨-, -, -, -, -, -, -, -, same, nd, -⟩ := t.lists.lists _ _ _ hl
      have at' : l.more.places[called β j d₁ + 1 + m]? = some (z.pid, z.j) := by rw [← same, List.getElem?_map, hm]; rfl
      by_cases q : d = d₁
      · subst q
        obtain rfl : x = l := Option.some.inj (b.symm.trans hl)
        have : k = called β j d + 1 + m := (List.getElem?_inj (List.getElem?_eq_some_iff.1 c).1 nd).1 (c.trans at'.symm)
        exact ⟨List.mem_cons_self, by show (β.sealed (j, d)).isSome; rw [hs]; rfl, by show called β j d < k; omega⟩
      · rcases h.twice j _ d d₁ x l k _ q b hl c at' with f | f
        · exact grow f
        · exact absurd f.1 p.2
    · exact grow (h.marked j y d x k a b c)
  | _ => exact still rfl rfl rfl rfl rfl rfl
end Ogive.Three.Proof.MarksStep

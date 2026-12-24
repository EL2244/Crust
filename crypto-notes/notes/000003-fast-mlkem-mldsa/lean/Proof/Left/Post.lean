import Proof.Left.Act
import Proof.Left.Join
/-! # The results of two runs, among those of the checker -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx}

/-- The traces begin with the same branches. -/
def Aligned (l l' : List Event) : Prop := ∃ k k', k ++ turns l = k' ++ turns l'

theorem turns_append (a b) : turns (a ++ b) = turns a ++ turns b := List.filter_append ..
theorem large_append (a b) : large (a ++ b) = large a ++ large b := List.filter_append ..

theorem Aligned.first {a b a' b'} (h : Aligned (a ++ b) (a' ++ b')) : Aligned b b' :=
  let ⟨k, k', h⟩ := h; ⟨k ++ turns a, k' ++ turns a', by simpa only [turns_append, List.append_assoc] using h⟩
theorem Aligned.left {a b b'} (h : Aligned (a ++ b) b') : Aligned b b' := first (a' := []) h
theorem Aligned.right {b a' b'} (h : Aligned b (a' ++ b')) : Aligned b b' := first (a := []) h
theorem Aligned.rest {a b a' b'} (h : Aligned (a ++ b) (a' ++ b')) (e : turns b = turns b') : Aligned a a' := by
  obtain ⟨k, k', h⟩ := h
  simp only [turns_append, ← List.append_assoc, e] at h
  exact ⟨k, k', List.append_cancel_right h⟩

structure Done where
  e : End
  c : Conf
  l : List Event
  r : List (Array Cell)

def Post (Γ : Ctx) (outs : Outs) (s : S) (c c' : Conf) (d d' : Done) (A : Prop) : Prop :=
  turns d.l = turns d'.l ∧ ∃ o ∈ outs, o.1.Is Γ d.e ∧ o.1.Is Γ d'.e ∧ Steps Γ s c c' o.2 d.c d'.c A (o.1.Same d.e d'.e ∧ large d.r = large d'.r)

def Covered (Γ : Ctx) (outs : Outs) (x : Res × S) : Prop := ∃ y ∈ outs, x.1.Le Γ y.1 ∧ Le Γ x.2 y.2

theorem Covered.mem {outs : Outs} {x} (h : x ∈ outs) : Covered Γ outs x := ⟨x, h, .refl _, .refl _⟩
theorem Covered.trans {a b : Outs} {x} (h : Covered Γ a x) (k : ∀ y ∈ a, Covered Γ b y) : Covered Γ b x :=
  let ⟨y, m, p, q⟩ := h; let ⟨z, m', p', q'⟩ := k y m; ⟨z, m', p.trans p', q.trans q'⟩
theorem Covered.merge {l : Outs} {x} (h : x ∈ l) : Covered Γ (merge l) x := let ⟨y, a, b, c, _⟩ := merge_sound h; ⟨y, a, b, c⟩

variable {outs outs' : Outs} {s t : S} {c c' : Conf} {d d' : Done} {A B : Prop}

theorem Post.cover (h : Post Γ outs s c c' d d' A) (k : ∀ x ∈ outs, Covered Γ outs' x) : Post Γ outs' s c c' d d' A := by
  obtain ⟨e, o, m, i, i', st⟩ := h
  obtain ⟨y, m', p, q⟩ := k o m
  exact ⟨e, y, m', (p _).1 i, (p _).1 i', (st.trans (q _ _ st.both) fun _ _ => trivial).mono id fun _ z => ⟨(p _).2 _ i i' z.1.1, z.1.2⟩⟩

theorem Post.sub (h : Post Γ outs s c c' d d' A) (k : outs ⊆ outs') : Post Γ outs' s c c' d d' A := h.cover fun _ m => .mem (k m)

/-- A first part, then the rest. -/
theorem Post.after {u u' : Conf} {Q : Prop} {l l' r r'} (st : Steps Γ s c c' t u u' A (Q ∧ large r = large r')) (e : turns l = turns l')
    (h : Post Γ outs t u u' d d' B) (k : Q → B) :
    Post Γ outs s c c' ⟨d.e, d.c, d.l ++ l, d.r ++ r⟩ ⟨d'.e, d'.c, d'.l ++ l', d'.r ++ r'⟩ A := by
  obtain ⟨e', o, m, i, i', st'⟩ := h
  refine ⟨by simp only [turns_append, e, e'], o, m, i, i', (st.trans st' fun _ q => k q.1).mono id fun _ z => ⟨z.2.1, ?_⟩⟩
  simp only [large_append, z.1.2, z.2.2]

theorem Post.from (le : Le Γ s t) (b : Both Γ s c c') (h : Post Γ outs t c c' d d' True) : Post Γ outs s c c' d d' True :=
  let ⟨e, o, m, i, i', st⟩ := h; ⟨e, o, m, i, i', ((le _ _ b).trans st fun _ _ => trivial).mono id fun _ z => z.2⟩

theorem andThen_spec {f : List V → Step} : ∀ {a res}, andThen f a = some res → ∀ x ∈ a,
    match x.1 with | .ok l => ∃ b, f l x.2 = some b ∧ b ⊆ res | _ => x ∈ res
  | y :: r, res, h, x, m => by
    have tail : ∀ {u}, andThen f r = some u → u ⊆ res → x ∈ r → match x.1 with | .ok l => ∃ b, f l x.2 = some b ∧ b ⊆ res | _ => x ∈ res := fun e s m => by
      have := andThen_spec e x m
      split at this
      · exact this.imp fun _ z => ⟨z.1, z.2.trans s⟩
      · exact s this
    obtain ⟨z, u⟩ := y
    cases z <;> simp only [andThen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    case ok =>
      obtain ⟨a, e1, b, e2, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨a, e1, List.subset_append_left ..⟩
      · exact tail e2 (List.subset_append_right ..) m
    all_goals
      obtain ⟨b, e2, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_cons_self ..
      · exact tail e2 (List.subset_cons_self ..) m

theorem Post.clash {x j} (h : Post Γ outs s c c' d d' A) (e : d.e = .ok x ∧ d'.e = .error j ∨ d.e = .error j ∧ d'.e = .ok x) : False := by
  obtain ⟨-, ⟨z, _⟩, -, i, i', -⟩ := h
  rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at i <;> rw [b] at i' <;> cases z <;> simp [Res.Is] at i i'

theorem Post.jump {f res j} (h : Post Γ outs s c c' d d' A) (e : andThen f outs = some res) (k : d.e = .error j) : Post Γ res s c c' d d' A := by
  obtain ⟨t, o, m, i, i', st⟩ := h
  have := andThen_spec e o m
  split at this
  · rename_i z; rw [z, k] at i; simp [Res.Is] at i
  · exact ⟨t, o, this, i, i', st⟩

theorem Post.next {f res x x' u u' l l' r r'} (h : Post Γ outs s c c' ⟨.ok x, u, l, r⟩ ⟨.ok x', u', l', r'⟩ A) (e : andThen f outs = some res) :
    ∃ a t b, f a t = some b ∧ b ⊆ res ∧ Vals Γ a x ∧ Vals Γ a x' ∧ turns l = turns l' ∧ Steps Γ s c c' t u u' A (Same a x x' ∧ large r = large r') := by
  obtain ⟨t, ⟨z, o⟩, m, i, i', st⟩ := h
  have := andThen_spec e _ m
  cases z <;> simp only [Res.Is, reduceCtorEq, exists_false, false_and] at i i'
  obtain ⟨_, p, i⟩ := i; obtain ⟨_, p', i'⟩ := i'; cases p; cases p'
  obtain ⟨b, p, q⟩ := this
  exact ⟨_, o, b, p, q, i, i', t, st⟩

theorem one_spec {f : V → Step} {a s b} (h : one f a s = some b) : ∃ v, a = [v] ∧ f v s = some b := by
  unfold one at h; split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem Vals.one {a : V} {x} (h : Vals Γ [a] [x]) : a.Is Γ x := h.2 0 _ _ rfl rfl
theorem Same.cons {a : V} {x x' l y y'} (h : Same [a] [x] [x']) (k : Same l y y') : Same (a :: l) (x :: y) (x' :: y') :=
  fun | 0, _, p, q => h 0 _ p q | i + 1, _, p, q => k i _ p q

/-! ## Loops -/

def Ends (Γ : Ctx) (turn : Step) (F : List S) (outs : Outs) (u : S) : Prop :=
  ∃ a, turn u = some a ∧ ∀ x ∈ a, if again x then ∃ w ∈ F, Le Γ x.2 w else Covered Γ outs x

theorem iterate_spec {E : Env} {turn : Step} : ∀ {n todo seen exits F outs}, iterate E turn n todo seen exits = some (F, outs) →
    seen ⊆ F ∧ (∀ x ∈ exits, Covered Γ outs x) ∧ (∀ s ∈ todo, ∃ u ∈ F, Le Γ s u) ∧ ∀ u ∈ F, u ∈ seen ∨ Ends Γ turn F outs u
  | n, [], seen, exits, F, outs, h => by
    cases n <;> cases h <;> exact ⟨fun _ => id, fun _ => .mem, nofun, fun _ => .inl⟩
  | 0, _ :: _, _, _, _, _, h => nomatch h
  | n + 1, s :: todo, seen, exits, F, outs, h => by
    rw [iterate] at h
    cases z : seen.any (·.covers s) <;> simp only [z, Bool.cond_true, Bool.cond_false] at h
    case true =>
      obtain ⟨a, b, c, d⟩ := iterate_spec h
      obtain ⟨u, hu, z⟩ := List.any_eq_true.1 z
      exact ⟨a, b, List.forall_mem_cons.2 ⟨⟨u, a hu, covers_sound z⟩, c⟩, d⟩
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b, c, d⟩ := iterate_spec h
    have ex : ∀ x ∈ y.filter (!again ·) ++ exits, Covered Γ outs x := fun x m => (Covered.merge m).trans b
    refine ⟨fun _ m => a (List.mem_cons_of_mem _ m), fun x m => ex x (List.mem_append_right _ m),
      List.forall_mem_cons.2 ⟨⟨_, a (List.mem_cons_self ..), widen_sound⟩, fun s m => c s (List.mem_append_right _ m)⟩, fun u m => ?_⟩
    rcases d u m with k | k
    · refine (List.mem_cons.1 k).symm.imp_right fun k => ⟨y, (congrArg turn k).trans e, fun x hx => ?_⟩
      split
      · obtain ⟨w, hw, -, le, -⟩ := merge_sound (Γ := Γ) (List.mem_filter.2 ⟨hx, ‹_›⟩)
        obtain ⟨u, hu, le'⟩ := c w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))
        exact ⟨u, hu, le.trans le'⟩
      · exact ex x (List.mem_append_left _ (List.mem_filter.2 ⟨hx, by simp [*]⟩))
    · exact .inr k

theorem afterNext_spec : ∀ {a res}, afterBody.afterNext a = some res → ∀ x ∈ a,
    match x.1 with | .ok _ => (.cont, x.2) ∈ res | .brk => (.ok [.low], x.2) ∈ res | .ret _ => x ∈ res | .cont => False
  | (z, u) :: r, res, h, x, m => by
    cases z <;> simp only [afterBody.afterNext, Option.map_eq_some_iff, fail] at h
    case cont => cases h
    all_goals
      obtain ⟨b, e, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_cons_self ..
      · have := afterNext_spec e x m
        split at this <;> first | exact List.mem_cons_of_mem _ this | exact this

theorem afterBody_spec {next : Step} : ∀ {a res}, afterBody next a = some res → ∀ x ∈ a,
    match x.1 with
    | .brk => (.ok [.low], x.2) ∈ res
    | .ret _ => x ∈ res
    | _ => ∃ b k, next x.2 = some b ∧ afterBody.afterNext b = some k ∧ k ⊆ res
  | (z, u) :: r, res, h, x, m => by
    have tail : ∀ {w}, afterBody next r = some w → w ⊆ res → x ∈ r → match x.1 with
        | .brk => (.ok [.low], x.2) ∈ res | .ret _ => x ∈ res | _ => ∃ b k, next x.2 = some b ∧ afterBody.afterNext b = some k ∧ k ⊆ res := fun e s m => by
      have := afterBody_spec e x m
      split at this
      · exact s this
      · exact s this
      · obtain ⟨b, k, p, q, t⟩ := this; exact ⟨b, k, p, q, t.trans s⟩
    cases z <;> simp only [afterBody, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    case ok | cont =>
      obtain ⟨k, ⟨b, p, q⟩, w, e, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨b, k, p, q, List.subset_append_left ..⟩
      · exact tail e (List.subset_append_right ..) m
    all_goals
      obtain ⟨b, e, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_cons_self ..
      · exact tail e (List.subset_cons_self ..) m

end PQ.Left

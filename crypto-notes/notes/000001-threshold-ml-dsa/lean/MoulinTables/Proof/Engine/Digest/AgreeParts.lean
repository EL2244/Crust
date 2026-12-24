import MoulinTables.Proof.Engine.Digest.Plan

/-! # Digests under a fixed function on trees, while no two meet -/
noncomputable section
namespace MoulinTables.Digest.Fixed
open Function Classical Common Forest Scheme
variable {B : Scheme} (g : (z : B.Wide) → Wide.Ans B z)

/-- The digest of a tree, and the digests of a forest. -/
def top (τ : B.Tree) : B.D := g (.inr τ)
@[inherit_doc top] def dig : Forest B.Tag → List B.D | .nil => [] | .cons t b r => top g (t, b) :: dig r
def node (t : B.Tag) (ds : List B.D) : B.D := g (.inl (.inr (.inl t, ds)))
def cell (u : B.U) (ds : List B.D) : B.Val u := g (.inl (.inr (.inr u, ds)))
def placed (u : B.U) (z : B.Z u) : B.Val u := B.read u z (g (.inl (.inl (B.place u z))))

/-! ## The code under the fixed function -/
def takeV (t : B.Tag) (ds : List B.D) (pick : Option (Forest B.Tag)) (m : B.Memo) : B.D × B.Memo :=
  (m.1 (t, ds)).elim ((pick.filter fun b => decide ((t, b) ∉ m.2)).elim (node g t ds, update m.1 (t, ds) (some (node g t ds)), m.2)
    fun b => (top g (t, b), update m.1 (t, ds) (some (top g (t, b))), insert (t, b) m.2)) fun d => (d, m)
def growV : Forest B.Tag → B.Memo → List B.D × B.Memo
  | .nil, m => ([], m)
  | .cons t b r, m => let x := growV b m; let y := takeV g t x.1 (some b) x.2; let z := growV r y.2; (y.1 :: z.1, z.2)
def fetchV (u : B.U) (ds : List B.D) (pick : Option (B.Z u)) (m : B.Kept) : B.Val u × B.Kept :=
  (m.1 (u, ds)).elim ((pick.filter fun z => decide (⟨u, z⟩ ∉ m.2)).elim (cell g u ds, update m.1 (u, ds) (some (cell g u ds)), m.2)
    fun z => (placed g u z, update m.1 (u, ds) (some (placed g u z)), insert ⟨u, z⟩ m.2)) fun v => (v, m)
theorem fixed_take (t ds pick) (m : B.Memo) : fixed g (Scheme.take t ds pick m) = .pure (takeV g t ds pick m) := by
  unfold Scheme.take takeV
  cases m.1 (t, ds) with
  | some d => rfl
  | none => cases pick.filter fun b => decide ((t, b) ∉ m.2) <;> rfl
theorem fixed_fetch (u ds pick) (m : B.Kept) : fixed g (fetch u ds pick m) = .pure (fetchV g u ds pick m) := by
  unfold fetch fetchV
  cases m.1 (u, ds) with
  | some d => rfl
  | none => cases pick.filter fun z => decide ((⟨u, z⟩ : Σ u, B.Z u) ∉ m.2) <;> rfl
theorem fixed_map' {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) {x : Prog Z V α} {a : α} (h : fixed g x = .pure a) (f : α → β) :
    fixed g (f <$> x) = .pure (f a) := by
  rw [map_eq_pure_bind, KeyOnly.fixed_bind, h, PMF.pure_bind]; rfl
theorem fixed_grow (f : Forest B.Tag) (m : B.Memo) : fixed g (grow f m) = .pure (growV g f m) := by
  induction f generalizing m with
  | nil => rfl
  | cons t b r ih ih' =>
    rw [grow, KeyOnly.fixed_bind, ih, PMF.pure_bind]
    dsimp only
    rw [KeyOnly.fixed_bind, fixed_take, PMF.pure_bind]
    exact fixed_map' g (ih' _) _

/-! ## Trees in use and early digests -/
variable (T : List B.Tree) (E : List B.D)
def Bad : Prop := (∃ τ ∈ T, ∃ τ' ∈ T, τ ≠ τ' ∧ top g τ = top g τ') ∨ ∃ d ∈ E, ∃ τ ∈ T, top g τ = d
def Within (f : Forest B.Tag) : Prop := ∀ τ ∈ f.trees, τ ∈ T
def Off (ds : List B.D) : Prop := ∃ d ∈ ds, d ∈ E
def Far (u : B.U) (ds : List B.D) : Prop := Off E ds ∨ ∃ f, dig g f = ds ∧ Within T f ∧ ∀ z, B.Good u z → f ≠ B.wood u z
/-- Each digest that was given is that of a tree in use, or came from the cell of a call with an early digest. -/
structure Sound (m : B.Memo) : Prop where
  given : ∀ t ds d, m.1 (t, ds) = some d → (∃ b, ds = dig g b ∧ d = top g (t, b) ∧ Within T (one t b)) ∨ d = node g t ds ∧ Off E ds
  used : ∀ τ ∈ m.2, m.1 (τ.1, dig g τ.2) ≠ none
/-- The same for streams. -/
structure Held (c : B.Kept) : Prop where
  given : ∀ u ds v, c.1 (u, ds) = some v →
    (∃ z, B.Good u z ∧ ds = dig g (B.wood u z) ∧ Within T (B.wood u z) ∧ v = placed g u z) ∨ v = cell g u ds ∧ Far g T E u ds
  used : ∀ y ∈ c.2, c.1 (y.1, dig g (B.wood y.1 y.2)) ≠ none
/-- A digest that was seen is that of its tree. -/
def True' (k : Seen B.Tag B.D) : Prop := ∀ d t b, k d = some (t, b) → top g (t, b) = d ∧ Within T (one t b)
variable {g T E} {T' : List B.Tree} {E' : List B.D}

theorem within_cons {t b r} : Within T (.cons t b r) ↔ (t, b) ∈ T ∧ Within T b ∧ Within T r := by
  simp only [Within, Forest.trees, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq]
theorem within_nil : Within T .nil := nofun
theorem within_one {t b} : Within T (one t b) ↔ (t, b) ∈ T ∧ Within T b := by simp only [one, within_cons, within_nil, and_true]
theorem Within.mono {f} (h : Within T f) (a : T ⊆ T') : Within T' f := fun τ e => a (h τ e)
theorem Off.mono {ds} (h : Off E ds) (a : E ⊆ E') : Off E' ds := h.imp fun _ e => ⟨e.1, a e.2⟩
theorem Far.mono {u ds} (h : Far g T E u ds) (a : T ⊆ T') (b : E ⊆ E') : Far g T' E' u ds :=
  h.imp (·.mono b) fun ⟨f, x, y, z⟩ => ⟨f, x, y.mono a, z⟩
theorem Bad.mono (h : Bad g T E) (a : T ⊆ T') (b : E ⊆ E') : Bad g T' E' :=
  h.imp (fun ⟨x, hx, y, hy, e⟩ => ⟨x, a hx, y, a hy, e⟩) fun ⟨d, hd, x, hx, e⟩ => ⟨d, b hd, x, a hx, e⟩
theorem Sound.mono {m} (h : Sound g T E m) (a : T ⊆ T') (b : E ⊆ E') : Sound g T' E' m :=
  ⟨fun t ds d e => (h.given t ds d e).imp (fun ⟨x, p, q, w⟩ => ⟨x, p, q, w.mono a⟩) fun w => ⟨w.1, w.2.mono b⟩, h.used⟩
theorem Held.mono {c} (h : Held g T E c) (a : T ⊆ T') (b : E ⊆ E') : Held g T' E' c :=
  ⟨fun u ds v e => (h.given u ds v e).imp (fun ⟨z, p, q, w, x⟩ => ⟨z, p, q, w.mono a, x⟩) fun w => ⟨w.1, w.2.mono a b⟩, h.used⟩
theorem True'.mono {k} (h : True' g T k) (a : T ⊆ T') : True' g T' k := fun d t b e => ⟨(h d t b e).1, (h d t b e).2.mono a⟩

theorem top_inj (n : ¬ Bad g T E) {τ τ'} (a : τ ∈ T) (b : τ' ∈ T) (e : top g τ = top g τ') : τ = τ' :=
  by_contra fun d => n (.inl ⟨τ, a, τ', b, d, e⟩)
theorem dig_inj (n : ¬ Bad g T E) {f f'} (a : Within T f) (b : Within T f') (e : dig g f = dig g f') : f = f' := by
  induction f generalizing f' with
  | nil => cases f' with | nil => rfl | cons => cases e
  | cons t x r _ ih =>
    cases f' with
    | nil => cases e
    | cons t' x' r' =>
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (top_inj n (within_cons.1 a).1 (within_cons.1 b).1 e₁)
      rw [ih (within_cons.1 a).2.2 (within_cons.1 b).2.2 e₂]
theorem not_off (n : ¬ Bad g T E) {f} (a : Within T f) : ¬ Off E (dig g f) := by
  induction f with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons t x r _ ih =>
    rintro ⟨d, h, e⟩
    rcases List.mem_cons.1 h with rfl | h
    exacts [n (.inr ⟨_, e, _, (within_cons.1 a).1, rfl⟩), ih (within_cons.1 a).2.2 ⟨d, h, e⟩]
theorem not_far (n : ¬ Bad g T E) {u z} (ok : B.Good u z) (a : Within T (B.wood u z)) : ¬ Far g T E u (dig g (B.wood u z)) := by
  rintro (h | ⟨f, e, w, h⟩)
  exacts [not_off n a h, h z ok (dig_inj n w a e)]
theorem read_cons (k : Seen B.Tag B.D) (d ds) : k.read (d :: ds) = (k d).bind fun x => cons x.1 x.2 <$> k.read ds := rfl
theorem read_some {k} (h : True' g T k) {ds f} (e : k.read ds = some f) : dig g f = ds ∧ Within T f := by
  induction ds generalizing f with
  | nil => cases e; exact ⟨rfl, within_nil⟩
  | cons d ds ih =>
    rw [read_cons] at e
    obtain ⟨⟨t, b⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, e₃, rfl⟩ := Option.map_eq_some_iff.1 e₂
    have := h d t b e₁
    exact ⟨by rw [dig, this.1, (ih e₃).1], within_cons.2 ⟨(within_one.1 this.2).1, (within_one.1 this.2).2, (ih e₃).2⟩⟩
theorem read_none (s : B.Log) {ds} (e : s.seen.read ds = none) : Off (s.miss ds ++ s.early) ds := by
  have : ∃ d ∈ ds, s.seen d = none := by
    induction ds with
    | nil => cases e
    | cons d ds ih =>
      rcases a : s.seen d with _ | x
      · exact ⟨d, List.mem_cons_self, a⟩
      · rw [read_cons, a] at e
        exact (ih (Option.map_eq_none_iff.1 e)).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  rcases a : ds.find? fun d => decide (s.seen d = none) with _ | d
  · obtain ⟨d, h, h'⟩ := this
    exact absurd (decide_eq_true h') (List.find?_eq_none.1 a d h)
  · exact ⟨d, List.mem_of_find?_eq_some a, List.mem_append_left _ (by simp [Log.miss, a])⟩

/-! ## Calls -/
theorem Sound.put {m} (h : Sound g T E m) {t ds d} {U : Set B.Tree}
    (new : (∃ b, ds = dig g b ∧ d = top g (t, b) ∧ Within T (one t b)) ∨ d = node g t ds ∧ Off E ds)
    (hU : ∀ τ ∈ U, τ ∈ m.2 ∨ (τ.1, dig g τ.2) = (t, ds)) : Sound g T E (update m.1 (t, ds) (some d), U) := by
  refine ⟨fun t' ds' d' e => ?_, fun τ a => ?_⟩
  · by_cases c : (t', ds') = (t, ds)
    · cases c; simp only [update_self, Option.some.injEq] at e; exact e ▸ new
    · exact h.given t' ds' d' ((update_of_ne c ..).symm.trans e)
  · by_cases c : (τ.1, dig g τ.2) = (t, ds)
    · simp [c]
    · exact fun e => h.used τ ((hU τ a).resolve_right c) ((update_of_ne c ..).symm.trans e)
theorem take_tree (n : ¬ Bad g T E) {m} (h : Sound g T E m) {t b} (w : Within T (one t b)) :
    (takeV g t (dig g b) (some b) m).1 = top g (t, b) ∧ Sound g T E (takeV g t (dig g b) (some b) m).2 := by
  unfold takeV
  rcases e : m.1 (t, dig g b) with _ | d
  · have u : (t, b) ∉ m.2 := fun a => h.used _ a e
    rw [Option.filter_some, if_pos (decide_eq_true u)]
    exact ⟨rfl, h.put (.inl ⟨b, rfl, rfl, w⟩) fun τ a => (Set.mem_insert_iff.1 a).symm.imp id fun c => by rw [c]⟩
  · refine ⟨?_, h⟩
    rcases h.given _ _ _ e with ⟨b', x, y, z⟩ | ⟨-, o⟩
    · rw [dig_inj n (within_one.1 w).2 (within_one.1 z).2 x]; exact y
    · exact (not_off n (within_one.1 w).2 o).elim
theorem take_off (n : ¬ Bad g T E) {m} (h : Sound g T E m) {t ds} (o : Off E ds) :
    (takeV g t ds none m).1 = node g t ds ∧ Sound g T E (takeV g t ds none m).2 := by
  unfold takeV
  rcases e : m.1 (t, ds) with _ | d
  · exact ⟨rfl, h.put (.inr ⟨rfl, o⟩) fun τ a => .inl a⟩
  · refine ⟨?_, h⟩
    rcases h.given _ _ _ e with ⟨b', rfl, -, z⟩ | ⟨x, -⟩
    exacts [(not_off n (within_one.1 z).2 o).elim, x]
theorem grow_dig (n : ¬ Bad g T E) {f m} (h : Sound g T E m) (w : Within T f) : (growV g f m).1 = dig g f ∧ Sound g T E (growV g f m).2 := by
  induction f generalizing m with
  | nil => exact ⟨rfl, h⟩
  | cons t b r ih ih' =>
    obtain ⟨w₁, w₂, w₃⟩ := within_cons.1 w
    have a := ih h w₂
    have c := take_tree n a.2 (within_one.2 ⟨w₁, w₂⟩)
    have e := ih' c.2 w₃
    simp only [growV, a.1, dig]
    exact ⟨by rw [c.1, e.1], e.2⟩
theorem Held.put {c} (h : Held g T E c) {u ds} {v : B.Val u} {U : Set (Σ u, B.Z u)}
    (new : (∃ z, B.Good u z ∧ ds = dig g (B.wood u z) ∧ Within T (B.wood u z) ∧ v = placed g u z) ∨ v = cell g u ds ∧ Far g T E u ds)
    (hU : ∀ y ∈ U, y ∈ c.2 ∨ (y.1, dig g (B.wood y.1 y.2)) = (u, ds)) : Held g T E (update c.1 (u, ds) (some v), U) := by
  refine ⟨fun u' ds' v' e => ?_, fun y a => ?_⟩
  · by_cases x : (u', ds') = (u, ds)
    · cases x; simp only [update_self, Option.some.injEq] at e; exact e ▸ new
    · exact h.given u' ds' v' ((update_of_ne x ..).symm.trans e)
  · by_cases x : (y.1, dig g (B.wood y.1 y.2)) = (u, ds)
    · obtain ⟨u', z⟩ := y
      cases x; simp
    · exact fun e => h.used y ((hU y a).resolve_right x) ((update_of_ne x ..).symm.trans e)
theorem fetch_own (ok : B.Ok) (n : ¬ Bad g T E) {c} (h : Held g T E c) {u z} (good : B.Good u z) (w : Within T (B.wood u z)) :
    (fetchV g u (dig g (B.wood u z)) (some z) c).1 = placed g u z ∧ Held g T E (fetchV g u (dig g (B.wood u z)) (some z) c).2 := by
  unfold fetchV
  rcases e : c.1 (u, dig g (B.wood u z)) with _ | d
  · have a : (⟨u, z⟩ : Σ u, B.Z u) ∉ c.2 := fun a => h.used _ a e
    rw [Option.filter_some, if_pos (decide_eq_true a)]
    exact ⟨rfl, h.put (.inl ⟨z, good, rfl, w, rfl⟩) fun y a => (Set.mem_insert_iff.1 a).symm.imp id fun x => by rw [x]⟩
  · refine ⟨?_, h⟩
    rcases h.given _ _ _ e with ⟨z', a, x, y, v⟩ | ⟨-, o⟩
    · rw [ok.one u z z' good a (dig_inj n w y x)]; exact v
    · exact (not_far n good w o).elim
theorem fetch_far (n : ¬ Bad g T E) {c} (h : Held g T E c) {u ds} (o : Far g T E u ds) :
    (fetchV g u ds none c).1 = cell g u ds ∧ Held g T E (fetchV g u ds none c).2 := by
  unfold fetchV
  rcases e : c.1 (u, ds) with _ | d
  · exact ⟨rfl, h.put (.inr ⟨rfl, o⟩) fun y a => .inl a⟩
  · refine ⟨?_, h⟩
    rcases h.given _ _ _ e with ⟨z, a, rfl, y, -⟩ | ⟨x, -⟩
    exacts [(not_far n a y o).elim, x]

end MoulinTables.Digest.Fixed

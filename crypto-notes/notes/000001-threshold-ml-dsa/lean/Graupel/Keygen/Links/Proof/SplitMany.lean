import Graupel.Keygen.Links.Proof.SplitRing
/-! # All sessions of the later rounds on both sides -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common Common.Channels Common.Threshold Whole
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {c rd : Side J → Prop}

def find {A B : Type} (l : List (A × B)) (s : A) : Option B := l.lookup s
def put {A B : Type} (l : List (A × B)) (s : A) (x : B) : List (A × B) := l.map fun z => if z.1 = s then (s, x) else z
theorem many_within {Λ : Tools} (s x) (u : Λ.Name × List (Λ.Name × Floor Λ T N F × Ring Λ)) :
    (many Λ T N C loads F Q).answer (.within s x) u = (find u.2 s).elim (pure (none, u)) fun y => if x.Fits s then
      (fun r => (some r.1, u.1, put u.2 s r.2)) <$> (wire Λ T N C loads F).answer x y else pure (none, u) := by
  dsimp only [many]
  split <;> rename_i e <;> rw [show find u.2 s = _ from e] <;> rfl
theorem many_enter {Λ : Tools} (x) : ∃ y : Floor Λ T N F × Ring Λ,
    (∀ i, (y.1.1 i).me = i ∧ (y.1.1 i).round = 22) ∧ ∀ u : Λ.Name × List (Λ.Name × Floor Λ T N F × Ring Λ), (many Λ T N C loads F Q).enter x u =
      if u.2.length < Q ∧ find u.2 u.1 = none then pure (u.1, u.2 ++ [(u.1, y)]) else pure u := ⟨_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
theorem lookup_rel {A B : Type} {S : A → B → B → Prop} {l l' : List (A × B)}
    (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ S a.1 a.2 b.2) l l') (s : A) : Option.Rel (S s) (find l s) (find l' s) := by
  induction h with
  | nil => exact .none
  | @cons a b _ _ e _ ih =>
    obtain ⟨k, x⟩ := a; obtain ⟨_, y⟩ := b; obtain ⟨rfl, e⟩ := e
    cases q : s == k <;> simp only [find, List.lookup, q]
    exacts [ih, .some (eq_of_beq q ▸ e)]
theorem put_rel {A B : Type} {S S' : A → B → B → Prop} {l l' : List (A × B)} (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ S a.1 a.2 b.2) l l')
    (le : ∀ a x y, S a x y → S' a x y) {s x y} (e : S' s x y) : List.Forall₂ (fun a b => a.1 = b.1 ∧ S' a.1 a.2 b.2) (put l s x) (put l' s y) :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun a b k => by
    rw [← k.1]; split_ifs; exacts [⟨rfl, e⟩, ⟨k.1, le _ _ _ k.2⟩]))
variable (J F) in
abbrev Runs := J.late.Name × List (J.late.Name × Floor J.late T N F × Ring J.late)
def Later (c rd : Side J → Prop) (k k' : Runs J F) : Prop :=
  k.1 = k'.1 ∧ List.Forall₂ (fun a b => a.1 = b.1 ∧ Sess F c rd a.1 a.2 b.2) k.2 k'.2
variable {k k' : Runs J F}
theorem Later.cuts (h : Later c rd k k') {t} (ht : ¬ rd t) : Later (fun x => c x ∨ x = t) rd k k' :=
  ⟨h.1, h.2.imp fun _ _ ⟨a, b, n, n', e, s⟩ => ⟨a, b, n, n', e, s.cuts ht⟩⟩

theorem many_low {x : Among J.late T N F} (hx : ∀ s y, x = .within s y → ¬ IsBegin y) (h : Later c rd k k') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Later c rd r.2 r'.2) ((many J.late T N C loads F Q).answer x k) ((many J.late T N C loads F Q).answer x k') := by
  cases x with
  | pub z => exact Along.same (pub_step z) fun _ => ⟨rfl, h⟩
  | name s => exact .pure ⟨rfl, rfl, h.2⟩
  | within s y =>
    have := lookup_rel h.2 s
    rw [many_within, many_within]
    generalize find k.2 s = o, find k'.2 s = o' at this
    cases this with
    | none => exact .pure ⟨rfl, h⟩
    | some e =>
      exact .ite (fun _ => (plain_low (hx s y rfl) e).map fun a b q => ⟨congrArg some q.1, h.1, put_rel h.2 (fun _ _ _ => id) q.2⟩) fun _ => .pure ⟨rfl, h⟩
theorem many_grow (s i name past keys) (h : Later c rd k k') :
    Grow c rd (fun rd' (r r' : Option (Option Message) × Runs J F) => r.1 = r'.1 ∧ Later c rd' r.2 r'.2)
      ((many J.late T N C loads F Q).answer (.within s (.inr (.inr (.inr (i, .begin name past (fun _ => some i) keys))))) k)
      ((many J.late T N C loads F Q).answer (.within s (.inr (.inr (.inr (i, .begin name past (mark c name i) keys))))) k') := by
  have := lookup_rel h.2 s
  rw [many_within, many_within]
  generalize find k.2 s = o, find k'.2 s = o' at this
  cases this with
  | none => exact Low.grow (.pure ⟨rfl, h⟩)
  | some e =>
    by_cases q : name = s
    · subst q
      rw [Option.elim_some, Option.elim_some, if_pos (by exact rfl), if_pos (by exact rfl)]
      exact (begin_grow i past keys e).map fun rd' a b le q => ⟨congrArg some q.1, h.1,
        put_rel h.2 (fun _ _ _ ⟨b, n, n', e, s⟩ => ⟨b, n, n', e, s.mono le⟩) q.2⟩
    · rw [Option.elim_some, Option.elim_some, if_neg (by exact q), if_neg (by exact q)]
      exact Low.grow (.pure ⟨rfl, h⟩)
theorem enter_low (x) (h : Later c rd k k') :
    Low c rd (Later c rd) ((many J.late T N C loads F Q).enter x k) ((many J.late T N C loads F Q).enter x k') := by
  have := lookup_rel h.2 k.1
  have e : find k.2 k.1 = none ↔ find k'.2 k'.1 = none := by
    rw [← h.1]; generalize find k.2 k.1 = o, find k'.2 k.1 = o' at this; cases this <;> simp
  obtain ⟨y, hy, eq⟩ := many_enter (C := C) (loads := loads) (F := F) (Q := Q) x
  rw [eq, eq]
  by_cases q : k.2.length < Q ∧ find k.2 k.1 = none
  · rw [if_pos q, if_pos ⟨h.2.length_eq ▸ q.1, e.1 q.2⟩]
    exact .pure ⟨h.1, List.rel_append h.2 (.cons ⟨h.1, rfl, _, _, ⟨rfl, rfl⟩, fun i _ => ⟨(hy i).1, .inl (hy i).2⟩⟩ .nil)⟩
  · rw [if_neg q, if_neg fun a => q ⟨h.2.length_eq ▸ a.1, e.2 a.2⟩]
    exact .pure h
theorem last_low (f) (h : Later c rd k k') :
    Low c rd Eq ((many J.late T N C loads F Q).last f k) ((many J.late T N C loads F Q).last f k') := by
  refine Along.same (P' := Eq) ?_ fun _ => rfl
  obtain ⟨_, l⟩ := k; obtain ⟨_, l'⟩ := k'
  replace h := h.2
  dsimp only at h ⊢
  induction h with
  | nil => exact .pure rfl
  | @cons a b _ _ e t ih =>
    erw [List.mapM_cons, List.mapM_cons]
    refine .seq ?_ fun _ => .seq ih fun _ => .pure rfl
    obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; obtain ⟨-, rfl, -⟩ := e
    exact Along.same (.via (fun z => pub_step (.inl (.inl z))) _) fun _ => rfl
end Graupel.Keygen.Links.Split

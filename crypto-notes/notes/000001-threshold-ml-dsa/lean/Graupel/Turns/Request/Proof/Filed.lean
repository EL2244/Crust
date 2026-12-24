import Graupel.Turns.Request.Statement.Scheme
import Graupel.Proof.TextBase
/-! # Graupel on request: kept shares are filed under the batch and the view of their run -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Common.Hop
variable {E : Evaluator}

/-- The message is not the first online one. -/
def Other : Output → Prop | .openers .. => False | _ => True
/-- What a step of Graupel does to the runs. -/
def Effect (s : State E) (r : ℕ) (x : Input) (y : Output × State E) : Prop := y = (.refused, s) ∨
  ∃ X, y.2.run = update s.run r X ∧ (¬ Signing X ∧ Other y.1 ∨
    (∃ S rid I msg view m g t μ b k, s.run r = .idle ∧ x = .sign S rid I msg ∧ y.1 = .openers view m g ∧
      X = .opened t rid view μ b k) ∨
    ∃ t rid view μ b k z view' live, s.run r = .opened t rid view μ b k ∧ y.1 = .valueShares z ∧ X = .told t rid view' live)
theorem step_effect (s : State E) (r : ℕ) (x : Input) : Leaves (Effect s r x) (step s r x) := by
  unfold step
  dsimp only
  repeat' first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, rfl, .inl ⟨id, trivial⟩⟩
    | exact Or.inr ⟨_, rfl, .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, ‹_›, rfl, rfl, rfl⟩)⟩
    | exact Or.inr ⟨_, rfl, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, ‹_›, rfl, rfl⟩)⟩
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
theorem leaves_forEach {β γ : Type} {n : ℕ} (L : Fin n → Option β) (f : Fin n → β → Code E γ) :
    Leaves (fun y => ∀ a, (y a).isSome = (L a).isSome) (forEach L f) := by
  have all {n : ℕ} {p : Fin n → Code E (Option γ)} {P : Fin n → Option γ → Prop} (h : ∀ i, Leaves (P i) (p i)) :
      Leaves (fun v => ∀ i, P i (v i)) (each n p) := by
    induction n with
    | zero => exact fun i => i.elim0
    | succ n ih => exact leaves_bind (h 0) fun a u => leaves_bind (ih fun i => h i.succ) fun v w i => Fin.cases u w i
  refine all (P := fun a y => y.isSome = (L a).isSome) fun a => ?_
  cases L a
  exacts [rfl, leaves_map _ fun _ => rfl]
/-- The last message comes from step W3 alone, with an entry for each reported value. -/
def Last (s : State E) (r : ℕ) (x : Input) (y : Output × State E) : Prop := ∀ z, y.1 = .responseShares z →
  ∃ t rid view live v, s.run r = .told t rid view live ∧ x = .values v ∧ ∀ a, (v a).isSome → (z a).isSome
theorem step_last (s : State E) (r : ℕ) (x : Input) : Leaves (Last s r x) (step s r x) := by
  unfold step
  dsimp only
  split
  case h_7 t rid view live v e =>
    split_ifs with _ fits
    · refine leaves_bind (leaves_true _) fun _ _ => Proof.Text.leaves_then (leaves_forEach ..) fun z h => ?_
      rintro _ ⟨⟩
      refine ⟨_, _, _, _, _, e, rfl, fun a u => ?_⟩
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 ((fits a).1 u)
      obtain ⟨_, e'⟩ := Option.isSome_iff_exists.1 u
      rw [h a, e, e']; rfl
    all_goals exact fun _ e => by cases e
  all_goals repeat' first
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
    | exact fun _ e => by cases e
theorem keep_other {run run' x y} (ne : run' ≠ run) (k : Store) : (keep run x y k).session run' = k.session run' := by
  unfold keep
  split
  exacts [update_of_ne ne .., rfl, rfl]
theorem keep_same {y} (h : Other y) (run x) (k : Store) : (keep run x y k).session = k.session := by
  unfold keep
  split
  exacts [h.elim, rfl, rfl]
theorem keep_refused (run x) (k : Store) : keep run x .refused k = k := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _) | _ <;> rfl
theorem input_sign {p x S rid I msg} (h : input p x = some (.sign S rid I msg)) : ∃ k, x = .inl (.sign ⟨k, S, msg, .inr (rid, I)⟩) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  iterate 3 cases h
  · simp only [input] at h
    split_ifs at h
    cases h; exact ⟨_, rfl⟩
  iterate 3 cases h
  cases x <;> cases h
theorem Effect.tracks {s : State E} {k r x x' y} (e : Effect s r x' y) (hx : input s.secrets x = some x') (h : Tracks (s, k)) :
    Tracks (y.2, keep r x y.1 k) := by
  obtain rfl | ⟨X, u, e⟩ := e
  · rwa [keep_refused]
  intro run
  have old := h run
  dsimp only at old ⊢
  rw [u]
  by_cases ne : run = r
  swap; · rwa [update_of_ne ne, keep_other ne]
  subst ne
  rw [update_self]
  obtain e | ⟨S, rid, I, msg, view, m, g, t, μ, b, kept, -, rfl, e, rfl⟩ | ⟨t, rid, view, μ, b, kept, z, view', live, a, e, rfl⟩ := e
  · cases X <;> first | trivial | exact (e.1 trivial).elim
  · obtain ⟨_, rfl⟩ := input_sign hx
    rw [e]; exact update_self ..
  · rw [a] at old
    rw [e, keep_same (y := .valueShares z) trivial]; exact congrArg Prod.fst old
theorem Effect.stays {s : State E} {k r x' y} (e : Effect s r x' y) (x r') (h : Signing (s.run r')) :
    (keep r x y.1 k).session r' = k.session r' := by
  obtain rfl | ⟨X, -, e | ⟨_, _, _, _, _, _, _, _, _, _, _, a, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, e, -⟩⟩ := e
  · rw [keep_refused]
  · rw [keep_same e.2]
  · exact keep_other (fun c => by rw [c, a] at h; exact h) k
  · rw [e, keep_same (y := .valueShares _) trivial]
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
/-- A step of Graupel's scheme refuses, or it is a step of the party's code on the input that the command gives. -/
theorem whole_step (F : Primitives E) (T N i run x) (s : State E) : Leaves (fun y => y = ((.refused, []), s) ∨
    ∃ x', input s.secrets x = some x' ∧ Effect s run x' (y.1.1, y.2) ∧ Last s run x' (y.1.1, y.2))
      ((Graupel.scheme F T N).step i run x () s) := by
  refine Proof.Text.leaves_via ?_ _
  cases e : input s.secrets x with
  | none => exact .inl rfl
  | some x' =>
    exact Proof.Text.leaves_then (Proof.Text.leaves_via (leaves_and (step_effect s run x') (step_last s run x')) _)
      fun _ u => .inr ⟨x', rfl, u⟩
theorem serve_session (a) (k : Store) : (serve a k).2.session = k.session := by
  cases a
  · simp only [serve]
    cases k.held _ _ <;> rfl
  · rfl
theorem Effect.begins {s : State E} {r x x' y} (e : Effect s r x' y) (hx : input s.secrets x = some x') (k r')
    (h : Signing (y.2.run r')) : Signing (s.run r') ∨ r' = r ∧ ∃ q rid I view m g, x = .inl (.sign q) ∧
      q.aux = .inr (rid, I) ∧ y.1 = .openers view m g ∧ (keep r x y.1 k).session r' = (rid, view) := by
  obtain rfl | ⟨X, u, e⟩ := e
  · exact .inl h
  rw [u] at h
  by_cases ne : r' = r
  swap; · exact .inl (by rwa [update_of_ne ne] at h)
  subst ne
  rw [update_self] at h
  obtain e | ⟨S, rid, I, msg, view, m, g, -, -, -, -, -, rfl, e, -⟩ | ⟨_, _, _, _, _, _, _, _, _, a, -⟩ := e
  · exact (e.1 h).elim
  · obtain ⟨_, rfl⟩ := input_sign hx
    exact .inr ⟨rfl, _, rid, I, view, m, g, rfl, rfl, e, by rw [e]; exact update_self ..⟩
  · exact .inl (by rw [a]; trivial)
theorem keep_held {z : ByAttempt (LockShare × ResponseShare)} {a} (h : (z a).isSome) (run x) (k : Store) :
    ∃ v, (keep run x (.responseShares z) k).held (k.session run).1 a = some ((k.session run).2, v) := by
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 h
  have : keep run x (.responseShares z) k = k.filed run z := by
    rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _) | _ <;> rfl
  exact ⟨p.2, by simp [this, Store.filed, e]⟩
theorem filed_holds : Filed := fun E F T N => by
  refine ⟨Proof.Text.leaves_then (P := fun d => ∀ i r, (d.2.1 i).run r = .idle) (Proof.Text.leaves_then
    (P := fun d => ∀ i r, (d.2 i).run r = .idle) ?_ fun _ u => u) fun _ u i => ⟨fun r => ?_, fun r => ?_⟩,
    fun i run x s h => ?_⟩
  · unfold deal
    iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact fun _ _ => rfl
  · rw [u]; trivial
  · rw [u]; exact id
  rcases x with c | m | a
  iterate 2
    refine Proof.Text.leaves_then (whole_step F T N i run _ s.1) ?_
    rintro ⟨⟨y, n⟩, s'⟩ (e | ⟨x', e, u, l⟩)
    · cases e
      exact ⟨(congrArg (fun k => Tracks (s.1, k)) (keep_refused run _ s.2)).mpr h, fun _ => .inl,
        fun r _ => congrArg (·.session r) (keep_refused run _ s.2), nofun⟩
    · refine ⟨u.tracks e h, fun r v => (u.begins e s.2 r v).imp_right (.imp_right ?_), u.stays _, fun L eL => ?_⟩
      · rintro ⟨q, rid, I, view, m, g, e₁, e₂, e₃, e₄⟩
        cases e₁ <;> exact ⟨q, rid, I, view, m, g, rfl, e₂, congrArg sent e₃, e₄⟩
      cases y <;> cases eL
      obtain ⟨_, _, _, _, _, a, -⟩ := l _ rfl
      refine ⟨by rw [a]; trivial, fun a v => ?_⟩
      first | exact keep_held (by simpa using v) run (.inr m) s.2 | exact keep_held (by simpa using v) run _ s.2
  refine ⟨fun r => ?_, fun _ => .inl, fun r _ => congrFun (serve_session a s.2) r, fun L e => ?_⟩
  · have := h r
    rwa [← serve_session a s.2] at this
  · cases a
    · simp only [serve] at e
      generalize s.2.held _ _ = o at e
      cases o <;> cases e
    · cases e
end Graupel.OnRequest

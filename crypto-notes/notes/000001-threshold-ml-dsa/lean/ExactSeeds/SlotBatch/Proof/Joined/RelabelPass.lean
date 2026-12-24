import ExactSeeds.SlotBatch.Proof.Joined.RelabelFunc
import ExactSeeds.SlotBatch.Proof.Joined.Watch
/-! # Passes in the ideal world of batches

A name has one last digest, two names have two, and a run keeps the number of its salt. The facts hold for each source of values. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User front acts)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

section Base
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R) (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
  (want : Option J.E.Dg) (d : J.Desk h)
/-- A call of an honest party acts on the functionality as its side says. -/
theorem base_user (c : J.E.User) {P : User.Ans J.E c × J.E.Func → Prop} (p : Leaves P (SeedEngine.Setting.user J.X c d.state.1)) :
    Leaves (fun y => P (y.1, y.2.state.1)) (base back ends want (.inl c) d) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  exact leaves_map.2 (leaves_serve_result (P := fun y : User.Ans J.E c × Prep.State J.E (J.ρ h) => P (y.1, y.2.1))
    (leaves_map.2 p) _ _)
theorem base_grows (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) : Leaves (fun y => Grows d.state.1 y.2.state.1 ∧
    ((∀ i, c ≠ .inl (.draw i)) → y.2.state.1.count = d.state.1.count)) (base back ends want c d) := by
  rcases c with c | c
  · exact leaves_mono (base_user back ends want d c (user_grows J.X c)) fun y q => ⟨q.1, fun n => q.2 fun i e => n i (e ▸ rfl)⟩
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have run (c : Prep.Ask J.E (J.ρ h)) (nd : ∀ rid z named gives, c ≠ .draw rid z named gives) (s' v') (g : Grows s s')
      (e : s'.count = s.count) : Leaves (fun y : (c.Ans × Prep.State J.E (J.ρ h)) × J.Table × (J.E.Dg → Option (J.Offer h)) =>
        Grows s y.1.2.1 ∧ y.1.2.1.count = s.count)
      ((Prep.preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c (s', v')).serve (answers back ends) (T, o)) :=
    leaves_serve_result (P := fun y : c.Ans × Prep.State J.E (J.ρ h) => Grows s y.2.1 ∧ y.2.1.count = s.count)
      (leaves_mono (preparing_grows _ _ _ _ _ c v' nd) fun _ q => ⟨g.trans q.1, q.2.trans e⟩) _ _
  refine leaves_mono (P := fun y => Grows s y.2.state.1 ∧ y.2.state.1.count = s.count) ?_ fun _ q => ⟨q.1, fun _ => q.2⟩
  cases c with
  | draw rid z named gives =>
    simp only [base]
    split
    · split_ifs
      · exact leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => ⟨.refl s, rfl⟩) _)) _)
      · exact ⟨.refl s, rfl⟩
    · exact ⟨.refl s, rfl⟩
  | spoil rid =>
    simp only [base]
    split
    · rename_i B _ _ e _
      split_ifs
      · exact leaves_seq.2 (leaves_all (fun y => leaves_map.2
          (run (.spoil rid) (fun _ _ _ _ => nofun) (s.note rid { B with car := y.2 }) _ (.note e rfl) rfl)) _)
      · exact leaves_map.2 (run (.spoil rid) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
    · exact leaves_map.2 (run (.spoil rid) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | hash z => exact leaves_map.2 (run (.hash z) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | fix k => exact leaves_map.2 (run (.fix k) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | points => exact leaves_map.2 (run (.points) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | go i n => exact leaves_map.2 (run (.go i n) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | look => exact leaves_map.2 (run (.look) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | take i n => exact leaves_map.2 (run (.take i n) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
  | judge i n y => exact leaves_map.2 (run (.judge i n y) (fun _ _ _ _ => nofun) s v (.refl s) rfl)
end Base

/-- Only a call for a salt draws one. -/
theorem layers_only (c : J.E.Call) (n : ∀ i, c ≠ .draw i) (w : J.Inner h) : Only (fun x => ∀ i, x ≠ .inl (.draw i)) (layers c w) := by
  have act {α : Type} (p : J.E.Acts α) : Only (fun x : J.E.Both => ∀ i, x ≠ .inl (.draw i)) (acts p) :=
    only_via (g := fun c => call (R := SeedEngine.Setting.Both.Ans J.E) (Sum.inr c)) (fun _ => only_call fun _ => nofun) p
  refine only_serve (S := fun x : J.E.Both => ∀ i, x ≠ .inl (.draw i)) (fun x s q => ?_) ?_ _
  · rcases x with x | x
    · exact only_map (only_call fun i e => q i (congrArg Sum.inl (Sum.inl.inj e)))
    · exact only_via (fun _ => only_call fun _ => nofun) _
  · cases c with
    | draw i => exact (n i rfl).elim
    | fix | aside | verdict => exact act _
    | hash | store | result | peek => exact only_map (only_call fun _ => nofun)
    | join | reply => exact only_seq (only_call fun _ => nofun) fun _ => act _
    | start =>
      refine only_seq (only_call fun _ => nofun) fun a => ?_
      rcases a with _ | ⟨rid, n⟩
      exacts [trivial, only_map (act _)]

variable (w : J.Inner h × Flags J)
/-- The state of the functionality. -/
abbrev func : J.E.Func := w.1.desk.state.1

theorem marked_leaves {ends want c} {d : J.Desk h × Flags J} {P : Two (User.Ans J.E) Prep.Ask.Ans c × J.Desk h → Prop}
    (p : Leaves P (base (truth J h) ends want c d.1)) : Leaves (fun y => P (y.1, y.2.1)) (marked ends want c d) := leaves_map.2 p
theorem served_grows {α : Type} {ends want} (p : Prog _ (Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) α) (d : J.Desk h × Flags J) :
    Leaves (fun y => Grows d.1.state.1 y.2.1.state.1) (p.serve (marked ends want) d) :=
  leaves_serve (I := fun d' : J.Desk h × Flags J => Grows d.1.state.1 d'.1.state.1) (fun x d' _ g => leaves_mono
    (marked_leaves (base_grows _ ends want d'.1 x)) fun _ q => g.trans q.1) (only_true p) (.refl _)
/-- Each call keeps first passes, their digests apart, and the numbers and names of runs. -/
theorem watch_grows (c : J.E.Call) : Leaves (fun y => Grows (func w) (func y.2)) (watch c w) :=
  leaves_map.2 (served_grows _ (w.1.desk, w.2))
theorem watch_count (c : J.E.Call) (n : ∀ i, c ≠ .draw i) : Leaves (fun y => (func y.2).count = (func w).count) (watch c w) :=
  leaves_map.2 (leaves_serve (I := fun d : J.Desk h × Flags J => d.1.state.1.count = (func w).count) (fun x d q g => leaves_mono
    (marked_leaves (base_grows _ _ _ d.1 x)) fun _ p => (p.2 q).trans g) (layers_only c n w.1) rfl)
theorem watch_draw (i : J.E.H) : Leaves (fun y => (func y.2).count =
    if y.1.isSome then update (func w).count i ((func w).count i + 1) else (func w).count) (watch (.draw i) w) := by
  simp only [watch, layers, SeedEngine.Setting.frontBy, front, serve_map, serve_call, leaves_map]
  exact leaves_mono (marked_leaves (base_user _ _ _ _ _ (user_draw J.X))) fun _ q => q.2
theorem watch_result (i : J.E.H) (n : ℕ) :
    Leaves (fun y => ∀ out, y.1 = some out → (func w).stand i n = .passed out) (watch (.result i n) w) := by
  simp only [watch, layers, SeedEngine.Setting.frontBy, front, serve_map, serve_call, leaves_map]
  have u : Leaves (fun y : Option J.E.Result × J.E.Func => ∀ out, y.1 = some out → (func w).stand i n = .passed out)
      (SeedEngine.Setting.user J.X (.result i n) (func w)) := fun out e => by
    dsimp only at e
    split at e
    · rename_i q; rw [q, Option.some.inj e]
    · cases e
  exact leaves_mono (marked_leaves (base_user _ _ _ _ (.result i n) u)) fun _ q => q
theorem watch_start (i : J.E.H) (x : J.E.Name) (priv : J.E.Priv) : Leaves (fun y => ∀ rid m, y.1 = some (rid, m) →
    Owns (func y.2) i ((func w).count i) rid) (watch (.start i x priv) w) := by
  simp only [watch, layers, SeedEngine.Setting.frontBy, front, serve_seq, serve_call, leaves_map, bind_map_left, leaves_seq]
  refine leaves_mono (marked_leaves (base_user _ _ _ _ _ (user_start J.X x priv))) fun y q => ?_
  obtain ⟨_ | ⟨rid, n⟩, d⟩ := y
  · exact fun _ _ e => nomatch e
  · simp only [serve_map, leaves_map]
    refine leaves_mono (served_grows _ d) fun z g rid' m e => ?_
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    exact g.owns _ _ _ (q.2.2 _ _ rfl)
theorem first_apart : Apart (func (first J h)) :=
  ⟨fun _ _ ⟨_, e, _⟩ => (by cases e), fun _ _ _ _ ⟨_, e, _⟩ => by cases e⟩
theorem watched_leaves {c : J.E.Call} {P : Call.Ans J.E c × J.Inner h × Flags J → Prop} (p : Leaves P (watch c w)) :
    ∀ r ∈ ((watched J h).answer c w).support, P r := leaves_closed p
end ExactSeeds.SlotBatch.Joined.Proof.Label

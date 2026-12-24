import ExactSeeds.SlotBatch.Proof.Joined.RelRules
/-! # Single calls in the two games -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Ending
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (front parties memory)
open SeedEngine.Setting (Call)
open LowerBounds.Exact (law)
open Protocol (Local)

/-- A coupling may use what holds on the support of its first side. -/
theorem coupled_support {α β : Type} {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β} {k ε : ENNReal} (c : Coupled Rel k ε p p')
    (hs : ∀ a ∈ p.support, ∀ b, Rel a b → Rel' a b) : Coupled Rel' k ε p p' := by
  intro F F' h1 hF
  have e : mean p F = mean p fun a => if a ∈ p.support then F a else 0 :=
    le_antisymm (mean_mono p fun a ha => by simp only [ha, if_true, le_refl]) (mean_mono p fun a ha => by simp only [ha, if_true, le_refl])
  rw [e]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => ?_
  split_ifs with ha
  exacts [hF a b (hs a ha b r), bot_le]
/-- The second step of a coupling with no loss. -/
theorem coupled_then {α β α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β}
    {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel 1 0 p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
/-- A relation that holds on the support of the first side, whatever the second gives. -/
theorem coupled_left {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (hs : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' :=
  coupled_support (Rel := fun _ _ => True) (Coupled.of_forall p fun _ _ _ => trivial) fun a ha b _ => hs a ha b

section Keeps
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → σ → PMF (V z × σ)) (ν : (z : Z') → PMF (V' z))
theorem under_keeps_left (z : Z) (T : (z : Z') → Option (V' z)) (w : σ) :
    under g (keeps ν) (.inl z) (T, w) = (g z w).map fun r => (r.1, T, r.2) := by
  show PMF.map _ (lawWith g ((fun x => (x, T)) <$> call z) w) = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The answer of a private oracle, with its new table. -/
def kept' (z : Z') (T : (z : Z') → Option (V' z)) : PMF (V' z × ((z : Z') → Option (V' z))) :=
  match T z with
  | some v => .pure (v, T)
  | none => (ν z).map fun v => (v, update T z (some v))
theorem under_keeps_right (z : Z') (T : (z : Z') → Option (V' z)) (w : σ) :
    under g (keeps ν) (.inr z) (T, w) = (kept' ν z T).map fun r => (r.1, r.2, w) := by
  show PMF.map _ (lawWith g (keeps ν (.inr z) T) w) = _
  unfold keeps kept'
  cases hT : T z with
  | some v => simp only [hT, lawWith_pure, PMF.pure_map]
  | none => simp only [hT, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
end Keeps

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
variable (J h) in
/-- What answers the calls of honest code. -/
def lower : (x : J.E.Call ⊕ G.Hash) → Tape G × J.Inner h × Flags J →
    PMF (Two (Call.Ans J.E) Engine.Hash.Ans x × Tape G × J.Inner h × Flags J) :=
  under (fun c w => law (watch c w)) (keeps G.uniform)

theorem lower_engine (c : J.E.Call) (T : Tape G) (w : J.Inner h × Flags J) :
    lawWith (lower J h) (engine c) (T, w) = (law (watch c w)).map fun r => (r.1, T, r.2) := by
  rw [engine, lawWith_call]
  exact under_keeps_left _ G.uniform c T w

theorem law_leaves {α : Type} {p : Prog Empty (fun _ => Unit) α} {P : α → Prop} (hp : Leaves P p) :
    ∀ a ∈ (LowerBounds.Exact.law p).support, P a := by
  intro a ha
  simp only [LowerBounds.Exact.law, Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
  obtain ⟨s, -, r, hr, rfl⟩ := ha
  exact lawWith_leaves hp s r hr

/-- A call for a result shows what the run holds. -/
theorem watch_result (j : J.E.H) (n : ℕ) (w : J.Inner h × Flags J) : ∀ r ∈ (law (watch (.result j n) w)).support,
    ∀ o, r.1 = some o ↔ w.1.desk.state.1.stand j n = .passed o := by
  obtain ⟨⟨sim, pages, ⟨s, v⟩, T, o, wt⟩, φ⟩ := w
  refine law_leaves ?_
  simp only [watch, layers, SeedEngine.Setting.frontBy, SeedEngine.Setting.front, serve_map, serve_call, marked, base, SeedEngine.Setting.user]
  intro o
  dsimp only
  cases s.stand j n <;> simp
/-- A call for a salt raises the count of its party if it gives one. -/
theorem watch_draw (j : J.E.H) (w : J.Inner h × Flags J) : ∀ r ∈ (law (watch (.draw j) w)).support,
    r.2.1.desk.state.1.count = if r.1 = none then w.1.desk.state.1.count
      else update w.1.desk.state.1.count j (w.1.desk.state.1.count j + 1) := by
  obtain ⟨⟨sim, pages, ⟨s, v⟩, T, o, wt⟩, φ⟩ := w
  refine law_leaves ?_
  simp only [watch, layers, SeedEngine.Setting.frontBy, SeedEngine.Setting.front, serve_map, serve_call, marked, base, SeedEngine.Setting.user]
  split_ifs
  · intro b; rfl
  · rfl
/-- The call that names the known streams reads no values. -/
theorem simulate_fix {Q : Type} {R : Q → Type} (b b' : J.Back h Q R) (t) (w : J.Inner h) :
    simulate b (.fix t) w = simulate b' (.fix t) w := rfl
end One
end ExactSeeds.SlotBatch.Joined.Proof.Ending

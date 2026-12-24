import ExactSeeds.Robust.Proof.Join.RelRules
import ExactSeeds.SlotBatch.Proof.Joined.BatchStep
/-! # Single calls in the two games -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
variable (J h) in
/-- What answers the calls of code that does not read the streams of batches. -/
def lower : (x : J.extra.Call ⊕ G.Hash ⊕ J.Hash) → Tapes J × J.Inner' h × Flags J →
    PMF (Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans) x × Tapes J × J.Inner' h × Flags J) :=
  under (fun c w => law (watch c w)) (keeps J.laws)
variable (J h) in
/-- What answers the calls of honest code. -/
def lowest (x : J.Inner) (u : Tapes J × J.Inner' h × Flags J) : PMF (J.Told x × Tapes J × J.Inner' h × Flags J) :=
  lawWith (lower J h) (blind x) u

theorem lower_via {α : Type} (p : J.Code α) (u : Tapes J × J.Inner' h × Flags J) :
    lawWith (lower J h) (p.via blind) u = lawWith (lowest J h) p u := lawWith_via _ _ _
theorem lowest_engine (c : J.extra.Call) (T : Tapes J) (w : J.Inner' h × Flags J) :
    lawWith (lowest J h) (engine c) (T, w) = (law (watch c w)).map fun r => (r.1, T, r.2) := by
  rw [engine, lawWith_call, lowest, blind, lawWith_call]
  exact under_keeps_left _ J.laws c T w
theorem lowest_hash (z : G.Hash ⊕ J.Hash) (T : Tapes J) (w : J.Inner' h × Flags J) :
    lowest J h (.inr z) (T, w) = (kept' J.laws z T).map fun r => (r.1, r.2, w) := by
  rw [lowest, blind, lawWith_call]
  exact under_keeps_right _ J.laws z T w

theorem update_away {α : Type} {β : α → Type} {i : DecidableEq α} {f : (x : α) → β x} {x y : α} {v : β x} (c : y ≠ x) :
    @update α β i f x v y = f y := update_of_ne c ..
/-- A call of the oracle of runs changes its own table. -/
theorem kept_runs (z : G.Hash) (T : Tapes J) : Coupled (fun r r' => r'.1 = r.1 ∧ (r'.2 = fun y => r.2 (.inl y)) ∧
    (fun y => r.2 (.inr y)) = fun y => T (.inr y)) 1 0 (kept' J.laws (.inl z) T) (kept' G.uniform z fun y => T (.inl y)) := by
  unfold kept'
  cases e : T (.inl z) with
  | some v => simp only [e]; exact Coupled.pure ⟨rfl, rfl, rfl⟩
  | none =>
    simp only [e]
    refine ((Coupled.refl (G.uniform z)).mono (fun v v' q => ?_) le_rfl le_rfl).map
    subst q
    refine ⟨rfl, funext fun y => ?_, funext fun y => by dsimp only; exact update_away nofun⟩
    by_cases c : y = z
    · subst c; simp only [update_self]
    · dsimp only; rw [update_away c, update_away (by simpa using c)]
/-- A call of the oracle of accounts changes its own table. -/
theorem kept_accounts (z : J.Hash) (T : Tapes J) : Coupled (fun r r' => r'.1 = r.1 ∧ (r'.2 = fun y => r.2 (.inr y)) ∧
    (fun y => r.2 (.inl y)) = fun y => T (.inl y)) 1 0 (kept' J.laws (.inr z) T) (kept' J.uniform z fun y => T (.inr y)) := by
  unfold kept'
  cases e : T (.inr z) with
  | some v => simp only [e]; exact Coupled.pure ⟨rfl, rfl, rfl⟩
  | none =>
    simp only [e]
    refine ((Coupled.refl (J.uniform z)).mono (fun v v' q => ?_) le_rfl le_rfl).map
    subst q
    refine ⟨rfl, funext fun y => ?_, funext fun y => by dsimp only; exact update_away nofun⟩
    by_cases c : y = z
    · subst c; simp only [update_self]
    · dsimp only; rw [update_away c, update_away (by simpa using c)]

/-- A call for a result shows what the run holds. -/
theorem watch_result (j : J.E.H) (n : ℕ) (w : J.Inner' h × Flags J) : ∀ r ∈ (law (watch (.inr (.result j n)) w)).support,
    ∀ out, r.1 = .result out → ∀ o, out = some o ↔ w.1.desk.state.1.stand j n = .passed o := by
  obtain ⟨⟨sim, pages, ⟨⟨s, v⟩, T, o, wt⟩, tape⟩, φ⟩ := w
  refine law_leaves ?_
  simp only [watch, layers, Extra.front, Extra.simulator, serve_map, serve_call, marked, base, SeedEngine.Setting.user]
  intro out e o
  cases e
  dsimp only
  cases s.stand j n <;> simp
/-- A call for a salt raises the count of its party if it gives one. -/
theorem watch_draw (j : J.E.H) (w : J.Inner' h × Flags J) : ∀ r ∈ (law (watch (.inr (.draw j)) w)).support, ∃ g, r.1 = .salt g ∧
    r.2.1.desk.state.1.count = if g = none then w.1.desk.state.1.count
      else update w.1.desk.state.1.count j (w.1.desk.state.1.count j + 1) := by
  obtain ⟨⟨sim, pages, ⟨⟨s, v⟩, T, o, wt⟩, tape⟩, φ⟩ := w
  refine law_leaves ?_
  simp only [watch, layers, Extra.front, Extra.simulator, serve_map, serve_call, marked, base, SeedEngine.Setting.user]
  split_ifs
  · intro b; exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
/-- A program that makes no call leaves the state of its host as it is. -/
theorem silent_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α}
    (hp : p.Calls (fun _ => true) 0) (d : σ) : Leaves (fun r => r.2 = d) (p.serve g d) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact absurd hp.1 (by simp)
theorem leaves_seq {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ y, P y → Leaves P' (f y)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_all {Q α : Type} {R : Q → Type} {P : α → Prop} (p : Prog Q R α) (hP : ∀ y, P y) : Leaves P p := by
  induction p with
  | ret a => exact hP a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem silent_via {Q Q' Z σ α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ))
    (f : (z : Z) → Prog Q R (V z)) (hf : ∀ z d, ((f z).serve g d).Calls (fun _ => true) 0) (p : Prog Z V α) (d : σ) :
    ((p.via f).serve g d).Calls (fun _ => true) 0 := by
  induction p using Prog.induction_do generalizing d with
  | hp a => trivial
  | hs _ p k ih => exact fun b => ih b d
  | hc x k ih =>
    rw [via_bind, via_call, serve_seq]
    exact Prog.Calls.bind (hf x d) fun r => ih _ _
/-- A party that does not become ready leaves the preparation as it is. -/
theorem watch_ready (j : J.E.H) (n : ℕ) (y) (w : J.Inner' h × Flags J) : ∀ r ∈ (law (watch (.inr (.ready j n y)) w)).support,
    r.1 = .done ∨ r.2.1.desk = w.1.desk := by
  obtain ⟨⟨⟨m, sim⟩, pages, d, tape⟩, φ⟩ := w
  refine law_leaves ?_
  simp only [watch, layers, Extra.front]
  cases m.runs j n with
  | none => exact .inr rfl
  | some u =>
    simp only [Option.elim]
    split_ifs
    · simp only [serve_seq, map_bind, Extra.latches, serve_map]
      refine leaves_seq (P := fun r => r.2 = (d, φ)) ?_ fun r e => ?_
      · refine ExactSeeds.Proof.leaves_map (silent_serve _ (silent_via _ _ (fun z x => ?_) _ _) _) fun _ e => e
        simp only [serve_call, keeps]
        split
        exacts [trivial, fun _ => trivial]
      · split_ifs
        · simp only [serve_map, Functor.map_map]
          exact ExactSeeds.Proof.leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => .inl rfl
        · exact .inr (congrArg Prod.fst e)
    · exact .inr rfl
/-- The call that names the known streams reads no values. -/
theorem simulate_fix {Q : Type} {R : Q → Type} (b b' : J.Back h Q R) (t t') (w : J.Inner' h) :
    simulate b (.inr (.fix t t')) w = simulate b' (.inr (.fix t t')) w := rfl
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

/-- The honest parties, as the left game runs them. -/
abbrev honest (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hid : G.Streams) {J : Setup Γ G} (c : J.Calls) (st : J.State) :=
  Setup.host H a s (Classical.arbitrary _) (moved hid) c st
/-- The calls that the simulated accounts pass on. -/
def Passes {J : Setup Γ G} : J.Calls → Prop
  | .inr (.account ..) | .inr (.answer ..) | .inr (.fix ..) => False
  | _ => True
theorem left_eq (c : (J a.2).Calls) (q : Quiet (J a.2)) (u) : left J h H a s hid c (q, u) =
    (lawWith (lower (J a.2) (h a.2)) (quiet H a s (moved hid) c q) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem left_host {c : (J a.2).Calls} (hc : Passes c) (q : Quiet (J a.2)) (u) : left J h H a s hid c (q, u) =
    (lawWith (lowest (J a.2) (h a.2)) (honest H a s hid c q.st) u).map fun r => (r.1.1, { q with st := r.1.2 }, r.2) := by
  have e : quiet H a s (moved hid) c q = (fun y => (y.1, { q with st := y.2 })) <$> (honest H a s hid c q.st).via blind := by
    rcases c with c | c
    · rfl
    · cases c <;> first | exact hc.elim | rfl
  rw [left_eq, e, lawWith_map, lower_via, PMF.map_comp]
  rfl
theorem left_pure {c : (J a.2).Calls} (hc : Passes c) {q : Quiet (J a.2)} {o st'} (e : honest H a s hid c q.st = pure (o, st')) (u) :
    left J h H a s hid c (q, u) = .pure (o, { q with st := st' }, u) := by
  rw [left_host hc, e, lawWith_pure, PMF.pure_map]
theorem right_eq (c : (J a.2).Calls) (k : Clerk J h a.2) (z) : right J h H E cap a s hid c (k, z) =
    (lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) c k) z).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem right_pure {c k o k'} (e : clerk (.plain H E) (a, image a.2 s) c k = pure (o, k')) (z) :
    right J h H E cap a s hid c (k, z) = .pure (o, k', z) := by
  rw [right_eq, e, lawWith_pure, PMF.pure_map]

theorem has_known {u : Left J h a} {v : Right J h a} (r : Rel H s u v) (i : G.H) (hb : (u.1.st.party i).books ≠ []) :
    u.1.st.known ≠ none := by
  obtain ⟨B, l, e⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨-, ⟨R, eR, -⟩, -⟩ := (r.party i).record 0 B (by rw [e]; rfl)
  have := r.desks.known.2.1 (r.tidy.named _ R eR).2.2.1
  rw [r.known.1] at this
  exact fun z => this (by rw [z]; rfl)
theorem no_books {u : Left J h a} {v : Right J h a} (r : Rel H s u v) : ∀ i ∈ G.corrupt, (u.1.st.party i).books = [] := fun i hi => by
  by_contra hb
  obtain ⟨B, l, e⟩ := List.exists_cons_of_ne_nil hb
  exact ((r.party i).record 0 B (by rw [e]; rfl)).1 hi
/-- Signed messages and given pairs stay so along a step of the parties. -/
theorem marks_keep (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) {u : Left J h a} {v : Right J h a} (r : Rel H s u v) {st'}
    (g : Grows u.1.st st') : (∀ m, u.1.st.Signed m → st'.Signed m) ∧ ∀ m σ, u.1.st.Given H a s m σ → st'.Given H a s m σ :=
  (ms Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) f f' _ _ g).2 fun j => ⟨(r.party j).usable, r.closed j, has_known r j⟩
/-- The memories stay usable along a call of the parties. -/
theorem usable_keep (us : UsableStays) (f : (J a.2).Fits a.2) (f' : G.Fits) {u : Left J h a} {v : Right J h a} (r : Rel H s u v)
    (c : (J a.2).Calls) : Leaves (fun y => ∀ i, Usable (y.2.party i)) (honest H a s hid c u.1.st) :=
  us Γ G (J a.2) H a s _ (moved hid) a.2 c u.1.st f f' (fun i => ⟨(r.party i).usable, _, _, (r.party i).minds⟩) (no_books r)
end ExactSeeds.Robust.Join.Proof.Batching

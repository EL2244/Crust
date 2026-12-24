import Ml87.Glaze.Centred.Proof.Plants.OrderedSteps
-- A copy of `Glaze.Centred.Proof.Plants.Ordered` at the constants of ML-DSA-87.
/-! # While the state is sound, calls come in order -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
variable {L : Lists Γ} {g : Top π D test} {s : State π D R R₀} {m : Mach π D R} {i : Party Γ.ρ} {run : ℕ} {f : Folder}

/-- The runs of the caller, and those beside one run. -/
def Live (g : Top π D test) (l : Party Γ.ρ) (r : Run π Γ.ρ) : Prop := ∃ run, (g.2 l).1 run = some r
def Others (g : Top π D test) (i : Party Γ.ρ) (run : ℕ) (l : Party Γ.ρ) (r : Run π Γ.ρ) : Prop := ∃ run', (l, run') ≠ (i, run) ∧ (g.2 l).1 run' = some r
def Apart (g : Top π D test) : Prop := ∀ l run run' r r', (g.2 l).1 run = some r → (g.2 l).1 run' = some r' → r.cm = r'.cm → run = run'
variable (C) in
def Good (g : Top π D test) (s : State π D R R₀) : Prop := (∃ L, Mid C L g (Live g) s) ∧ Apart g
/-- The state of the caller after a step. -/
abbrev next (g : Top π D test) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (y : Said₅ π Γ × Option (Run π Γ.ρ) × Folder)
    (notes : List (Note (types₅ Γ))) : Top π D test :=
  (g.1.add (.step i run x y.1 notes), update g.2 i (update (g.2 i).1 run y.2.1, y.2.2))
theorem good_next (a : Apart g) {x y notes} (h : Neat C 5 s ∧ Sound C s ∧ Base C s.1 s.2.1.2 ∧ Rest C L (Others g i run) s.1 s.2.1.2)
    (own : ∀ r ∈ y.2.1, Held L s.1 i r ∧ ∀ r', Others g i run i r' → r'.cm ≠ r.cm) (tie : Tie (next g i run x y notes) s.1) : Good C (next g i run x y notes) s := by
  have at' (l run' r) (e : ((next g i run x y notes).2 l).1 run' = some r) : (l, run') = (i, run) ∧ y.2.1 = some r ∨ (l, run') ≠ (i, run) ∧ (g.2 l).1 run' = some r := by
    by_cases c : l = i
    · subst c; by_cases c : run' = run <;> simp_all
    · simp_all
  refine ⟨⟨L, h.1, h.2.1, h.2.2.1, ⟨fun l r ⟨run', e⟩ => ?_, h.2.2.2.signed, h.2.2.2.echo⟩, tie⟩, fun l r₁ r₂ x₁ x₂ e₁ e₂ e => ?_⟩
  · obtain ⟨c, d⟩ | d := at' _ _ _ e
    exacts [by cases c; exact (own r d).1, h.2.2.2.live l r ⟨_, d⟩]
  · obtain ⟨c₁, d₁⟩ | d₁ := at' _ _ _ e₁ <;> obtain ⟨c₂, d₂⟩ | d₂ := at' _ _ _ e₂
    · cases c₁; cases c₂; rfl
    · cases c₁; exact ((own _ d₁).2 _ ⟨_, d₂⟩ e.symm).elim
    · cases c₂; exact ((own _ d₂).2 _ ⟨_, d₁⟩ e).elim
    · exact a l _ _ _ _ d₁.2 d₂.2 e
theorem started_add {w : Log (scheme₅ π D test)} {e l t} (h : w.Started l run t) : (w.add e).Started l run t := let ⟨o, k, h⟩ := h; ⟨o, k, List.mem_cons_of_mem _ h⟩
theorem loaded_next {x y notes} (h : Tie g m) {m' : Mach π D R} (e : ∀ kid, kid ∈ y.2.2.loaded ↔ (i, kid) ∈ m'.loaded) (e' : ∀ l ≠ i, ∀ kid, (l, kid) ∈ m'.loaded ↔ (l, kid) ∈ m.loaded)
    (l kid) : kid ∈ ((next g i run x y notes).2 l).2.loaded ↔ (l, kid) ∈ m'.loaded := by
  by_cases c : l = i
  · subst c; simpa using e kid
  · simpa [c, e' l c] using h.loaded l kid
theorem tie_quiet {x y notes} (h : Tie g m) {m' : Mach π D R} (e : ∀ kid, kid ∈ y.2.2.loaded ↔ (i, kid) ∈ m'.loaded) (e' : ∀ l ≠ i, ∀ kid, (l, kid) ∈ m'.loaded ↔ (l, kid) ∈ m.loaded)
    (logs : m'.logs = m.logs) (q : ∀ o, y.1 ≠ .inner o) : Tie (next g i run x y notes) m' := by
  refine ⟨loaded_next h e e', fun kid => ?_⟩
  have : Generated.under kid (next g i run x y notes).1 = Generated.under kid g.1 := by
    obtain ⟨y, _⟩ := y
    rcases x with x | x
    · rfl
    · cases x <;> first | rfl | (cases y <;> first | rfl | exact (q _ rfl).elim)
  rw [this, show m'.log kid = m.log kid by rw [Mach.log, logs]; rfl]
  exact ⟨(h.logs kid).1, (h.logs kid).2.1, fun l run t a => let ⟨y, b, c⟩ := (h.logs kid).2.2 l run t a; ⟨y, started_add b, c⟩⟩
theorem tie_inner {x kid o r notes} {y : Command (types Γ) ⊕ In₇ Γ} (h : Tie g m) {m' : Mach π D R} (e : m'.loaded = m.loaded)
    (logs : m'.logs = update m.logs kid (.step i run y o [] :: m.logs kid))
    (k : (∃ q, x = .inl (.sign q) ∧ y = .inl (.sign (plainRequest q))) ∨ ∃ q, x = .inr (.session kid q) ∧ y = .inr q) :
    Tie (next g i run x (.inner o, r, (g.2 i).2) notes) m' := by
  refine ⟨loaded_next h (fun k => e ▸ h.loaded i k) fun _ _ _ => by rw [e], fun kid' => ?_⟩
  obtain ⟨a, b, c⟩ := h.logs kid'
  have old (l run' t) (st : (m.log kid').Started l run' t) : ∃ q, (next g i run x (.inner o, r, (g.2 i).2) notes).1.Started l run' (.sign q) ∧ t = .sign (plainRequest q) :=
    let ⟨q, b, c⟩ := c l run' t st; ⟨q, started_add b, c⟩
  by_cases same : kid' = kid
  swap
  · rw [show m'.log kid' = m.log kid' by rw [Mach.log, logs, update_of_ne same]; rfl]
    obtain ⟨q, rfl, -⟩ | ⟨q, rfl, -⟩ := k
    · exact ⟨a, b, old⟩
    · rw [show Generated.under kid' (next g i run (.inr (.session kid q)) (.inner o, r, (g.2 i).2) notes).1 = Generated.under kid' g.1 by
        simp [Generated.under, Log.add, Ne.symm same]]
      exact ⟨a, b, old⟩
  subst same
  rw [show m'.log kid' = (m.log kid').add (.step i run y o []) by rw [Mach.log, logs, update_self]; rfl]
  obtain ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ := k
  · refine ⟨a, b, fun l run' t ⟨o', k, st⟩ => ?_⟩
    obtain st | st := List.mem_cons.1 st
    · cases st; exact ⟨q, ⟨_, _, List.mem_cons_self ..⟩, rfl⟩
    · exact old l run' t ⟨o', k, st⟩
  · rw [show Generated.under kid' (next g i run (.inr (.session kid' q)) (.inner o, r, (g.2 i).2) notes).1 = (Generated.under kid' g.1).add (.step i run (.inr q) o []) by
      simp [Generated.under, Log.add]]
    refine ⟨?_, ?_, fun l run' t ⟨o', k, st⟩ => old l run' t ⟨o', k, (List.mem_cons.1 st).resolve_left (by simp)⟩⟩
    · simp only [requests, Log.add, List.filterMap_cons] at a ⊢; rw [a]
    · simp only [Named.answers, Log.add, List.filterMap_cons] at b ⊢; rw [b]
theorem allows_congr {w w' : Log (scheme₇ D)} (a : requests w = requests w') (b : Named.answers w = Named.answers w') {y}
    (h : (model₇ D n.Qa n.Qs Qr).allows w i run (.inr y)) : (model₇ D n.Qa n.Qs Qr).allows w' i run (.inr y) := by
  rcases y with _ | _ | ⟨y, _⟩
  · trivial
  · simpa only [model₇, a] using h
  · cases y <;> first | trivial | simpa only [model₇, b] using h

theorem acts_lead (h : Good C g s) (hi : i ∉ C) {x : Command (types₅ Γ) ⊕ In₅ π Γ} (al : (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).allows g.1 i run x) (st : x.isLeft → ∀ t, ¬ g.1.Started i run t) :
    Acts test C U n Qr z u X i run (lead i x ((g.2 i).1 run) (g.2 i).2) s fun y s' => ∀ notes, Good C (next g i run x y notes) s' := by
  obtain ⟨⟨L, h⟩, a⟩ := h
  have own (r) (e : (g.2 i).1 run = some r) : Held L s.1 i r ∧ ∀ r', Others g i run i r' → r'.cm ≠ r.cm :=
    ⟨h.rest.live i r ⟨_, e⟩, fun r' ⟨run', c, e'⟩ d => c (by rw [a i _ _ _ _ e' e d])⟩
  replace h : Mid C L g (Others g i run) s := ⟨h.neat, h.sound, h.base, ⟨fun l r ⟨_, _, e⟩ => h.rest.live l r ⟨_, e⟩, h.rest.signed, h.rest.echo⟩, h.tie⟩
  refine (acts (ok_describe h hi)).seq fun keys s₁ ⟨h₁, k₁, _⟩ => ?_
  replace own (r) (e : (g.2 i).1 run = some r) : Held L s₁.1 i r ∧ _ := ⟨(own r e).1.calm k₁.1.toCalm, (own r e).2⟩
  have quiet {L} {s : State π D R R₀} {x y} (h : Mid C L g (Others g i run) s) (o : ∀ r ∈ y.2.1, Held L s.1 i r ∧ ∀ r', Others g i run i r' → r'.cm ≠ r.cm) (e : y.2.2.loaded = (g.2 i).2.loaded)
      (q : ∀ o, y.1 ≠ .inner o) (notes) : Good C (next g i run x y notes) s :=
    good_next a ⟨h.neat, h.sound, h.base, h.rest⟩ o (tie_quiet h.tie (fun k => e ▸ h.tie.loaded i k) (fun _ _ _ => Iff.rfl) rfl q)
  have same {x} := quiet (x := x) (y := (.quiet, (g.2 i).1 run, (g.2 i).2)) h₁ own rfl (by simp)
  have inner (kid y) (k : (∃ q, x = .inl (.sign q) ∧ y = .inl (.sign (plainRequest q))) ∨ ∃ q, x = .inr (.session kid q) ∧ y = .inr q) :
      Acts test C U n Qr z u X i run (if kid ∈ (g.2 i).2.loaded then (fun o => (Said₅.inner o, (g.2 i).1 run, (g.2 i).2)) <$> act (.session kid y)
        else pure (.quiet, (g.2 i).1 run, (g.2 i).2)) s₁ fun y s' => ∀ notes, Good C (next g i run x y notes) s' := by
    split
    swap; · exact same
    next e =>
    refine .map ((acts (ok_session h₁ ⟨hi, (h₁.tie.loaded ..).1 e, ?_⟩)).mono fun o s' ⟨b, c, d, d'⟩ notes =>
      good_next a b (fun r e => ⟨(own r e).1.calm c, (own r e).2⟩) (tie_inner h₁.tie d d' k))
    obtain ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ := k
    · exact ⟨trivial, fun _ => ⟨fun t c => let ⟨_, c, _⟩ := (h₁.tie.logs kid).2.2 _ _ _ c; st rfl _ c, rfl⟩⟩
    · exact ⟨allows_congr (h₁.tie.logs kid).1 (h₁.tie.logs kid).2.1 al, by simp⟩
  have rounds (y) : Acts test C U n Qr z u X i run (((g.2 i).1 run).elim (pure (.quiet, none, (g.2 i).2)) (forward i · (g.2 i).2 y)) s₁
      fun o s' => ∀ notes, Good C (next g i run x o notes) s' := by
    rcases e : (g.2 i).1 run with _ | r
    · exact quiet h₁ (by simp) rfl (by simp)
    · exact (acts_forward h₁ hi (own r e).1 (own r e).2 y).mono fun o s' ⟨⟨L', b, c⟩, d, q⟩ =>
        quiet b (fun r' e' => ⟨(c r' e').1, (c r' e').2 ▸ (own r e).2⟩) d q
  rcases x with (_ | _ | q | _ | _) | (_ | _ | _ | _ | ⟨kid, sigs⟩ | ⟨kid, q⟩)
  · dsimp only; split
    swap; · exact quiet h₁ (by simp) rfl (by simp)
    refine (acts (ok_toss h₁ hi)).seq fun cm s₂ ⟨h₂, t, c, o⟩ => .map ((acts (ok_deal h₂ hi t _ _)).mono fun _ s₃ ⟨h₃, k₃, _⟩ => quiet h₃ ?_ rfl (by simp))
    rintro _ ⟨⟩
    exact ⟨Held.calm ⟨t, fun _ => o, by simp, by simp, by simp⟩ k₃.1.toCalm, c⟩
  · exact same
  · exact inner _ _ (.inl ⟨q, rfl, rfl⟩)
  · exact same
  · exact same
  · exact rounds _
  · exact rounds _
  · exact rounds _
  · exact rounds _
  · dsimp only
    rcases (g.2 i).2.stored kid with _ | k
    · exact same
    refine (Runs.each (I := fun _ s => Mid C L g (Others g i run) s) (G := fun l (ok : Prop) s => ok → l ∉ C → (l, text kid l) ∈ s.1.signed) (K := Stays) (fun _ _ _ => .trans) .refl
      (fun _ _ _ _ k e => k.1.signed ▸ e) (fun l s h => (acts (ok_verify h hi ..)).mono fun _ _ k => ⟨k.1, k.2.2, k.2.1⟩) h₁).seq fun ok s₂ ⟨h₂, v, k₂⟩ => ?_
    replace own (r) (e : (g.2 i).1 run = some r) : Held L s₂.1 i r ∧ _ := ⟨(own r e).1.calm k₂.1.toCalm, (own r e).2⟩
    split
    swap; · exact quiet h₂ own rfl (by simp)
    next c =>
    refine (acts (ok_load h₂ hi (fun d => c.2 ((h₂.tie.loaded ..).2 d)) fun l => v l (c.1 l))).seq fun _ s' ⟨b, c, d, d'⟩ notes =>
      good_next a b (fun r e => ⟨(own r e).1.calm c, (own r e).2⟩) (tie_quiet h₂.tie (fun k => ?_) (fun l hl k => ?_) d' (by simp))
    · simp [d, h₂.tie.loaded]
    · simp [d, hl]
  · exact inner _ _ (.inr ⟨q, rfl, rfl⟩)
theorem ok_move (x : Move (scheme₅ π D test)) (g : Top π D test) (s : State π D R R₀) (h : Good C g s) :
    Ok test C U n Qr z u X (ruling R₀ test C n Qr x g) s fun r s' => Good C r.2 s' := by
  have idle {β : Type} {A : β → State π D R R₀ → Prop} {L} (a : β) (s') (k : Mid C L g (Live g) s' ∧ A a s') : Good C g s' := ⟨⟨L, k.1⟩, h.2⟩
  obtain ⟨L, k⟩ := h.1
  rcases x with (y | y) | ⟨i, run, x⟩ | _ | ⟨c, x⟩
  · exact .map ((ok_hash k y).mono idle)
  · exact .map ((ok_ora k y).mono idle)
  · simp only [ruling]; split
    · next e => exact (ok_via (acts_lead h e.1 e.2.1 e.2.2)).seq fun y s' k => k _
    · exact h
  · exact h
  · simp only [ruling]; split
    · next e => exact .map ((ok_ask k e x).mono idle)
    · exact h
theorem good_start (hon : ∃ l, l ∉ C) : Good C (⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => none, {})) (start D R z) (test := test) := by
  obtain ⟨l, hl⟩ := hon
  refine ⟨⟨0, neat_start, ?_, ?_, ?_, by simp [start], fun kid => ?_⟩, by simp [Apart]⟩
  · exact ⟨fun y _ _ e => (by cases y <;> cases e), by simp [start], by simp [start], by simp [start], by simp [start]⟩
  · constructor <;> try simp [start]
    exact ⟨l, hl⟩
  · constructor <;> simp [start, Live]
  · have : Generated.under kid (⟨(), C.toList.map .corrupt⟩ : Log (scheme₅ π D test)) = (start D R z).1.log kid := by simp [Generated.under, start, Mach.log]
    rw [this]; exact ⟨rfl, rfl, fun _ _ _ ⟨_, _, e⟩ => by simp [start, Mach.log] at e⟩

end Glaze.Game.Generated.Plants.Order
namespace Glaze.Game.Generated.Plants
open Common Order
theorem ordered : Ordered := fun Γ π D test C U n Qr R R₀ A row lt _ sub _ z u => mean_mono _ fun X _ => by
  have hon : ∃ l, l ∉ C := by
    by_contra c
    have := Finset.card_le_card ((Finset.eq_univ_iff_forall.2 (by simpa using c)).ge.trans sub)
    rw [U.2, Finset.card_univ, Fintype.card_fin] at this; omega
  refine Runs.le (P := fun _ _ => True) ?_ fun _ => ind_le_one _
  refine (Runs.serve ok_move _ (good_start hon)).seq fun ⟨⟨x, sigs, M, σ⟩, g⟩ s ⟨⟨L, h⟩, _⟩ => ?_
  refine (ok_ora h _).seq fun kid s₁ ⟨h₁, _, a⟩ => (ok_ora h₁ _).seq fun B s₂ ⟨h₂, k₂, b⟩ => (ok_certified h₂ _).seq fun ok s₃ ⟨h₃, k₃, c⟩ => ?_
  split
  · next e => exact ok_close h₃ hon (c e.1) ((k₂.trans k₃).2 _ _ a) (k₃.2 _ _ b) e.2.2
  · trivial
end Glaze.Game.Generated.Plants

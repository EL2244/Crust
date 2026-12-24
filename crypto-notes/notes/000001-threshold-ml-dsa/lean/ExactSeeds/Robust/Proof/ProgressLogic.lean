import ExactSeeds.Robust.Proof.ProgressDefs
/-! Progress: rules for paths of programs and of the coordinator. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)

section Paths
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {T : Tab R} {p : Prog Q R α} {a : α} {b : β}
theorem path_pure {a' : α} : Path T (pure a) a' ↔ a' = a := Iff.rfl
theorem path_bind {f : α → Prog Q R β} : Path T (p >>= f) b ↔ ∃ a, Path T p a ∧ Path T (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | draw l k ih =>
    exact ⟨fun ⟨x, h⟩ => let ⟨a, h₁, h₂⟩ := (ih x).1 h; ⟨a, ⟨x, h₁⟩, h₂⟩, fun ⟨a, ⟨x, h₁⟩, h₂⟩ => ⟨x, (ih x).2 ⟨a, h₁, h₂⟩⟩⟩
  | ask z k ih =>
    exact ⟨fun ⟨y, e, h⟩ => let ⟨a, h₁, h₂⟩ := (ih y).1 h; ⟨a, ⟨y, e, h₁⟩, h₂⟩, fun ⟨a, ⟨y, e, h₁⟩, h₂⟩ => ⟨y, e, (ih y).2 ⟨a, h₁, h₂⟩⟩⟩
theorem path_map {f : α → β} : Path T (f <$> p) b ↔ ∃ a, Path T p a ∧ b = f a := path_bind (f := fun a => pure (f a))
theorem path_call {z : Q} {y : R z} : Path T (call z) y ↔ T z = some y :=
  ⟨fun ⟨_, e, h⟩ => (show y = _ from h) ▸ e, fun e => ⟨y, e, rfl⟩⟩
theorem path_sample {l : PMF α} : Path T (sample l) a := ⟨a, rfl⟩
theorem Path.leaves {P : α → Prop} (h : Path T p a) (l : Leaves P p) : P a := by
  induction p with
  | ret a => exact (show _ = a from h) ▸ l
  | draw _ k ih => exact let ⟨x, h⟩ := h; ih x h (l x)
  | ask z k ih => exact let ⟨y, _, h⟩ := h; ih y h (l y)
variable {step : (x : Q) → σ → R x → σ → Prop} {s s' : σ}
theorem rel_bind {f : α → Prog Q R β} : Rel step (p >>= f) s b s' ↔ ∃ a s₁, Rel step p s a s₁ ∧ Rel step (f a) s₁ b s' := by
  induction p generalizing s with
  | ret a => exact ⟨fun h => ⟨a, s, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, e'⟩, h⟩ => e ▸ e' ▸ h⟩
  | draw l k ih =>
    exact ⟨fun ⟨x, h⟩ => let ⟨a, s₁, h₁, h₂⟩ := (ih x).1 h; ⟨a, s₁, ⟨x, h₁⟩, h₂⟩,
      fun ⟨a, s₁, ⟨x, h₁⟩, h₂⟩ => ⟨x, (ih x).2 ⟨a, s₁, h₁, h₂⟩⟩⟩
  | ask z k ih =>
    exact ⟨fun ⟨y, s₀, e, h⟩ => let ⟨a, s₁, h₁, h₂⟩ := (ih y).1 h; ⟨a, s₁, ⟨y, s₀, e, h₁⟩, h₂⟩,
      fun ⟨a, s₁, ⟨y, s₀, e, h₁⟩, h₂⟩ => ⟨y, s₀, e, (ih y).2 ⟨a, s₁, h₁, h₂⟩⟩⟩
end Paths

variable {Y : Scene} {α β : Type} {P : Chair Y α} {w w' w'' : Desk Y} {a : α} {b : β}
theorem runs_pure {a' : α} : Runs (pure a) w a' w' ↔ a' = a ∧ w' = w := Iff.rfl
theorem runs_bind {f : α → Chair Y β} : Runs (P >>= f) w b w' ↔ ∃ a w₁, Runs P w a w₁ ∧ Runs (f a) w₁ b w' := rel_bind
theorem runs_map {f : α → β} : Runs (f <$> P) w b w' ↔ ∃ a, Runs P w a w' ∧ b = f a :=
  (runs_bind (f := fun a => pure (f a))).trans ⟨fun ⟨a, _, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, _, h, e, rfl⟩⟩
theorem runs_hashes {z : Y.G.Hash} {y : z.Ans} : Runs (hashes Y.H Y.E z) w y w' ↔ Y.T z = some y ∧ w' = w :=
  ⟨fun ⟨_, _, ⟨e, e'⟩, h, h'⟩ => ⟨h ▸ e, h'.trans e'⟩, fun ⟨e, e'⟩ => ⟨y, w, ⟨e, rfl⟩, rfl, e'⟩⟩
theorem runs_ask {x y} : Runs (ask Y.H Y.E x) w y w' ↔ Asks x w y w' :=
  ⟨fun ⟨_, _, e, h, h'⟩ => h ▸ h' ▸ e, fun e => ⟨y, w', e, rfl, rfl⟩⟩
theorem runs_cue {q o} : Runs (cue Y.H Y.E q) w o w' ↔ w' = w :=
  ⟨fun ⟨_, _, e, _, h'⟩ => h'.trans e, fun e => ⟨o, w, rfl, rfl, e⟩⟩
theorem runs_tell {x y} : Runs (Engine.tell Y.H Y.E x) w y w' ↔ Asks x w y w' := by
  simp only [Engine.tell, runs_bind, runs_ask, runs_cue, runs_pure]
  exact ⟨fun ⟨_, _, h, _, _, e, e', e''⟩ => e' ▸ e'' ▸ e ▸ h, fun h => ⟨y, w', h, fun _ => y, w', rfl, rfl, rfl⟩⟩

theorem Apart.refl (D) (w : Desk Y) : Apart D w w :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, rfl, rfl⟩
theorem Apart.trans {D} (h : Apart D w w') (h' : Apart D w' w'') : Apart D w w'' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := h.level
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := h'.level
  exact ⟨⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩, h'.batches.trans h.batches,
    h'.count.trans h.count, h'.values.trans h.values, fun l n => (h'.others l n).trans (h.others l n),
    fun l r k => h'.runs l r (h.runs l r k), List.Subset.trans h.given h'.given, List.Subset.trans h.started h'.started, List.Subset.trans h.passed h'.passed,
    h'.drawn.trans h.drawn, h'.plan.trans h.plan⟩
theorem Apart.mono {D D'} (h : Apart D w w') (s : D ⊆ D') : Apart D' w w' := { h with others := fun l n => h.others l fun k => n (s k) }
theorem Apart.held {D} (h : Apart D w w') (j) : w'.held j = w.held j ∧ w'.vals = w.vals ∧ w'.m.store j = w.m.store j := by
  have e : w'.m.streams = w.m.streams := by unfold Mem.streams; rw [h.level.1]
  refine ⟨?_, ?_, ?_⟩
  · unfold Desk.held Acc.held
    rw [h.values, h.level.2.1, e]
  · unfold Desk.vals Setup.vals
    rw [h.values, e]
  · unfold Mem.store
    rw [h.level.2.1, e]
theorem Apart.later {D} (h : Apart D w w') (b) : Later b w w' :=
  ⟨h.given, h.started, h.passed, fun _ _ => by rw [h.values]; exact ⟨rfl, rfl, rfl⟩⟩
theorem Later.trans {b b'} (h : Later b w w') (h' : Later b' w' w'') (l : b ≤ b') : Later b w w'' :=
  ⟨List.Subset.trans h.given h'.given, List.Subset.trans h.started h'.started, List.Subset.trans h.passed h'.passed, fun x k =>
    let ⟨a₁, a₂, a₃⟩ := h.values x k
    let ⟨b₁, b₂, b₃⟩ := h'.values x (k.trans_le l)
    ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃⟩⟩
/-- A loop over distinct holders, after the holders of `D` have had their turn. -/
theorem runs_along {γ : Type} {f : Y.G.H → Chair Y γ} (I : Finset Y.G.H → Desk Y → Prop) (K : Y.G.H → γ → Desk Y → Prop)
    (step : ∀ D j w y w', j ∉ D → I D w → Runs (f j) w y w' → I (insert j D) w' ∧ K j y w' ∧ ∀ l ∈ D, ∀ y', K l y' w → K l y' w')
    {n : ℕ} (g : Fin n → Y.G.H) (inj : Injective g) {D : Finset Y.G.H} (out : ∀ i, g i ∉ D) {o : Fin n → γ} (start : I D w)
    (h : Runs (each n fun i => f (g i)) w o w') :
    I (D ∪ univ.image g) w' ∧ (∀ i, K (g i) (o i) w') ∧ ∀ l ∈ D, ∀ y', K l y' w → K l y' w' := by
  induction n generalizing D w with
  | zero =>
    obtain ⟨-, rfl⟩ := runs_pure.1 h
    exact ⟨by simpa using start, (·.elim0), fun _ _ _ => id⟩
  | succ n ih =>
    obtain ⟨y, w₁, h₁, h⟩ := runs_bind.1 h
    obtain ⟨v, w₂, h₂, h⟩ := runs_bind.1 h
    obtain ⟨rfl, rfl⟩ := runs_pure.1 h
    obtain ⟨i₁, k₁, s₁⟩ := step D (g 0) w y w₁ (out 0) start h₁
    obtain ⟨i₂, k₂, s₂⟩ := ih (fun i => g i.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) (D := insert (g 0) D)
      (fun i m => (mem_insert.1 m).elim (fun e => Fin.succ_ne_zero i (inj e)) (out _)) i₁ h₂
    refine ⟨?_, Fin.cases (s₂ _ (mem_insert_self ..) _ k₁) k₂, fun l m y' k => s₂ l (mem_insert_of_mem m) y' (s₁ l m y' k)⟩
    convert i₂ using 1
    ext l
    simp only [mem_union, mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ]
    tauto
/-- A loop over the holders, with an invariant on the holders that have had their turn. -/
theorem runs_each {γ : Type} {f : Y.G.H → Chair Y γ} {o : Y.G.H → γ} (I : Finset Y.G.H → Desk Y → Prop) (K : Y.G.H → γ → Desk Y → Prop)
    (step : ∀ D j w y w', j ∉ D → I D w → Runs (f j) w y w' → I (insert j D) w' ∧ K j y w' ∧ ∀ l ∈ D, ∀ y', K l y' w → K l y' w')
    (start : I ∅ w) (h : Runs (each Y.Γ.N f) w o w') : I univ w' ∧ ∀ j, K j (o j) w' := by
  obtain ⟨a, b, -⟩ := runs_along I K step id injective_id (fun _ => notMem_empty _) start h
  exact ⟨by simpa using a, b⟩
/-- One request to each member of a set, with an invariant on the honest members that have answered. -/
theorem runs_toAll {S : Finset Y.G.H} {x o} (I : Finset Y.G.H → Desk Y → Prop) (K : Y.G.H → Y.G.Answer Y.ρ → Desk Y → Prop)
    (step : ∀ D j w y w', D ⊆ S \ Y.X.C → j ∈ S \ Y.X.C → j ∉ D → I D w → Asks (x j) w y w' →
      I (insert j D) w' ∧ K j y w' ∧ ∀ l ∈ D, ∀ y', K l y' w → K l y' w')
    (start : I ∅ w) (h : Runs (toAll Y.H Y.E S x) w o w') :
    I (S \ Y.X.C) w' ∧ (∀ j ∈ S \ Y.X.C, K j (o j) w') ∧ ∀ j ∉ S, j ∉ Y.X.C → o j = .refused := by
  obtain ⟨o₁, w₁, h₁, h₃⟩ := runs_bind.1 h
  obtain ⟨o₂, w₂, h₂, h₄⟩ := runs_bind.1 h₃
  obtain ⟨rfl, e⟩ := runs_pure.1 h₄
  obtain rfl := e.trans (runs_cue.1 h₂)
  obtain ⟨a, b⟩ := runs_each (fun D w => I (D ∩ (S \ Y.X.C)) w) (fun j y w => if j ∈ S \ Y.X.C then K j y w else y = .refused)
    (fun D j w y w' n i r => by
      by_cases m : j ∈ S \ Y.X.C
      · rw [if_pos m] at r
        obtain ⟨a, b, c⟩ := step _ j w y w' inter_subset_right m (fun k => n (mem_inter.1 k).1) i (runs_ask.1 r)
        refine ⟨by rwa [insert_inter_of_mem m], by rwa [if_pos m], fun l k y' => ?_⟩
        split_ifs with q
        exacts [c l (mem_inter.2 ⟨k, q⟩) y', id]
      · rw [if_neg m] at r
        obtain ⟨rfl, rfl⟩ := runs_pure.1 r
        exact ⟨by rwa [insert_inter_of_notMem m], by rw [if_neg m], fun _ _ _ => id⟩)
    (by simpa using start) h₁
  refine ⟨by simpa using a, fun j m => ?_, fun j n c => ?_⟩
  · have := b j
    rw [if_pos m] at this
    simpa only [if_neg (mem_sdiff.1 m).2] using this
  · have := b j
    rw [if_neg fun m => n (mem_sdiff.1 m).1] at this
    simpa only [if_neg c] using this
/-- The same for acts that touch the part of their own party only. The premise on a party may read the first desk. -/
theorem toAll_own {S : Finset Y.G.H} {x o} (I : Desk Y → Prop) (K : Y.G.H → Y.G.Answer Y.ρ → Own Y → Prop)
    (step : ∀ j ∈ S \ Y.X.C, ∀ w₁ y w₂, I w₁ → Apart univ w w₁ → w₁.own j = w.own j → Asks (x j) w₁ y w₂ →
      I w₂ ∧ Apart {j} w₁ w₂ ∧ K j y (w₂.own j))
    (start : I w) (h : Runs (toAll Y.H Y.E S x) w o w') :
    I w' ∧ Apart (S \ Y.X.C) w w' ∧ (∀ j ∈ S \ Y.X.C, K j (o j) (w'.own j)) ∧ ∀ j ∉ S, j ∉ Y.X.C → o j = .refused := by
  obtain ⟨⟨a, b⟩, c⟩ := runs_toAll (fun D w₁ => I w₁ ∧ Apart D w w₁) (fun j y w₁ => K j y (w₁.own j))
    (fun D j w₁ y w₂ _ m n ⟨i, p⟩ r => by
      obtain ⟨a, b, c⟩ := step j m w₁ y w₂ i (p.mono (subset_univ _)) (p.others j n) r
      refine ⟨⟨a, (p.mono (subset_insert ..)).trans (b.mono (by simp))⟩, c, fun l k y' e => ?_⟩
      rwa [b.others l fun q => n (mem_singleton.1 q ▸ k)])
    ⟨start, .refl _ _⟩ h
  exact ⟨a, b, c⟩
end ExactSeeds.Robust.Proof.Progress

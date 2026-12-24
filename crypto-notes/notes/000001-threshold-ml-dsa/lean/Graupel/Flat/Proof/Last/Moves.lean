import Graupel.Flat.Proof.Last.Defs
/-! # The last lock secret: what a step does to the attempts -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type} (C : Caps) (k : Holder) (G : Values)
theorem mem_told {P : α → Prop} (a : (x : Q) → PMF (R x)) {p : Prog Q R α} (hp : Leaves P p) : ∀ r ∈ (told a p).support, P r := by
  induction p with
  | ret b => intro r hr; rw [told, PMF.mem_support_pure_iff] at hr; exact hr ▸ hp
  | draw q c ih => intro r hr; rw [told, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) r hb
  | ask x c ih => intro r hr; rw [told, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) r hb
/-- Two hosts that agree through a map of states while an invariant holds, which fails with a chance that Ψ pays. -/
theorem val_le_proj {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (o : Q → Bool) (π : τ → σ) (Inv : ℕ → τ → Prop) (Ψ : τ → ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1)
    (last : ∀ a t, fin a (π t) = fin' a t)
    (step : ∀ x m t, Inv m t → h x (π t) = (h' x t).map fun r => (r.1, π r.2))
    (keep : ∀ x m t, Inv m t → (o x).toNat ≤ m →
      mean (h' x t) (fun r => ind (¬ Inv (m - (o x).toNat) r.2) + Ψ r.2) ≤ Ψ t)
    (p : Prog Q R α) : ∀ m t, Law.Calls o p m → Inv m t → val h fin p (π t) ≤ val h' fin' p t + Ψ t := by
  induction p with
  | ret a => intro m t _ _; rw [val_ret, val_ret, last]; exact le_self_add
  | draw q c ih =>
    intro m t calls inv
    rw [val_draw, val_draw, Hop.avg_eq_mean, Hop.avg_eq_mean, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b m t (calls b hb) inv
  | ask x c ih =>
    intro m t calls inv
    rw [val_ask, val_ask, step x m t inv, Hop.avg_eq_mean, Hop.avg_eq_mean, mean_map]
    refine le_trans ?_ (add_le_add_right (keep x m t inv calls.1) _)
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases i : Inv (m - (o x).toNat) r.2
    · exact (ih r.1 _ r.2 (calls.2 r.1) i).trans (add_le_add_right le_add_self _)
    · rw [ind_pos i]
      exact (mean_le_one (lawWith h (c r.1) (π r.2)) fun y => one y.1 y.2).trans (le_self_add.trans le_add_self)

/-- The data of an attempt that may still ask for its lock. -/
def live {δ : Type} : Stage δ → Option δ
  | .fixed d | .opened _ d | .told _ d => some d
  | .new | .over => none
/-- No attempt starts, and each attempt keeps its block, position and key. -/
structure Shrinks (t t' : Trials) : Prop where
  blocks : t'.blocks = t.blocks
  used : t'.used = t.used
  data : ∀ τ d', live (t'.stage τ) = some d' → ∃ d, live (t.stage τ) = some d ∧ d'.id = d.id ∧ d'.k = d.k ∧ d'.gk = d.gk
  told : ∀ τ μ d, t'.stage τ = .told μ d → d.report.Formed ∨ t.stage τ = .told μ d
/-- One attempt starts at an unused position. -/
def Starts (t t' : Trials) : Prop := t'.blocks = t.blocks ∧ ∃ τ no b d, t.blocks[no]? = some b ∧ (no, Try.k d) ∉ t.used ∧
  d.id = b.1 ∧ d.gk = gateKey b.2.1 d.k ∧ t'.used = (no, d.k) :: t.used ∧ t'.stage = update t.stage τ (.fixed d)
theorem Shrinks.refl (t : Trials) : Shrinks t t := ⟨rfl, rfl, fun _ d h => ⟨d, h, rfl, rfl, rfl⟩, fun _ _ _ h => .inr h⟩
theorem shrinks_put {t t' : Trials} {τ : Name} {S : Stage Try} (b : t'.blocks = t.blocks) (u : t'.used = t.used)
    (e : t'.stage = update t.stage τ S)
    (data : ∀ d', live S = some d' → ∃ d, live (t.stage τ) = some d ∧ d'.id = d.id ∧ d'.k = d.k ∧ d'.gk = d.gk)
    (told : ∀ μ d, S = .told μ d → d.report.Formed) : Shrinks t t' := by
  refine ⟨b, u, fun τ' d' h => ?_, fun τ' μ d h => ?_⟩ <;> rw [e] at h <;> by_cases c : τ' = τ
  · subst c; rw [update_self] at h; exact data d' h
  · rw [update_of_ne c] at h; exact ⟨d', h, rfl, rfl, rfl⟩
  · subst c; rw [update_self] at h; exact .inl (told μ d h)
  · rw [update_of_ne c] at h; exact .inr h
theorem shrinks_closed (t : Trials) (x : Close) (μ : Bytes) (d : Try) : Shrinks t (closed t x μ d) :=
  shrinks_put (τ := x.τ) (S := .over) rfl rfl rfl (fun _ h => nomatch h) fun _ _ h => nomatch h
theorem leaves_imp {P : α → Prop} {β : Type} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p)
    (hf : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := leaves_bind hp hf
theorem leaves_serve {Z γ ρ : Type} {V : Z → Type} (c : Code R V Named γ ρ Try σ) (pub : PK) (u : Use) (t : Trials) (s : σ)
    (calm : ∀ x, u ≠ .close x)
    (hf : ∀ x b, Leaves (fun r => r.2.id = b.1 ∧ r.2.τ = x.τ ∧ r.2.gk = gateKey b.2.1 x.k) (c.fixes x b s))
    (ho : ∀ d μ W, Leaves (fun r => r.2.1.id = d.id ∧ r.2.1.k = d.k ∧ r.2.1.gk = d.gk) (c.opens d μ W s))
    (ht : ∀ d r, Leaves (fun y => ∀ v ∈ y, v.2.id = d.id ∧ v.2.k = d.k ∧ v.2.gk = d.gk ∧ v.2.report = r) (c.tells d r s)) :
    Leaves (fun r => Shrinks t r.2.1 ∨ Starts t r.2.1) (c.serve C pub (.use u) (t, s)) := by
  cases u with
  | fix x =>
    simp only [Code.serve]
    split
    · rename_i b hb _
      split_ifs with c
      · refine leaves_imp (hf x b) fun r h => .inr ⟨rfl, x.τ, x.no, b, r.2, hb, ?_, h.1, ?_, ?_, rfl⟩ <;> simp only [Try.k, h.2.1]
        · exact c.1
        · exact h.2.2
      · exact .inl (.refl t)
    · exact .inl (.refl t)
  | opens τ msg W =>
    simp only [Code.serve]
    split
    · rename_i d hd
      refine leaves_bind (leaves_true _) fun μ _ => leaves_imp (ho d μ W)
        fun r h => .inl (shrinks_put rfl rfl rfl (fun d' e => ?_) fun _ _ e => nomatch e)
      obtain rfl : r.2.1 = d' := Option.some.inj e
      exact ⟨d, by rw [hd]; rfl, h⟩
    · exact .inl (.refl t)
  | tell τ r =>
    simp only [Code.serve]
    split
    · rename_i μ d hd
      split_ifs with c
      · refine leaves_imp (ht d r) fun y h => .inl ?_
        cases y with
        | none => exact shrinks_put rfl rfl rfl (fun _ e => nomatch e) fun _ _ e => nomatch e
        | some v =>
          obtain ⟨a, b, e, f⟩ := h v rfl
          refine shrinks_put rfl rfl rfl (fun d' e' => ?_) fun _ d' e' => ?_
          · obtain rfl : v.2 = d' := Option.some.inj e'
            exact ⟨d, by rw [hd]; rfl, a, b, e⟩
          · obtain rfl : v.2 = d' := by cases e'; rfl
            exact f ▸ c
      · exact .inl (.refl t)
    · exact .inl (.refl t)
  | close x => exact (calm x rfl).elim
theorem leaves_real {Z γ ρ : Type} {V : Z → Type} (up : (z : Inner) → Prog Q R z.Ans) (ora : (z : Z) → σ → Prog Q R (V z × σ))
    (more : γ → ℕ → σ → Prog Q R (Option (ρ × List Named × σ))) (s : σ) :
    (∀ x b, Leaves (fun r => r.2.id = b.1 ∧ r.2.τ = x.τ ∧ r.2.gk = gateKey b.2.1 x.k) ((real C k up ora more).fixes x b s)) ∧
    (∀ d μ W, Leaves (fun r => r.2.1.id = d.id ∧ r.2.1.k = d.k ∧ r.2.1.gk = d.gk) ((real C k up ora more).opens d μ W s)) ∧
    ∀ d r, Leaves (fun y => ∀ v ∈ y, v.2.id = d.id ∧ v.2.k = d.k ∧ v.2.gk = d.gk ∧ v.2.report = r)
      ((real C k up ora more).tells d r s) := by
  refine ⟨fun x b => leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩, fun d μ W => ?_, fun d r => ?_⟩ <;> unfold real <;> dsimp only
  · generalize (each 16 _ >>= _ : Prog Q R (Option Held)) = p
    exact leaves_map p fun _ => ⟨rfl, rfl, rfl⟩
  unfold telling repicked
  dsimp only
  split_ifs
  · intro v hv
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact ⟨rfl, rfl, rfl, rfl⟩
  · generalize (each 16 _ >>= _ : Prog Q R (Option Held)) = p
    refine leaves_bind (leaves_true p) fun h _ v hv => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact ⟨rfl, rfl, rfl, rfl⟩
theorem leaves_shaped (up : (z : Inner) → Prog Q R z.Ans) (ora more lock) (u : Use) (t : Trials) (s : σ) (calm : ∀ x, u ≠ .close x) :
    Leaves (fun r => Shrinks t r.2.1 ∨ Starts t r.2.1) ((shaped C k up ora more lock).serve C k.pk (.use u) (t, s)) :=
  leaves_serve C _ _ u t s calm (leaves_real C k up ora more s).1 (leaves_real C k up ora more s).2.1
    (leaves_real C k up ora more s).2.2
theorem leaves_quiet (u : Use) (t : Trials) (calm : ∀ x, u ≠ .close x) :
    Leaves (fun r => Shrinks t r.2 ∨ Starts t r.2) (quiet C k u t) :=
  leaves_imp (leaves_shaped C k _ _ _ _ u t () calm) fun _ h => h

/-! ## One step under a host -/
variable (a : Host σ) (t : Trials) (s : σ)
abbrev step := Common.under a (outline C k G)
theorem step_last (id p r) : step C k G a (.ora (.inl (.last id p r))) (t, s) =
    (a (.last (id, p, r)) s).map fun y => (y.1, t, y.2) := by
  simp only [step, Common.under, outline, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem step_hash (y) : step C k G a (.ora (.inl (.H y))) (t, s) = .pure (G (.inl (.H y)), t, s) := PMF.pure_map ..
theorem step_cell (c) : step C k G a (.ora (.inr c)) (t, s) = .pure (G (.inr c), t, s) := PMF.pure_map ..
theorem step_more (nb) : step C k G a (.more nb) (t, s) = if t.blocks.length + nb < C.blocks then
    (unif (Fin 8 → Seed)).bind fun ids => (newBlocks nb ids).bind fun b =>
      (a (.note (List.ofFn b)) s).map fun y => (some ids, grown t (List.ofFn b), y.2) else .pure (none, t, s) := by
  simp only [step, Common.under, outline]
  split_ifs
  · simp only [lawWith_sample_seq, lawWith_map, lawWith_call, PMF.map_bind, PMF.map_comp]; rfl
  · exact PMF.pure_map ..
theorem step_quiet (u : Use) (calm : ∀ x, u ≠ .close x) : step C k G a (.use u) (t, s) =
    (told (hashes G) (quiet C k u t)).map fun r => (r.1, r.2, s) := by
  cases u with
  | close x => exact (calm x rfl).elim
  | _ => simp only [step, Common.under, outline, lawWith_sample, PMF.map_comp]; rfl
theorem step_idle {x : Close} (h : ∀ μ d, t.stage x.τ ≠ .told μ d) : step C k G a (.use (.close x)) (t, s) = .pure (none, t, s) := by
  simp only [step, Common.under, outline]
  exact PMF.pure_map ..
theorem step_close {x : Close} {μ d} (h : t.stage x.τ = .told μ d) : step C k G a (.use (.close x)) (t, s) =
    d.held.elim (.pure (some 0, closed t x μ d, s)) fun h => (if x.agreed then a (.lock x d h) s else .pure (0, s)).bind fun y =>
      (cover C k x d h).map fun z => (some (y.1, z), closed t x μ d, y.2) := by
  simp only [step, Common.under, outline, h]
  cases d.held with
  | none => exact PMF.pure_map ..
  | some c =>
    simp only [Option.elim]
    split_ifs
    · simp only [lawWith_call_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp]; rfl
    · simp only [pure_bind, lawWith_map, lawWith_sample, PMF.map_comp, PMF.pure_bind]; rfl
/-- A map of states that commutes with the acts of a step commutes with the step. -/
theorem step_proj (a' : Host τ) (π : τ → σ) (s : τ) (x : Call Inner (Fin 8))
    (last : ∀ z, a (.last z) (π s) = (a' (.last z) s).map fun r => (r.1, π r.2))
    (note : ∀ l, a (.note l) (π s) = (a' (.note l) s).map fun r => (r.1, π r.2))
    (lock : ∀ x μ d h, t.stage x.τ = .told μ d → a (.lock x d h) (π s) = (a' (.lock x d h) s).map fun r => (r.1, π r.2)) :
    step C k G a x (t, π s) = (step C k G a' x (t, s)).map fun r => (r.1, r.2.1, π r.2.2) := by
  rcases x with ((y | ⟨id, p, r⟩) | c) | nb | u
  · rw [step_hash, step_hash, PMF.pure_map]
  · rw [step_last, step_last, last, PMF.map_comp, PMF.map_comp]; rfl
  · rw [step_cell, step_cell, PMF.pure_map]
  · rw [step_more, step_more]
    split_ifs
    · simp only [note, PMF.map_bind, PMF.map_comp]; rfl
    · rw [PMF.pure_map]
  by_cases calm : ∀ x, u ≠ .close x
  · rw [step_quiet _ _ _ _ _ _ _ calm, step_quiet _ _ _ _ _ _ _ calm, PMF.map_comp]; rfl
  obtain ⟨x, rfl⟩ : ∃ x, u = .close x := by simpa using calm
  by_cases h : ∀ μ d, t.stage x.τ ≠ .told μ d
  · rw [step_idle _ _ _ _ _ _ h, step_idle _ _ _ _ _ _ h, PMF.pure_map]
  obtain ⟨μ, d, h⟩ : ∃ μ d, t.stage x.τ = .told μ d := by simpa using h
  rw [step_close _ _ _ _ _ _ h, step_close _ _ _ _ _ _ h]
  cases d.held with
  | none => simp only [Option.elim, PMF.pure_map]
  | some c =>
    simp only [Option.elim]
    split_ifs
    · simp only [lock x μ d c h, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
    · simp only [PMF.pure_bind, PMF.map_comp]; rfl
end Graupel.Flat.Signer.Fifth

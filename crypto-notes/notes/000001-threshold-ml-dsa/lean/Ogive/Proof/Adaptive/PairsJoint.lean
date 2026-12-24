import Ogive.Proof.Adaptive.PairsBoth
/-! # Two pairs: the static game under the reduction, as one game -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {u : Γ.Party}

abbrev Ground (slots : Bool) (Γ : Setting) := (Rho × Mat) × Option Pair × Pairs.State slots Γ
def ground : (c : Ora (.pairs slots) Γ ⊕ Move slots Γ) → Ground slots Γ → Code slots Γ (Pairs.Reply slots Γ c × Ground slots Γ)
  | .inl z, w => (·, w) <$> z.answer
  | .inr m, w => (fun r => (r.1, w.1, w.2.1, r.2)) <$> Pairs.answer w.1 w.2.1 m w.2.2
def opening : Code slots Γ ((Rho × Mat) × Ground slots Γ) := do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, .start)
def closing (new : Goal (.pairs slots) Γ) (o : Forgery) (w : Ground slots Γ) : Code slots Γ Bool :=
  w.2.2.key.elim (pure false) fun s => wins new (.of w.1 (vector w.1.2 s)) w.2.2.log o
theorem static_eq (new : Goal (.pairs slots) Γ) : Pairs.game new = .on Ora.law opening ground (closing new) := by
  unfold Pairs.game; congr 1; funext c w; cases c <;> rfl
def relay (u : Γ.Party) (y : (Rho × Mat) × (Fin 2 → Option Pair)) :
    (c : Ora (.pairs slots) Γ ⊕ Act slots Γ) → Kept u slots → Below u slots (Reply slots Γ c × Kept u slots)
  | .inl z, k => (·, k) <$> passed u k.gone z
  | .inr c, k => reach u y.1 y.2 c k
theorem guess_eq (𝒜 : Adversary slots Γ) : guess u 𝒜 = fun a => sample (each 2 fun _ => Γ.D.piece) >>= fun x =>
    Prod.fst <$> (𝒜 a).serve (relay u (a, x)) ⟨false, none, [], ∅, .empty⟩ := rfl
theorem serve_down (m : Move slots Γ) (w : Ground slots (Γ.beside u)) :
    (down u m).serve ground w = (fun r => (m.back u r.1, w.1, w.2.1, r.2)) <$> Pairs.answer w.1 w.2.1 (m.recast u) w.2.2 := by
  rw [down, serve_map, serve_call, ground, Functor.map_map]
theorem both_down {α β γ : Type} {g : Table (.pairs slots) (Γ.beside u)} {p : PMF β} {R} (m : Move slots Γ) (f : m.Reply → α × Kept u slots) (c : γ)
    (w : Ground slots (Γ.beside u)) (h : Both R p (fixed g ((fun r => ((f (m.back u r.1)).1, c, (f (m.back u r.1)).2, w.1, w.2.1, r.2)) <$>
      Pairs.answer w.1 w.2.1 (m.recast u) w.2.2))) :
    Both R p (fixed g ((fun r => (r.1.1, c, r.1.2, r.2)) <$> (f <$> down u m).serve ground w)) := by
  rwa [serve_map, serve_down, Functor.map_map, Functor.map_map]
theorem reach_asks (a x) {m : Move slots Γ} (hm : Asks m) (k : Kept u slots) : reach u a x (.move m) k = if party m = u ∧ ¬ k.gone then
    (fun r => (m.back u r.1, { k with keeper := r.2.1, attempts := r.2.2.2 })) <$> here (alone (Γ := Γ.beside u) a k.key k.attempts k.keeper (m.recast u))
    else passOn u k m := by
  cases m <;> first | exact False.elim hm | rfl
theorem passOn_capped (k : Kept u slots) {m : Move slots Γ} (c : Capped m k.attempts) :
    passOn u k m = (fun r => (r, { k with attempts := added m r k.attempts })) <$> down u m := by
  cases m <;> try rfl
  simp only [passOn, added, if_pos (show _ ≤ Γ.Qa from c)]
  congr 1; funext r; split_ifs <;> rfl
theorem sub_added (m : Move slots Γ) (r c) : c ⊆ added m r c := by
  cases m <;> first | exact Subset.refl _ | (simp only [added]; split_ifs; exacts [subset_union_left, Subset.refl _])
theorem alone_grows (a key c k) {m : Move slots Γ} (hm : Asks m) : Leaves (fun r => c ⊆ r.2.2.2) (alone a key c k m) := by
  refine leaves_bind (P := fun r => c ⊆ r.2.attempts) ?_ fun _ e => e
  cases m with
  | «open» =>
    simp only [Pairs.answer]; split_ifs
    · refine leaves_bind (P := fun r => r.2.attempts = c) (leaves_map _ fun _ => rfl) fun r e => ?_
      show c ⊆ (ite _ _ _ : Pairs.State slots Γ).attempts
      split_ifs; exacts [subset_union_left, e.ge]
    · exact Subset.refl _
  | list =>
    exact Gives.orElse (P := fun σ : Pairs.State slots Γ => c ⊆ σ.attempts) (Subset.refl c)
      ((Gives.true _).bind fun _ _ => (Gives.true _).bind fun _ _ => Gives.pure (Subset.refl _))
  | flags => simp only [Pairs.answer]; cases key; exacts [Subset.refl _, leaves_map _ fun _ => Subset.refl _]
  | «call» => simp only [Pairs.answer]; cases key; exacts [Subset.refl _, leaves_map _ fun _ => Subset.refl _]
  | commit => exact leaves_map _ fun _ => Subset.refl _
  | take => exact leaves_map _ fun _ => Subset.refl _
  | _ => exact hm.elim

structure Mirror (A : Mat) (σ : State slots Γ) (k : Kept u slots) (τ : Pairs.State slots (Γ.beside u)) : Prop where
  gone : k.gone = σ.bad.isSome
  fresh : ¬ σ.dealt → σ.key = none
  key : σ.bad = none → k.key = σ.key.map (held A u)
  keeper : σ.bad = none → k.keeper = σ.keepers u
  runs : k.runs = σ.runs
  attempts : k.attempts = σ.attempts
  fewer : τ.attempts ⊆ σ.attempts
  length : τ.runs.length = σ.runs.length
  below : ∀ (n : ℕ) y, σ.runs[n]? = some (some y) → owner y ≠ u → τ.runs[n]? = some (some (tossTo u y))
  log : ∀ e ∈ τ.log, e ∈ σ.log.map (Entry.recast u)
theorem Mirror.stays {A σ σ' τ τ'} {k : Kept u slots} (h : Mirror A σ k τ) (s : Stays σ σ' τ τ') {runs c} (e₁ : runs = σ'.runs) (e₂ : c = σ'.attempts)
    (fewer : τ'.attempts ⊆ σ'.attempts) (length : τ'.runs.length = σ'.runs.length)
    (below : ∀ (n : ℕ) y, σ'.runs[n]? = some (some y) → owner y ≠ u → τ'.runs[n]? = some (some (tossTo u y))) :
    Mirror A σ' { k with runs := runs, attempts := c } τ' := by
  obtain ⟨l, l₁, l₂⟩ := s.log
  refine ⟨s.bad ▸ h.gone, s.dealt ▸ s.key ▸ h.fresh, s.bad ▸ s.key ▸ h.key, fun b => ?_, e₁, e₂, fewer, length, below, fun e m => ?_⟩
  · rw [s.bad] at b; exact (h.keeper b).trans (s.keeper b).symm
  · rw [l₂, List.mem_append] at m; rw [l₁, List.map_append, List.mem_append]; exact m.imp_right (h.log e)
abbrev Joint (slots : Bool) (u : Γ.Party) := ((Rho × Mat) × (Fin 2 → Option Pair)) × Kept u slots × Ground slots (Γ.beside u)
def Rel (w : World slots Γ) (w' : Joint slots u) : Prop :=
  ∃ x k τ, w' = ((w.1, x), k, w.1, w.2.1 (lacked u), τ) ∧ (∀ c ≠ lacked u, x c = w.2.1 c) ∧ Link w.2.2 τ ∧ Mirror w.1.2 w.2.2 k τ
def Lost (u : Γ.Party) (w : World slots Γ) : Prop := (∃ v ∈ w.2.2.bad, v ≠ u) ∨ w.2.2.dealt ∧ w.2.2.key = none
def joint (c : Ora (.pairs slots) Γ ⊕ Act slots Γ) (w : Joint slots u) : Code slots (Γ.beside u) (Reply slots Γ c × Joint slots u) :=
  (fun r => (r.1.1, w.1, r.1.2, r.2)) <$> (relay u w.1 c w.2.1).serve ground w.2.2
abbrev Next {α : Type} (r : α × World slots Γ) (r' : α × Joint slots u) : Prop := Lost u r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2
theorem below_set {σ : List (Option (Tossed slots Γ))} {τ : List (Option (Tossed slots (Γ.beside u)))} (m : ℕ)
    (h : ∀ (n : ℕ) y, σ[n]? = some (some y) → owner y ≠ u → τ[n]? = some (some (tossTo u y))) (n : ℕ) (y) (e : (σ.set m none)[n]? = some (some y))
    (c : owner y ≠ u) : (τ.set m none)[n]? = some (some (tossTo u y)) ∧ τ[n]? = some (some (tossTo u y)) := by
  by_cases i : m = n
  · subst i; rw [List.getElem?_set_self'] at e; cases c' : σ[m]? <;> rw [c'] at e <;> cases e
  · rw [List.getElem?_set_ne i] at e ⊢; exact ⟨h n y e c, h n y e c⟩

end Ogive.Pairs.Adaptive

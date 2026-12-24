import LowerBounds.Generic.Count.Proof.Means
/-! # A win shows a forgery under one honest key, and the reduction for that key sees it -/
noncomputable section
namespace LowerBounds.Generic.Count
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable (Γ : Scheme) {N : ℕ}

/-- The count: among `T` valid slots at least `T - f` are honest, so one of them was not asked. -/
theorem exists_fresh {T : ℕ} (C V A : Finset (Fin N)) {valid asked : Fin N → Prop} (hV : ∀ i ∈ V, valid i)
    (hA : ∀ i, i ∉ C → asked i → i ∈ A) (hv : T ≤ #V) (ha : #A < T - #C) : ∃ i ∈ Cᶜ, valid i ∧ ¬ asked i := by
  by_contra hn
  have sub : V ⊆ C ∪ A := by
    intro i hi
    rw [mem_union]
    by_cases hc : i ∈ C
    · exact .inl hc
    · refine .inr (hA i hc ?_)
      by_contra h
      exact hn ⟨i, mem_compl.2 hc, hV i hi, h⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- The forger's run on given keys. -/
def run (B : Forger Γ N) (keys : Fin N → Γ.PK × Γ.SK) :
    Game ((Bytes × (Fin N → Option Γ.Sig)) × List (Fin N × Bytes)) :=
  (B.run (fun i => (keys i).1) fun i => if i ∈ B.corrupt then some (keys i).2 else none).serve
    (answer Γ B.corrupt fun i => (keys i).2) []
/-- The chance that the slot of party `i` holds a valid signature on a message that `i` was not asked. -/
def forged (B : Forger Γ N) (i : Fin N) (keys : Fin N → Γ.PK × Γ.SK) : ℝ≥0∞ :=
  ev (run Γ B keys) fun r => ev ((r.1.2 i).elim (pure False) (Γ.verify (keys i).1 r.1.1)) fun v =>
    ind (v ∧ (i, r.1.1) ∉ r.2)

theorem game_le (T : ℕ) (B : Forger Γ N) :
    ev (game Γ T (T - #B.corrupt) B) ind ≤ ∑ i ∈ B.corruptᶜ, ev (each N fun _ => Γ.keygen) (forged Γ B i) := by
  rw [← ev_sum, game, ev_bind]
  refine ev_mono _ fun keys => ?_
  simp only [forged]
  rw [← ev_sum, ev_bind]
  refine ev_mono _ fun r => ?_
  obtain ⟨⟨m, σ⟩, log⟩ := r
  simp only [accepts, ev_bind, ev_pure]
  simp only [← ev_each_apply (fun i => (σ i).elim (pure False) (Γ.verify (keys i).1 m))]
  rw [← ev_sum]
  refine ev_mono _ fun valid => ?_
  refine (ind_mono fun h => exists_fresh (valid := valid) (asked := fun i => (i, m) ∈ log) B.corrupt _ _
    (fun i hi => by simpa using hi) (fun i hc ha => by simpa using ⟨hc, ha⟩) h.1 h.2).trans (ind_exists_mem_le _ _)

/-- The advantage of a forger of the scheme, as a mean. -/
def adv (F : Γ.Forger (Bytes × Γ.Sig)) : ℝ≥0∞ :=
  ev Γ.keygen fun k => ev ((F k.1).serve (Γ.oracle k.2) []) fun r => ev (Γ.verify k.1 r.1.1 r.1.2) fun v =>
    ind (v ∧ r.1.1 ∉ r.2.map Prod.fst)

theorem euf_eq (F : Γ.Forger (Bytes × Γ.Sig)) : Γ.euf Env.closed F = (adv Γ F).toReal := by
  rw [SigScheme.euf, Pr_eq, adv, ev_bind]
  simp only [ev_bind, ev_pure]

theorem adv_le_one (F : Γ.Forger (Bytes × Γ.Sig)) : adv Γ F ≤ 1 :=
  ev_le_one _ fun _ => ev_le_one _ fun _ => ev_le_one _ fun _ => ind_le_one _

theorem own_served {α : Type} (p : Game α) (sk : Γ.SK) (l : List (Bytes × Option Γ.Sig)) :
    (own Γ p).serve (Γ.oracle sk) l = (·, l) <$> p := by
  rw [own, serve_via, serve_none]

/-- With the challenge key at the honest party `i`, the reduction's answers are the game's. -/
theorem forged_le (s₀ : Γ.Sig) (B : Forger Γ N) {i : Fin N} (hi : i ∉ B.corrupt) (k : Γ.PK × Γ.SK)
    (keys : Fin N → Γ.PK × Γ.SK) :
    forged Γ B i (update keys i k) ≤
      ev (((B.run (update (fun j => (keys j).1) i k.1) fun j => if j ∈ B.corrupt then some (keys j).2 else none).via
        (relay Γ B.corrupt i fun j => (keys j).2)).serve (Γ.oracle k.2) []) fun r =>
        ev (Γ.verify k.1 r.1.1 ((r.1.2 i).getD s₀)) fun v => ind (v ∧ r.1.1 ∉ r.2.map Prod.fst) := by
  have e1 : (fun j => (update keys i k j).1) = update (fun j => (keys j).1) i k.1 := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [update_of_ne h]
  have e2 : (fun j => if j ∈ B.corrupt then some (update keys i k j).2 else none) =
      fun j => if j ∈ B.corrupt then some (keys j).2 else none := by
    funext j; split_ifs with h
    · rw [update_of_ne fun e : j = i => hi (e ▸ h)]
    · rfl
  rw [forged, run, e1, e2, serve_via]
  refine serve_rel _ _ (fun l₁ l₂ => ∀ m, m ∈ l₂.map Prod.fst → (i, m) ∈ l₁) ?_ _ _ _ ?_ [] [] fun _ h => by simp at h
  · rintro ⟨j, m⟩ l₁ l₂ hl G₁ G₂ hG
    simp only [answer, relay]
    split_ifs with hc hj
    · show ev (pure _) G₁ ≤ ev (pure (none, l₂)) G₂
      rw [ev_pure, ev_pure]
      exact hG _ _ _ hl
    · subst hj
      rw [serve_call, update_self]
      show ev _ G₁ ≤ ev ((fun s => (s, (m, s) :: l₂)) <$> Γ.sign k.2 m) G₂
      rw [ev_map, ev_map]
      refine ev_mono _ fun s => hG _ _ _ fun m' hm' => ?_
      simp only [List.map_cons, List.mem_cons] at hm' ⊢
      exact hm'.imp (fun e => by rw [e]) (hl m')
    · rw [own_served, update_of_ne hj, ev_map, ev_map]
      exact ev_mono _ fun s => hG _ _ _ fun m' hm' => List.mem_cons_of_mem _ (hl m' hm')
  · rintro ⟨m, σ⟩ l₁ l₂ hl
    simp only [update_self]
    cases σ i with
    | none => simp [ev_pure]
    | some s => exact ev_mono _ fun v => ind_mono fun h => ⟨h.1, fun hm => h.2 (hl m hm)⟩

theorem party_le (s₀ : Γ.Sig) (B : Forger Γ N) {i : Fin N} (hi : i ∉ B.corrupt) :
    ev (each N fun _ => Γ.keygen) (forged Γ B i) ≤ adv Γ (toStock Γ s₀ B i) := by
  rw [ev_each_update _ i, adv]
  refine ev_mono _ fun k => ?_
  simp only [toStock, serve_seq, own_served, ev_bind, ev_map]
  refine ev_mono _ fun keys => (forged_le Γ s₀ B hi k keys).trans (ev_mono _ fun r => ?_)
  exact (ev_pure ((r.1.1, (r.1.2 i).getD s₀), r.2) fun r' => ev (Γ.verify k.1 r'.1.1 r'.1.2) fun v =>
    ind (v ∧ r'.1.1 ∉ r'.2.map Prod.fst)).ge

theorem sum_le (T : ℕ) (s₀ : Γ.Sig) (B : Forger Γ N) :
    ev (game Γ T (T - #B.corrupt) B) ind ≤ ∑ i ∈ B.corruptᶜ, adv Γ (toStock Γ s₀ B i) :=
  (game_le Γ T B).trans (sum_le_sum fun _ hi => party_le Γ s₀ B (mem_compl.1 hi))

end LowerBounds.Generic.Count

import Ml87.Quantum.Proof.OpensKeepsBase
-- A copy of `Quantum.Proof.OpensKeepsSplit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Each step keeps the invariants of a family -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened.Keeping
open Classical Finset Function
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B']

/-- The mean over the key of j kills f if p holds, and fixes f otherwise. -/
def Sp (j : J) (p : Prop) (f : Vc J K Y B) : Prop := (p → E j f = 0) ∧ (¬ p → E j f = f)
theorem sp_iff {j : J} {p : Prop} [Decidable p] {f : Vc J K Y B} : (E j f = if p then 0 else f) ↔ Sp j p f := by
  unfold Sp; split_ifs with h <;> simp [h]
variable {j j' : J} {p : Prop} {f g : Vc J K Y B} {c : Ctx J K Y C} {Φ : Fam J K Y B}
theorem Sp.zero : Sp j p (0 : Vc J K Y B) := ⟨fun _ => E_zero j, fun _ => E_zero j⟩
theorem Sp.add (h : Sp j p f) (h' : Sp j p g) : Sp j p (f + g) :=
  ⟨fun x => by rw [E_add, h.1 x, h'.1 x, add_zero], fun x => by rw [E_add, h.2 x, h'.2 x]⟩
theorem Sp.sub (h : Sp j p f) (h' : Sp j p g) : Sp j p (f - g) :=
  ⟨fun x => by rw [E_sub, h.1 x, h'.1 x, sub_zero], fun x => by rw [E_sub, h.2 x, h'.2 x]⟩
theorem Sp.smul (a : ℂ) (h : Sp j p f) : Sp j p (a • f) :=
  ⟨fun x => by rw [E_smul, h.1 x, smul_zero], fun x => by rw [E_smul, h.2 x]⟩
theorem Sp.mean (h : Sp j p f) (j' : J) : Sp j p (E j' f) :=
  ⟨fun x => by rw [E_comm, h.1 x, E_zero], fun x => by rw [E_comm, h.2 x]⟩
theorem Sp.cnd (hc : c.Ok) (hj : j ∉ c.shown) (Θ : Set J) (h : Sp j p f) : Sp j p (c.cnd Θ f) :=
  ⟨fun x => by rw [E_cnd hc hj, h.1 x, cnd_zero], fun x => by rw [E_cnd hc hj, h.2 x]⟩
theorem Sp.iff {p' : Prop} (h : Sp j p f) (e : p ↔ p') : Sp j p' f := ⟨fun x => h.1 (e.2 x), fun x => h.2 fun y => x (e.1 y)⟩
theorem Sp.app {O : Maps J K Y B B'} (hO : ∀ w κ, O (update w.1 j κ, w.2) = O w) {T} (h : Sp j p (Φ T)) :
    Sp j p (app O Φ T) := sp_iff.1 (split_app hO (sp_iff.2 h))
theorem sp_rough (hp : p) : Sp j p (f - E j f) := ⟨fun _ => by rw [E_sub, E_E, sub_self], fun x => absurd hp x⟩
theorem sp_flat (hp : ¬ p) : Sp j p (E j f) := ⟨fun x => absurd x hp, fun _ => E_E j f⟩
theorem Split.sp (h : Split c Φ) (T) (hj : j ∉ c.shown) : Sp j (j ∈ T) (Φ T) := sp_iff.1 (h.1 T j hj)

variable {n : ℕ} {O : Maps J K Y B B'} {O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)}
theorem split_of_other (hO : ∀ j' ∉ c.shown, ∀ w κ, O (update w.1 j' κ, w.2) = O w) (h : Split c Φ) : Split c (app O Φ) :=
  ⟨fun T j' hj' => sp_iff.2 ((Split.sp h T hj').app (hO j' hj')), fun T j' hT hs => app_zero O (h.2 T j' hT hs)⟩
theorem split_shown (hO : Reads c j n O O₀) (hj : j ∈ c.shown) (h : Split c Φ) : Split c (app O Φ) :=
  split_of_other (fun _ hj' => reads_other hO fun e => hj' (e ▸ hj)) h
/-- The part of a step on a set that holds j. -/
theorem sp_up (hO : Reads c j n O O₀) (h : Split c Φ) {T} (hT : j ∈ T) (hj' : j' ∉ c.shown) :
    Sp j' (j' ∈ T) (app O Φ (T.erase j) + app O Φ T - E j (app O Φ (T.erase j) + app O Φ T)) := by
  by_cases e : j' = j
  · subst e; exact sp_rough hT
  · have a := (((Split.sp h (T.erase j) hj').app (reads_other hO e)).iff (p' := j' ∈ T) (by simp [e])).add
      ((Split.sp h T hj').app (reads_other hO e))
    exact a.sub (a.mean j)
theorem zero_up (h : Split c Φ) (hj : j ∉ c.shown) {T} (hT : j' ∈ T) (hs : j' ∈ c.shown) :
    app O Φ (T.erase j) + app O Φ T - E j (app O Φ (T.erase j) + app O Φ T) = 0 := by
  have e : j' ≠ j := fun e => hj (e ▸ hs)
  rw [app_zero O (h.2 T j' hT hs), app_zero O (h.2 (T.erase j) j' (by simp [e, hT]) hs), add_zero, E_zero, sub_zero]
theorem split_stepR (hO : Reads c j n O O₀) (h : Split c Φ) : Split c (stepR c j O Φ) := by
  unfold stepR
  by_cases hj : j ∈ c.shown
  · simpa only [if_pos hj] using split_shown hO hj h
  simp only [if_neg hj]
  refine ⟨fun T j' hj' => sp_iff.2 ?_, fun T j' hT hs => ?_⟩ <;> beta_reduce
  · split_ifs with hT
    · exact sp_up hO h hT hj'
    · by_cases e : j' = j
      · subst e; exact sp_flat hT
      · exact (((Split.sp h T hj').app (reads_other hO e)).add
          (((Split.sp h (insert j T) hj').app (reads_other hO e)).iff (by simp [e]))).mean j
  · split_ifs with hT'
    · exact zero_up h hj hT hs
    · rw [app_zero O (h.2 T j' hT hs), app_zero O (h.2 (insert j T) j' (by simp [hT]) hs), add_zero, E_zero]
theorem sum_app (O : Maps J K Y B B') (Φ : Fam J K Y B) : ∑ T, app O Φ T = fun w => O w ((∑ T, Φ T) w) := by
  funext w; simp [app, Finset.sum_apply, map_sum]
theorem sum_stepR (c : Ctx J K Y C) (j : J) (O : Maps J K Y B B') (Φ : Fam J K Y B) :
    ∑ T, stepR c j O Φ T = fun w => O w ((∑ T, Φ T) w) := by
  rw [← sum_app]
  unfold stepR
  by_cases hj : j ∈ c.shown
  · simp only [if_pos hj]
  simp only [if_neg hj]
  rw [sum_pairs j, sum_pairs j (app O Φ)]
  refine sum_congr rfl fun T hT => ?_
  have hT : j ∉ T := by simpa using hT
  rw [if_neg hT, if_pos (mem_insert_self j T), erase_insert hT]
  abel
theorem split_stepI (hc : c.Ok) (hO : Reads c j n O O₀) (h : Split c Φ) : Split c (stepI c j n O O₀ Φ) := by
  unfold stepI
  by_cases hj : j ∈ c.shown
  · simpa only [if_pos hj] using split_shown hO hj h
  simp only [if_neg hj]
  refine ⟨fun T j' hj' => sp_iff.2 ?_, fun T j' hT hs => ?_⟩ <;> beta_reduce
  · split_ifs with hok hT
    · exact (sp_up hO h hT hj').smul _
    · refine Sp.smul _ (((Split.sp h T hj').app fun _ _ => rfl).add (Sp.cnd hc hj' _ ?_))
      by_cases e : j' = j
      · subst e; exact sp_flat hT
      · exact (((Split.sp h (insert j T) hj').app (reads_other hO e)).iff (by simp [e])).mean j
    · exact Sp.zero
  · split_ifs with hok hT'
    · rw [zero_up h hj hT hs, smul_zero]
    · rw [app_zero _ (h.2 T j' hT hs), app_zero O (h.2 (insert j T) j' (by simp [hT]) hs), E_zero, cnd_zero, add_zero,
        smul_zero]
    · rfl
theorem unfit_stepI (hc : c.Ok) (h : ∀ T w, ¬ c.fit w → Φ T w = 0) (T w) (hw : ¬ c.fit w) :
    stepI c j n O O₀ Φ T w = 0 := by
  unfold stepI
  by_cases hj : j ∈ c.shown
  · simp only [if_pos hj]; exact app_zero_at O (h T w hw)
  simp only [if_neg hj]
  split_ifs with hok hT
  · have e : E j (app O Φ (T.erase j) + app O Φ T) w = 0 := E_at_zero fun κ => by
      have hw' : ¬ c.fit (update w.1 j κ, w.2) := fun x => hw ((hc.2 j hj w κ).1 x)
      rw [Pi.add_apply, app_zero_at O (h _ _ hw'), app_zero_at O (h _ _ hw'), add_zero]
    rw [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, e, app_zero_at O (h _ _ hw), app_zero_at O (h _ _ hw)]
    simp
  · have e : c.cnd (c.shown ∪ T) (E j (app O Φ (insert j T))) w = 0 := by funext b; simp [Ctx.cnd, hw]
    rw [Pi.smul_apply, Pi.add_apply, e, app_zero_at _ (h _ _ hw)]
    simp
  · rfl
/-! ## A classical call -/
variable {c' : Ctx J K Y C} {P : (J → K) × Y → Prop}
theorem sp_showR (hn : Next c c' P) (h : Split c Φ) (T') (hj : j ∉ c'.shown) : Sp j (j ∈ T') (showR c'.shown P Φ T') := by
  have hj0 : j ∉ c.shown := fun x => hj (hn.2.1 x)
  have key : E j (showR c'.shown P Φ T') = fun w => if P w then
      E j (∑ T ∈ univ.filter fun T : Finset J => T.filter (· ∉ c'.shown) = T', Φ T) w else 0 := by
    funext w b
    have e (κ : K) := hn.2.2.2.2 j hj w κ
    simp only [E, showR, e]
    split_ifs <;> simp [E, Finset.sum_apply]
  have mem (T : Finset J) (hT : T ∈ univ.filter fun T : Finset J => T.filter (· ∉ c'.shown) = T') : j ∈ T ↔ j ∈ T' := by
    rw [← (mem_filter.1 hT).2]; simp [hj]
  rw [Sp, key, E_sum]
  constructor
  · intro x
    rw [sum_eq_zero fun T hT => (Split.sp h T hj0).1 ((mem T hT).2 x)]
    funext w; simp
  · intro x
    rw [sum_congr rfl fun T hT => (Split.sp h T hj0).2 fun y => x ((mem T hT).1 y)]
    funext w; simp [showR, Finset.sum_apply]
theorem zero_showR (sh : Set J) (P : (J → K) × Y → Prop) (Φ : Fam J K Y B) {T'} (hT : j ∈ T') (hs : j ∈ sh) :
    showR sh P Φ T' = 0 := by
  funext w
  have : (univ.filter fun T : Finset J => T.filter (· ∉ sh) = T') = ∅ :=
    filter_eq_empty_iff.2 fun T _ e => by rw [← e] at hT; exact (mem_filter.1 hT).2 hs
  simp [showR, this]
theorem sum_showR (sh : Set J) (P : (J → K) × Y → Prop) (Φ : Fam J K Y B) :
    ∑ T, showR sh P Φ T = fun w => if P w then (∑ T, Φ T) w else 0 := by
  funext w
  simp only [Finset.sum_apply, showR]
  split_ifs
  · exact sum_fiberwise univ (fun T : Finset J => T.filter (· ∉ sh)) fun T => Φ T w
  · simp
theorem split_showI (hn : Next c c' P) (h : Split c Φ) : Split c' (showI c' P Φ) := by
  refine ⟨fun T j hj => sp_iff.2 ?_, fun T j hT hs => ?_⟩ <;> unfold showI <;> split_ifs
  exacts [sp_showR hn h T hj, Sp.zero, zero_showR _ P Φ hT hs, rfl]
theorem unfit_showI (hn : Next c c' P) (h : ∀ T w, ¬ c.fit w → Φ T w = 0) (T w) (hw : ¬ c'.fit w) :
    showI c' P Φ T w = 0 := by
  unfold showI showR
  split_ifs with hok
  · dsimp only
    split_ifs with hP
    · exact sum_eq_zero fun T _ => h T w fun x => hw ((hn.2.2.2.1 w).2 ⟨x, hP⟩)
    · rfl
  · rfl
end Quantum.Opened.Keeping

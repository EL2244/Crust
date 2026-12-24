import Ml87.Quantum.Proof.OpensShow
-- A copy of `Quantum.Proof.OpensLayer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A layer, one tuple of inputs at a time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Finset Function
variable {Y J K C B B' ι : Type} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B'] [Fintype ι]
variable {c c₁ c₀ : Ctx J K Y C} {S : Regs}

theorem split_res {Φ : Fam J K Y (ι × B)} : Split c Φ ↔ ∀ i, Split c (res i Φ) := by
  refine ⟨fun h i => ⟨fun T j hj => ?_, fun T j hj hs => ?_⟩, fun h => ⟨fun T j hj => ?_, fun T j hj hs => ?_⟩⟩
  · funext w b
    have := congrFun (congrFun (h.1 T j hj) w) (i, b)
    by_cases hT : j ∈ T <;> simp only [hT, if_true, if_false] at this ⊢ <;> exact this
  · funext w b; exact congrFun (congrFun (h.2 T j hj hs) w) (i, b)
  · funext w b
    have := congrFun (congrFun ((h b.1).1 T j hj) w) b.2
    by_cases hT : j ∈ T <;> simp only [hT, if_true, if_false] at this ⊢ <;> exact this
  · funext w b; exact congrFun (congrFun ((h b.1).2 T j hj hs) w) b.2
theorem agree_res {Φ₁ Φ₀ : Fam J K Y (ι × B)} : Agree c₁ c₀ Φ₁ Φ₀ ↔ ∀ i, Agree c₁ c₀ (res i Φ₁) (res i Φ₀) :=
  ⟨fun h i T k y₁ y₀ a b d => funext fun x => congrFun (h T k y₁ y₀ a b d) (i, x),
    fun h T k y₁ y₀ a b d => funext fun x => congrFun (h x.1 T k y₁ y₀ a b d) x.2⟩
theorem good_res {Φ : Fam J K Y (ι × B)} : Good c Φ ↔ ∀ i, Good c (res i Φ) :=
  ⟨fun h i => ⟨split_res.1 h.1 i, fun T k => funext fun w => funext fun b => congrFun (congrFun (h.2.1 T k) w) (i, b),
      fun T w k => funext fun b => congrFun (h.2.2.1 T w k) (i, b), agree_res.1 h.2.2.2 i⟩,
    fun h => ⟨split_res.2 fun i => (h i).1, fun T k => funext fun w => funext fun b => congrFun (congrFun ((h b.1).2.1 T k) w) b.2,
      fun T w k => funext fun b => congrFun ((h b.1).2.2.1 T w k) b.2, agree_res.2 fun i => (h i).2.2.2⟩⟩
theorem agree_app {Φ₁ Φ₀ : Fam J K Y B} (O : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) (h : Agree c₁ c₀ Φ₁ Φ₀) :
    Agree c₁ c₀ (app (fun _ => O) Φ₁) (app (fun _ => O) Φ₀) := fun T k y₁ y₀ a b d => congrArg O (h T k y₁ y₀ a b d)

abbrev Fiber (S : Regs) := (Fin S.K → S.V) × S.W
def back (l : Finset (Fin S.K)) (u : Fin S.K → S.V) : Fiber S ≃ Fiber S where
  toFun β := (fun i => if i ∈ l then β.1 i - u i else β.1 i, β.2)
  invFun β := (fun i => if i ∈ l then β.1 i + u i else β.1 i, β.2)
  left_inv β := Prod.ext (funext fun i => by by_cases h : i ∈ l <;> simp [h]) rfl
  right_inv β := Prod.ext (funext fun i => by by_cases h : i ∈ l <;> simp [h]) rfl
/-- Adds u i to the answer of each slot i of l. -/
def mv (l : Finset (Fin S.K)) (u : Fin S.K → S.V) : (Fiber S → ℂ) →ₗ[ℂ] (Fiber S → ℂ) := LinearMap.funLeft ℂ ℂ (back l u)
theorem mv_shrinks (l : Finset (Fin S.K)) (u : Fin S.K → S.V) : Shrinks (mv l u) := fun v =>
  le_of_eq ((back l u).sum_comp fun β => ‖v β‖ ^ 2)
theorem mv_congr {l : Finset (Fin S.K)} {u u' : Fin S.K → S.V} (h : ∀ i ∈ l, u i = u' i) : mv l u = mv l u' := by
  have : back l u = back l u' := Equiv.ext fun β => Prod.ext (funext fun i => by
    by_cases e : i ∈ l
    · simp [back, e, h i e]
    · simp [back, e]) rfl
  unfold mv; rw [this]
theorem mv_mv {A A' : Finset (Fin S.K)} (h : ∀ i ∈ A, i ∉ A') (u : Fin S.K → S.V) (v : Fiber S → ℂ) :
    mv A u (mv A' u v) = mv (A' ∪ A) u v := by
  funext β
  refine congrArg v (Prod.ext (funext fun i => ?_) rfl)
  by_cases e : i ∈ A
  · simp [back, e, h i e]
  · by_cases e' : i ∈ A' <;> simp [back, e, e']
variable (l : Finset (Fin S.K)) (ad : S.X → Option (J × K))
/-- The slots whose routine names the address a. -/
def slots (σ : Fin S.K → S.X) (a : Option J) : Finset (Fin S.K) := l.filter fun i => (ad (σ i)).map Prod.fst = a
theorem fold_mv (σ : Fin S.K → S.X) (u : Fin S.K → S.V) (v : Fiber S → ℂ) (L : List J) (hL : L.Nodup) :
    ∀ A : Finset (Fin S.K), (∀ i ∈ A, ∀ j ∈ L, i ∉ slots l ad σ (some j)) →
    L.foldl (fun x j => mv (slots l ad σ (some j)) u x) (mv A u v) =
      mv (A ∪ l.filter fun i => ∃ j ∈ L, (ad (σ i)).map Prod.fst = some j) u v := by
  induction L with
  | nil => intro A _; simp
  | cons j L ih =>
    intro A hA
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    rw [List.foldl_cons, mv_mv (fun i hi hi' => hA i hi' j (by simp) hi), ih hL]
    · congr 2; ext i; simp [slots, and_or_left]
    · intro i hi j' hj' h
      rcases mem_union.1 hi with hi | hi
      · exact hA i hi j' (by simp [hj']) h
      · have e := (mem_filter.1 hi).2.symm.trans (mem_filter.1 h).2
        exact hj (Option.some.inj e ▸ hj')
theorem slots_sum (σ : Fin S.K → S.X) : ∑ j, (slots l ad σ (some j)).card ≤ l.card := by
  simp only [slots, card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun i _ => ?_
  rcases (ad (σ i)).map Prod.fst with _ | j <;> simp
variable (v : (J → K) × Y → S.X → S.V) (v₀ : S.X → S.V)
/-- The value at x reads the key and the cell that x names. -/
def Valued (c : Ctx J K Y C) : Prop := ∀ x, (ad x = none → ∀ w, v w x = v₀ x) ∧ ∀ j κ, ad x = some (j, κ) → Tests c j κ (v · x) (v₀ x)
def atR (σ : Fin S.K → S.X) (j : J) : Maps J K Y (Fiber S) (Fiber S) := fun w => mv (slots l ad σ (some j)) fun i => v w (σ i)
def at₀ (σ : Fin S.K → S.X) (a : Option J) := mv (slots l ad σ a) fun i => v₀ (σ i)
def layerR (c : Ctx J K Y C) (Φ : Fam J K Y S.Basis) : Fam J K Y S.Basis := fun T w β =>
  foldR c (atR l ad v β.1) univ.toList (app (fun _ => at₀ l ad v₀ β.1 none) (res β.1 Φ)) T w β.2
def layerI (c : Ctx J K Y C) (Φ : Fam J K Y S.Basis) : Fam J K Y S.Basis := fun T w β =>
  foldI c (fun j => (slots l ad β.1 (some j)).card) (atR l ad v β.1) (fun j => at₀ l ad v₀ β.1 (some j)) univ.toList
    (app (fun _ => at₀ l ad v₀ β.1 none) (res β.1 Φ)) T w β.2
theorem res_layerR (σ) (Φ : Fam J K Y S.Basis) : res σ (layerR l ad v v₀ c Φ) =
    foldR c (atR l ad v σ) univ.toList (app (fun _ => at₀ l ad v₀ σ none) (res σ Φ)) := rfl
theorem res_layerI (σ) (Φ : Fam J K Y S.Basis) : res σ (layerI l ad v v₀ c Φ) =
    foldI c (fun j => (slots l ad σ (some j)).card) (atR l ad v σ) (fun j => at₀ l ad v₀ σ (some j)) univ.toList
      (app (fun _ => at₀ l ad v₀ σ none) (res σ Φ)) := rfl
variable {ad v v₀}
theorem slot_named {σ : Fin S.K → S.X} {j : J} {i} (h : i ∈ slots l ad σ (some j)) : ∃ κ, ad (σ i) = some (j, κ) := by
  have := (mem_filter.1 h).2
  rcases e : ad (σ i) with _ | ⟨j', κ⟩ <;> simp [e] at this
  exact ⟨κ, by rw [this]⟩
theorem at_reads (h : Valued ad v v₀ c) (σ : Fin S.K → S.X) (j : J) :
    Reads c j (slots l ad σ (some j)).card (atR l ad v σ j) (at₀ l ad v₀ σ (some j)) := by
  refine ⟨fun _ => mv_shrinks _ _, mv_shrinks _ _, ⟨(slots l ad σ (some j)).image fun i =>
    ((ad (σ i)).map Prod.snd).getD (Classical.arbitrary K), card_image_le, fun w hw => mv_congr fun i hi => ?_⟩,
    fun w w' e e' => mv_congr fun i hi => ?_⟩
  · obtain ⟨κ, hk⟩ := slot_named l hi
    exact ((h _).2 j κ hk).1 w fun e => hw (mem_image.2 ⟨i, hi, by simp [hk, e]⟩)
  · obtain ⟨κ, hk⟩ := slot_named l hi
    exact ((h _).2 j κ hk).2 w w' e e'
theorem layer_keeps (kp : Keeps) (hc : c.Ok) (h : Valued ad v v₀ c) (Φ : Fam J K Y S.Basis) :
    (Split c Φ → Split c (layerR l ad v v₀ c Φ)) ∧ (Good c Φ → Good c (layerI l ad v v₀ c Φ)) ∧
      ∑ T, layerR l ad v v₀ c Φ T = fun w => shift l (v w) ((∑ T, Φ T) w) := by
  refine ⟨fun a => split_res.2 fun σ => ?_, fun a => good_res.2 fun σ => ?_, ?_⟩
  · rw [res_layerR]
    exact (fold_keeps kp hc (at_reads l h σ) _ _).1 (((kp Y J K C _ _ c _ hc).2.1 _).1 (split_res.1 a σ))
  · rw [res_layerI]
    exact (fold_keeps kp hc (at_reads l h σ) _ _).2.1 (((kp Y J K C _ _ c _ hc).2.1 _).2 (good_res.1 a σ))
  funext w ⟨σ, β⟩
  have e := congrFun (congrFun (fold_keeps kp hc (at_reads l h σ) univ.toList
    (app (fun _ => at₀ l ad v₀ σ none) (res σ Φ))).2.2 w) β
  have e₀ : (∑ T, app (fun _ => at₀ l ad v₀ σ none) (res σ Φ) T) w =
      mv (slots l ad σ none) (fun i => v w (σ i)) fun b => (∑ T, Φ T) w (σ, b) := by
    rw [← (mv_congr fun i hi => ((h _).1 (by simpa using (mem_filter.1 hi).2) w).symm :
      at₀ l ad v₀ σ none = mv (slots l ad σ none) fun i => v w (σ i))]
    simp only [Finset.sum_apply, app, ← map_sum]
    congr 1; funext b; simp only [Finset.sum_apply, res]
  have e₁ := fold_mv l ad σ (fun i => v w (σ i)) (fun b => (∑ T, Φ T) w (σ, b)) univ.toList univ.nodup_toList
    (slots l ad σ none) fun i hi j _ hj => by
      have := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2; cases this
  have e₂ : (slots l ad σ none ∪ l.filter fun i => ∃ j ∈ (univ : Finset J).toList, (ad (σ i)).map Prod.fst = some j) = l := by
    ext i
    rcases e : ad (σ i) with _ | ⟨j, κ⟩ <;> simp [slots, e]
  rw [e₀] at e
  rw [e₂] at e₁
  refine Eq.trans ?_ (e.trans ((congrFun e₁ β).trans rfl))
  simp only [Finset.sum_apply]; rfl
theorem layer_agg (a : Address) (kp : Keeps) (hc : c.Ok) (h : Valued ad v v₀ c) {Φ Φ' : Fam J K Y S.Basis} (s : Split c Φ)
    (g : Good c Φ') : Agg c.ok c.ok (bs K l.card) Φ Φ' (layerR l ad v v₀ c Φ) (layerI l ad v v₀ c Φ') := by
  refine agg_of_res (bs_nonneg _) fun σ => ?_
  rw [res_layerR, res_layerI]
  have g₀ : Gain c.ok (fun _ => 0) (res σ Φ) (res σ Φ') _ _ :=
    gain_app (fun _ => le_rfl) (O := fun _ => at₀ l ad v₀ σ none) fun _ => mv_shrinks _ _
  have g₁ := fold_gain a kp hc (at_reads l h σ) univ.toList univ.nodup_toList _ _
    (((kp Y J K C _ _ c _ hc).2.1 (at₀ l ad v₀ σ none)).1 (split_res.1 s σ))
    (((kp Y J K C _ _ c _ hc).2.1 (at₀ l ad v₀ σ none)).2 (good_res.1 g σ))
  refine (g₀.trans g₁ (fun i => by split_ifs; exacts [bs_nonneg _, le_rfl]) fun _ => Or.inl rfl).agg (bs_nonneg _) ?_
  simp only [Pi.add_apply, zero_add, mem_toList, mem_univ, if_true, bs_sq, ← sum_div, ← mul_sum]
  have : ∑ j, ((slots l ad σ (some j)).card : ℝ) ≤ l.card := by exact_mod_cast slots_sum l ad σ
  gcongr
theorem layer_twin (kp : Keeps) (tw : Twinned) (h₁ : c₁.Ok) (h₀ : c₀.Ok) (hm : Match c₁ c₀) (h : Valued ad v v₀ c₁)
    {Φ₁ Φ₀ : Fam J K Y S.Basis} (g₁ : Good c₁ Φ₁) (g₀ : Good c₀ Φ₀) (a : Agree c₁ c₀ Φ₁ Φ₀) :
    Agree c₁ c₀ (layerI l ad v v₀ c₁ Φ₁) (layerI l ad v v₀ c₀ Φ₀) := by
  refine agree_res.2 fun σ => ?_
  rw [res_layerI, res_layerI]
  exact fold_twin kp tw h₁ h₀ hm (at_reads l h σ) _ _ _
    (((kp Y J K C _ _ c₁ _ h₁).2.1 _).2 (good_res.1 g₁ σ)) (((kp Y J K C _ _ c₀ _ h₀).2.1 _).2 (good_res.1 g₀ σ))
    (agree_app _ (agree_res.1 a σ))
end Quantum.Opened

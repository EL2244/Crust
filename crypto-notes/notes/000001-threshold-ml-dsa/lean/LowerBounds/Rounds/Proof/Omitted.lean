import LowerBounds.Rounds.Statement.Search
import LowerBounds.Common.Average
/-! The omitted query: exchange the values of two rows at one point. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {L W Y O : Type} (hon : L → Prop) (R R₁ R' : W → Y) (w : W)

/-- If no honest party queries `w`, a run that is pinned to the true value at `w` is the true run. -/
theorem pinned_eq (h1 : ∀ x, x ≠ w → R₁ x = R x) : ∀ P : Tree L W Y O, (∀ l, hon l → (w, l) ∉ P.tr R) →
    pinned hon R₁ w (R w) P = P.run R
  | .ret _, _ => rfl
  | .ask l x k, h => by
    have hx : (if ¬hon l ∧ x = w then R w else R₁ x) = R x := by
      split_ifs with hc
      · rw [hc.2]
      · refine h1 x fun e => hc ⟨fun hl => h l hl ?_, e⟩
        simp [Tree.tr, e]
    rw [pinned, hx, Tree.run]
    exact pinned_eq h1 _ fun l' hl' hm => h l' hl' (by simp [Tree.tr, hm])

/-- If no honest party queries `w`, some guess makes the forger's run on the exchanged rows equal to the true run. -/
theorem redirect_eq : ∀ (P : Tree L W Y O) (q : ℕ), (P.tr R).countP (fun e => ¬hon e.2) ≤ q →
    (∀ l, hon l → (w, l) ∉ P.tr R) → ∃ t ≤ q, ∀ R₁ R' : W → Y, (∀ x, x ≠ w → R₁ x = R x) → R' w = R w →
      redirect hon R₁ R' t P = P.run R
  | .ret _, _, _, _ => ⟨0, Nat.zero_le _, fun _ _ _ _ => rfl⟩
  | .ask l x k, q, hq, h => by
    have hk : ∀ l', hon l' → (w, l') ∉ (k (R x)).tr R := fun l' hl' hm => h l' hl' (by simp [Tree.tr, hm])
    by_cases hl : hon l
    · have hx : x ≠ w := fun e => h l hl (by simp [Tree.tr, e])
      obtain ⟨t, ht, H⟩ := redirect_eq (k (R x)) q (by simpa [Tree.tr, hl] using hq) hk
      refine ⟨t, ht, fun R₁ R' h1 h2 => ?_⟩
      cases t <;> simp only [redirect, if_pos hl, h1 x hx, Tree.run] <;> exact H R₁ R' h1 h2
    · by_cases hx : x = w
      · refine ⟨0, Nat.zero_le _, fun R₁ R' h1 h2 => ?_⟩
        subst hx
        simp only [redirect, if_neg hl, h2, Tree.run]
        exact pinned_eq hon R R₁ x h1 _ hk
      · have hq' : ((k (R x)).tr R).countP (fun e => ¬hon e.2) + 1 ≤ q := by simpa [Tree.tr, hl] using hq
        obtain ⟨t, ht, H⟩ := redirect_eq (k (R x)) (q - 1) (by omega) hk
        refine ⟨t + 1, by omega, fun R₁ R' h1 h2 => ?_⟩
        simp only [redirect, if_neg hl, h1 x hx, Tree.run]
        exact H R₁ R' h1 h2

/-- An output lands at one point at most. -/
theorem Format.Lands.unique {C Z : Type} {F : Format W Y C Z} {R : W → Y} {o : Option (Y × Z)} {w w' : W}
    (h : F.Lands R o w) (h' : F.Lands R o w') : w = w' := by
  obtain ⟨z, ho, hc⟩ := h
  obtain ⟨z', ho', hc'⟩ := h'
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj (ho.symm.trans ho'))
  rw [← e1, ← e2] at hc'
  exact Option.some.inj (hc.symm.trans hc')

theorem omitted_query_proof : OmittedQuery := by
  intro L W Y C Z _ _ _ F hon P q hq
  -- Exchange the values of the two rows at w.
  let sw : W → (W → Y) × (W → Y) → (W → Y) × (W → Y) := fun w x => (update x.1 w (x.2 w), update x.2 w (x.1 w))
  have hsw : ∀ w, Involutive (sw w) := fun w x => by simp [sw]
  let Win : ℕ → W → (W → Y) × (W → Y) → Prop := fun t w x => F.Lands x.2 (redirect hon x.1 x.2 t P) w
  calc pr (fun R : W → Y => ∃ w, F.Lands R (P.run R) w ∧ ∀ l, hon l → (w, l) ∉ P.tr R)
      = pr (fun x : (W → Y) × (W → Y) => ∃ w, F.Lands x.1 (P.run x.1) w ∧ ∀ l, hon l → (w, l) ∉ P.tr x.1) := by
        rw [pr_eq, pr_eq]
        exact (avg_fst (β := W → Y) fun R => ind (∃ w, F.Lands R (P.run R) w ∧ ∀ l, hon l → (w, l) ∉ P.tr R)).symm
    _ ≤ pr (fun x => ∃ t ∈ range (q + 1), ∃ w ∈ (univ : Finset W), Win t w (sw w x)) := by
        refine pr_mono ?_
        rintro ⟨R, R'⟩ ⟨w, ⟨z, ho, hc⟩, hh⟩
        obtain ⟨t, ht, H⟩ := redirect_eq hon R w P q (hq R) hh
        refine ⟨t, mem_range.2 (by omega), w, mem_univ _, z, ?_, ?_⟩
        · simp only [sw, update_self]
          rw [H _ _ (fun x hx => update_of_ne hx _ _) (update_self ..)]; exact ho
        · simpa only [sw, update_self] using hc
    _ ≤ ∑ t ∈ range (q + 1), ∑ w, pr (fun x => Win t w (sw w x)) :=
        (pr_exists_le _ _).trans (sum_le_sum fun t _ => pr_exists_le _ _)
    _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        have : ∀ w, pr (fun x => Win t w (sw w x)) = avg fun x => ind (Win t w x) := fun w => by
          rw [pr_eq]; exact avg_bij (hsw w).bijective fun x => ind (Win t w x)
        simp only [this]
        rw [← avg_sum, pr_eq]
        exact avg_mono fun x => sum_ind_le _ _ (fun w _ h => ⟨w, h⟩) fun w _ w' _ h h' => h.unique h'

end LowerBounds.Rounds

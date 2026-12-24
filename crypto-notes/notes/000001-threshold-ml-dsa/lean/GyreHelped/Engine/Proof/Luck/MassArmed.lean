import GyreHelped.Engine.Proof.Luck.MassBatch
import GyreHelped.Engine.Proof.Luck.Parts
/-! # What an armed view gives

An armed view has an echo `W` that every honest helper made. Every take and every round of shows of the view lies in `W`, each list
of the view lies in `W` or is forced, and a list right after a coin lies in `W` (`Batch.Armed.split`). Also: the budget of a coin
node is the same in two batches whose circuits have one skeleton (`budget_eq`), and `soundBad` keeps to it (`card_soundBad`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup} {κ : ℕ}

theorem takesIn_append (V W : List (Input κ)) : takesIn (V ++ W) = takesIn V + takesIn W := by
  simp [takesIn, List.filter_append]
theorem takesIn_le {V W : List (Input κ)} (h : V <+: W) : takesIn V ≤ takesIn W := by
  obtain ⟨U, rfl⟩ := h
  rw [takesIn_append]; omega
theorem takesIn_eq_zero {U : List (Input κ)} (h : ∀ e ∈ U, ¬ Free e) : takesIn U = 0 := by
  unfold takesIn
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> simp_all [Free]

/-- An input of `W ++ [echoed] ++ U` other than an echo lies in `W` or in `U`. -/
theorem prefix_split {W U T : List (Input κ)} {e : Input κ} (h : T ++ [e] <+: W ++ [.echoed] ++ U) (he : e ≠ .echoed) :
    T ++ [e] <+: W ∨ ∃ U₀, T = W ++ [.echoed] ++ U₀ ∧ U₀ ++ [e] <+: U := by
  by_cases h1 : (T ++ [e]).length ≤ W.length
  · exact .inl (List.prefix_of_prefix_length_le h ((List.prefix_append _ _).trans (List.prefix_append _ _)) h1)
  right
  have h2 : W ++ [.echoed] <+: T ++ [e] :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) h (by simp at h1 ⊢; omega)
  rcases List.prefix_concat_iff.1 h2 with h3 | ⟨U₀, rfl⟩
  · exact absurd (List.singleton_inj.1 (List.append_inj' h3 rfl).2).symm he
  · exact ⟨U₀, rfl, (List.prefix_append_right_inj (W ++ [.echoed])).1 (by simpa using h)⟩

theorem forcedAt_not_free {b : Fin p.M} {c : Plan κ Fq Unit} {e : Input κ} (h : Batch.ForcedAt b c e) : ¬ Free e := by
  cases c <;> cases e <;> first | exact h.elim | exact id

/-- **What an armed view gives.** -/
theorem Batch.Armed.split {B : Batch p κ} {V : List (Input κ)} {t : Tag} (h : B.Armed V t) : ∃ W, B.echoed W ∧ W <+: V ∧
    takesIn W = takesIn V ∧ (∀ X, Cut X → X <+: V → X <+: W) ∧
    (∀ T ps, T ++ [.listed ps] <+: V → T ++ [.listed ps] <+: W ∨ B.Forced T (.listed ps)) ∧
    (∀ T r ps, T ++ [.coin r] ++ [.listed ps] <+: V → T ++ [.coin r] ++ [.listed ps] <+: W) ∧
    ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∃ k, f V = .coin t k := by
  obtain ⟨W, U, rfl, hW, hF, hL, ⟨b, hb, hf⟩, hc⟩ := h
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
  have free : ∀ U₀ e, U₀ ++ [e] <+: U → ¬ Free e := fun U₀ e h => forcedAt_not_free (hF U₀ e h b hb f hf)
  refine ⟨W, hW, (List.prefix_append _ _).trans (List.prefix_append _ _), ?_, ?_, fun T ps h => ?_, fun T r ps h => ?_, hc⟩
  · rw [takesIn_append, takesIn_append, takesIn_eq_zero (U := U) fun e he => ?_]
    · rfl
    · obtain ⟨U₀, U₁, rfl⟩ := List.append_of_mem he
      exact free U₀ e ⟨U₁, by simp⟩
  · rintro _ ⟨X, e, rfl, he⟩ h
    rcases prefix_split h (by rintro rfl; exact he) with h | ⟨U₀, -, h⟩
    exacts [h, (free U₀ e h he).elim]
  · rcases prefix_split h (by simp) with h' | ⟨U₀, rfl, h'⟩
    exacts [.inl h', .inr (hF U₀ _ h')]
  · rcases prefix_split h (by simp) with h' | ⟨U₀, e, h'⟩
    · exact h'
    rcases List.eq_nil_or_concat' U₀ with rfl | ⟨U₁, x, rfl⟩
    · rw [List.append_nil] at e
      cases List.singleton_inj.1 (List.append_inj' e rfl).2
    · rw [← List.append_assoc] at e
      obtain rfl := List.singleton_inj.1 (List.append_inj' e rfl).2
      exact (hL _ ps r (.inl h') (by simp)).elim

/-! ## Budgets -/

theorem map_map {S S' S'' α β γ : Type} (f : S → S') (g : α → β) (f' : S' → S'') (g' : β → γ) (c : Plan κ S α) :
    (c.map f g).map f' g' = c.map (f' ∘ f) (g' ∘ g) := by
  induction c with
  | deal r n k ih => simp only [Plan.map, ih]
  | «show» v k ih =>
    simp only [Plan.map, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun y _ => by simp [Show.map, List.map_map]
  | echo k ih => simp only [Plan.map, ih]
  | take k ih => simp only [Plan.map, ih]
  | list v k ih => simp only [Plan.map, ih, List.map_map]; rfl
  | coin t k ih => simp only [Plan.map, ih]
  | sealed v k ih => simp only [Plan.map, ih, List.map_map]; rfl
  | pass a => rfl
  | stop => rfl
theorem budget_map {S S' α β : Type} (f : S → S') (g : α → β) (c : Plan κ S α) (m : ℕ) : (c.map f g).budget m = c.budget m := by
  cases c with
  | coin t k => rcases t with (_ | i) | _ | _ <;> rfl
  | _ => rfl
/-- Two batches whose circuits have one skeleton have the same budget at each view. -/
theorem budget_eq (hK : Check.Natural) {g : Geometry} {S S' α α' β : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S']
    [Module Fq S'] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (pub' : (Fin g.κ → Fq) →ₗ[Fq] S') (n nC : ℕ) (τ σ : ℕ → S) (τ' σ' : ℕ → S')
    (c : Circ g.κ S α) (c' : Circ g.κ S' α') (r : α → β) (r' : α' → β)
    (h : c.map (0 : S →ₗ[Fq] Unit) r = c'.map (0 : S' →ₗ[Fq] Unit) r') (V : List (Input g.κ)) (m : ℕ) :
    ((batch g pub n nC τ σ c).run V).budget m = ((batch g pub' n nC τ' σ' c').run V).budget m := by
  rw [← budget_map (0 : S →ₗ[Fq] Unit) r, ← budget_map (0 : S' →ₗ[Fq] Unit) r', ← Plan.run_map, ← Plan.run_map, hK, hK, h]
  congr 3 <;> exact Subsingleton.elim _ _
/-- The chosen bad sets keep to the budgets of the check's soundness. -/
theorem card_soundBad (hS : Check.Sound) (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type}
    (c : Circ g.κ (Fin g.κ → Fq) α) (V : List (Input g.κ)) :
    #(soundBad g n nC τ τ' c V) ≤ ((batch g LinearMap.id n nC τ τ' c).run V).budget (showCount V) :=
  (epsilon_spec (hS g n nC τ τ' c)).1 V
end GyreHelped.Engine.Luck

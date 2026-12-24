import RimeCapped.Proof.Front.Below
import RimeCapped.Proof.Basics
import RimeCapped.Proof.BasicsGrid
/-! # Secrets drawn anew, chances of hits and guesses, and pads -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β γ δ : Type} {i : Fin ρ.T} {A : Mat} {c k n N Q : ℕ} {t : St ρ} {T : Table D} {z : Spot ρ}

/-! ## Secrets drawn anew -/
theorem mean_secret (g : Secret ρ → ℝ≥0∞) : mean (secret D A) g = mean (unif Seed) fun fresh => mean (unif Dig) fun tk =>
    mean (unif Seed) fun sd => mean (unif Seed) fun sd' => mean (each ρ.K fun _ => D.laws.nonce A) fun y =>
      mean (unif (Fin ρ.K → ρ.Fine)) fun fine => g ⟨fresh, tk, sd, sd', y, fine⟩ := by
  simp only [secret, mean_bind', mean_pure']
theorem mean_hidden_succ (g : Hidden ρ → ℝ≥0∞) :
    mean (hidden D A (c + 1)) g = mean (hidden D A c) fun ω => mean (secret D A) fun σ => g (update ω c σ) := by
  simp only [hidden, mean_bind, mean_map]
theorem redraw (hk : k < c) (ξ : PMF β) (set : Secret ρ → β → Secret ρ) (h : ((secret D A).bind fun σ => ξ.map (set σ)) = secret D A)
    (g : Hidden ρ → ℝ≥0∞) : mean (hidden D A c) g = mean ξ fun v => mean (hidden D A c) fun ω => g (update ω k (set (ω k) v)) := by
  induction c generalizing g with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ c ih =>
    simp only [mean_hidden_succ]
    rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk'
    · simp only [update_self, update_idem]
      rw [mean_comm ξ]
      refine congrArg _ (funext fun ω => ?_)
      conv_lhs => rw [← h]
      rw [mean_bind, mean_comm ξ]; simp only [mean_map]
    · rw [ih hk']
      simp only [update_of_ne hk'.ne, update_comm hk'.ne]
theorem mean_comm₂ (p : PMF α) (q : PMF β) (r : PMF γ) (f : α → β → γ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean r fun c => f a b c) = mean r fun c => mean p fun a => mean q fun b => f a b c := by
  rw [mean_comm r p]; exact congrArg _ (funext fun a => mean_comm _ _ _)
theorem mean_comm₃ (p : PMF α) (q : PMF β) (r : PMF γ) (s : PMF δ) (f : α → β → γ → δ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean r fun c => mean s fun d => f a b c d) =
      mean s fun d => mean p fun a => mean q fun b => mean r fun c => f a b c d := by
  rw [mean_comm s p]; exact congrArg _ (funext fun a => mean_comm₂ _ _ _ _)
theorem redraw_open (hk : k < c) (g : Hidden ρ → ℝ≥0∞) : mean (hidden D A c) g = mean (unif Seed) fun sd =>
    mean (each ρ.K fun _ => D.laws.nonce A) fun y => mean (hidden D A c) fun ω => g (update ω k { ω k with sd := sd, y := y }) := by
  rw [redraw hk (unif Seed) (fun σ v => { σ with sd := v }) (ext_mean fun F => ?_)]
  · refine congrArg _ (funext fun sd => ?_)
    rw [redraw hk (each ρ.K fun _ => D.laws.nonce A) (fun σ v => { σ with y := v }) (ext_mean fun F => ?_)]
    · simp only [update_self, update_idem]
    · simp only [mean_bind, mean_map, mean_secret, mean_const]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      exact mean_comm _ _ _
  · simp only [mean_bind, mean_map, mean_secret, mean_const]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_comm₃ _ _ _ _ _))
/-- Some pads are a uniform string less a fixed value, and the others stay. -/
def mix (s : Fin ρ.K → Option ρ.Fine) : (Fin ρ.K → ρ.Fine) × (Fin ρ.K → ρ.Fine) ≃ (Fin ρ.K → ρ.Fine) × (Fin ρ.K → ρ.Fine) where
  toFun w := (fun j => (s j).elim (w.1 j) fun x => w.2 j - x, fun j => (s j).elim (w.2 j) fun _ => w.1 j)
  invFun w := (fun j => (s j).elim (w.1 j) fun _ => w.2 j, fun j => (s j).elim (w.2 j) fun x => w.1 j + x)
  left_inv w := by ext j : 2 <;> dsimp only <;> cases s j <;> simp
  right_inv w := by ext j : 2 <;> dsimp only <;> cases s j <;> simp
theorem redraw_refine (hk : k < c) (s : Fin ρ.K → Option ρ.Fine) (g : Hidden ρ → ℝ≥0∞) : mean (hidden D A c) g =
    mean (unif (Fin ρ.K → ρ.Fine)) fun v => mean (hidden D A c) fun ω =>
      g (update ω k { ω k with fine := fun j => (s j).elim ((ω k).fine j) fun x => v j - x }) := by
  refine redraw hk (unif (Fin ρ.K → ρ.Fine)) (fun σ v => { σ with fine := fun j => (s j).elim (σ.fine j) fun x => v j - x }) (ext_mean fun F => ?_) g
  simp only [mean_bind, mean_map, mean_secret]
  refine congrArg _ (funext fun x₁ => congrArg _ (funext fun x₂ => congrArg _ (funext fun x₃ => congrArg _ (funext fun x₄ =>
    congrArg _ (funext fun x₅ => ?_)))))
  have := mean_unif_equiv (mix s) fun w => F ⟨x₁, x₂, x₃, x₄, x₅, w.1⟩
  simp only [mean_unif_prod, mean_const] at this
  exact this
theorem redraw_reveal (hk : k < c) (g : Hidden ρ → ℝ≥0∞) : mean (hidden D A c) g = mean (unif Seed) fun sd =>
    mean (unif (Fin ρ.K → ρ.Fine)) fun v => mean (hidden D A c) fun ω => g (update ω k { ω k with sd' := sd, fine := v }) := by
  rw [redraw hk (unif Seed) (fun σ v => { σ with sd' := v }) (ext_mean fun F => ?_)]
  · refine congrArg _ (funext fun sd => ?_)
    rw [redraw hk (unif (Fin ρ.K → ρ.Fine)) (fun σ v => { σ with fine := v }) (ext_mean fun F => ?_)]
    · simp only [update_self, update_idem]
    · simp only [mean_bind, mean_map, mean_secret, mean_const]
  · simp only [mean_bind, mean_map, mean_secret, mean_const]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_comm₂ _ _ _ _)))

/-! ## Chances -/
theorem mean_seed_eq (x : Seed) : mean (unif Seed) (fun s => ind (x = s)) = (2 ^ 384)⁻¹ := by
  simp only [eq_comm (a := x)]; rw [mean_ind_eq, unif_apply, card_Seed]
theorem mean_dig_eq (x : Dig) : mean (unif Dig) (fun s => ind (x = s)) = (2 ^ 512)⁻¹ := by
  simp only [eq_comm (a := x)]; rw [mean_ind_eq, unif_apply, card_Dig]
theorem mean_hides (gid : Option Dig) (u : Rec ρ) (z : Spot ρ) : mean (secret D A) (fun σ => ind (Hides i gid σ u z)) ≤ (2 ^ 384)⁻¹ := by
  have tk (x : Dig) : mean (secret D A) (fun σ => ind (x = σ.tk)) ≤ (2 ^ 384)⁻¹ := by
    simp only [mean_secret, mean_const, mean_dig_eq]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  have sd (x : Seed) : mean (secret D A) (fun σ => ind (x = σ.sd)) ≤ (2 ^ 384)⁻¹ := by simp only [mean_secret, mean_const, mean_seed_eq, le_refl]
  have sd' (x : Seed) : mean (secret D A) (fun σ => ind (x = σ.sd')) ≤ (2 ^ 384)⁻¹ := by simp only [mean_secret, mean_const, mean_seed_eq, le_refl]
  have none : mean (secret D A) (fun _ => ind False) ≤ (2 ^ 384)⁻¹ := by simp
  rcases z with y | (_ | _ | _ | _ | _ | _ | _) | d
  · exact none
  · simp only [Hides, mean_secret, mean_const, mean_seed_eq, le_refl]
  · exact tk _
  · exact (mean_ind_mono _ fun σ _ h => h.2.2.1).trans (sd _)
  · exact (mean_ind_mono _ fun σ _ h => h.2.2.1).trans (sd' _)
  · exact none
  · exact (mean_ind_mono _ fun σ _ h => h.1).trans (sd _)
  · exact tk _
  · exact none
theorem mean_keyed (hz : ∀ d, z ≠ .inr (.inr d)) (hN : t.count ≤ N) :
    mean (hidden D A t.count) (fun ω => ind (Keyed i t ω z)) ≤ guess N := by
  calc _ ≤ mean (hidden D A t.count) fun ω => ind (∃ k ∈ range t.count, Hides i t.gid (ω k) (t.log k) z) :=
        mean_ind_mono _ fun ω _ h => h.elim (fun ⟨d, e⟩ => absurd e (hz d)) fun ⟨k, hk, e⟩ => ⟨k, mem_range.2 hk, e⟩
    _ ≤ ∑ k ∈ range t.count, mean (hidden D A t.count) fun ω => ind (Hides i t.gid (ω k) (t.log k) z) := mean_ind_exists_le ..
    _ ≤ ∑ _k ∈ range t.count, (2 ^ 384 : ℝ≥0∞)⁻¹ := sum_le_sum fun k hk => by
        rw [redraw (mem_range.1 hk) (secret D A) (fun _ v => v) (ext_mean fun F => by simp only [mean_bind, mean_map, mean_const])]
        simp only [update_self, mean_const]
        exact mean_hides _ _ _
    _ ≤ guess N := by rw [sum_const, card_range, nsmul_eq_mul, guess, div_eq_mul_inv]; gcongr
/-- The values that the cells of the table and the first c secrets name. -/
theorem encard_named (hT : Tab.size T ≤ Q) (hN : c ≤ N) (f : Spot ρ → Option α) (g : ℕ → α) :
    {x | (∃ z, T z ≠ none ∧ f z = some x) ∨ ∃ k < c, x = g k}.encard ≤ (Q + N : ℕ) := by
  rw [Set.setOf_or, Nat.cast_add]
  refine (Set.encard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← (Option.some_injective α).injOn.encard_image]
    refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le f (Tab.dom T)).trans hT)
    rintro _ ⟨x, ⟨z, hz, e⟩, rfl⟩
    exact ⟨z, hz, e⟩
  · refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le g (range c : Finset ℕ)).trans ?_)
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, by simpa using hk, rfl⟩
    · rw [Set.encard_coe_eq_coe_finsetCard, card_range]; exact_mod_cast hN
theorem mean_padded {β : Type} [Fintype β] [Nonempty β] (short : PMF Bool) (S : Set Bytes) (m : ℕ) (hS : S.encard ≤ m) :
    mean (padded short β) (fun v => ind (List.ofFn v.1 ∈ S)) ≤ m / 2 ^ 512 := by
  simp only [padded, mean_bind', mean_pure', mean_const]
  rw [← card_Dig]
  exact mean_unif_set {x : Dig | List.ofFn x ∈ S} m
    (le_trans (Set.encard_le_encard_of_injOn (f := List.ofFn) (t := S) (fun _ h => h) List.ofFn_injective.injOn) hS)
theorem mean_hits (hT : Tab.size T ≤ Q) (hN : t.count ≤ N) (z : Spot ρ) : mean (oracle D z) (fun v => ind (Hits t T z v)) ≤ clash Q N := by
  have hS := encard_named hT hN (fun z' => (T z').bind (mark z')) fun k => ((t.log k).watch z).getD []
  set S := {x | (∃ z', T z' ≠ none ∧ (T z').bind (mark z') = some x) ∨ ∃ k < t.count, x = ((t.log k).watch z).getD []}
  have h (v : Val D z) (h : Hits t T z v) : ∃ m, mark z v = some m ∧ m ∈ S := by
    obtain ⟨m, e, ⟨z', v', e₁, e₂⟩ | ⟨k, hk, e'⟩⟩ := h
    · exact ⟨m, e, .inl ⟨z', by simp [e₁], by simp [e₁, e₂]⟩⟩
    · exact ⟨m, e, .inr ⟨k, hk, by simp [e']⟩⟩
  refine (mean_ind_mono _ fun v _ => h v).trans ?_
  rw [clash, ← Nat.cast_add]
  clear_value S
  clear h
  rcases z with y | (_ | _ | _ | _ | _ | _ | _) | d
  · simpa [mark, oracle] using mean_take_set 64 (by norm_num) S _ hS
  · simp [mark]
  · simp [mark]
  · exact (mean_ind_mono _ fun v _ ⟨m, e, h⟩ => (Option.some.inj e).symm ▸ h).trans (mean_padded D.short S _ hS)
  · exact (mean_ind_mono _ fun v _ ⟨m, e, h⟩ => (Option.some.inj e).symm ▸ h).trans (mean_padded D.short' S _ hS)
  all_goals simp [mark]

/-! ## Pads -/
theorem low_add (x y : ρ.Index) : low (x + y) = low x + low y := Row.low_add x y
theorem low_pad (x : ρ.Low) (y : Top) : low (pad x y) = x := Row.low_pad x y
theorem top_pad (x : ρ.Low) (y : Top) : top (pad x y) = y := Row.top_pad x y
theorem pad_low_top (x : ρ.Index) : pad (low x) (top x) = x := Row.pad_low_top x
theorem low_sub (x y : ρ.Index) : low (x - y) = low x - low y := Row.low_sub x y
/-- The pads against the vectors that are sent and the pads of the refinements. -/
def padsEquiv (A : Mat) (y : Fin ρ.K → Pair) : (Fin ρ.K → ρ.Index) × (Fin ρ.K → ρ.Fine) ≃ LowPads ρ × HighPads ρ where
  toFun w := (lowPads A w.1 y, highPads A w.1 y w.2)
  invFun w := (fun j => idx A (y j) + pad (w.1 j) (w.2 j).1, fun j => (w.2 j).2)
  left_inv w := by
    ext j : 2
    · simp only [lowPads, highPads, ← low_sub, pad_low_top, add_sub_cancel]
    · rfl
  right_inv w := by
    ext j : 2
    · simp only [lowPads, low_add, low_pad, add_sub_cancel_left]
    · simp only [highPads, add_sub_cancel_left, top_pad]
/-- Uniform pads give uniform vectors, whatever the nonces are. -/
theorem mean_pads (y : Fin ρ.K → Pair) (g : (Fin ρ.K → ρ.Index) → LowPads ρ → HighPads ρ → ℝ≥0∞) :
    (mean (unif (LowPads ρ)) fun p => mean (unif (HighPads ρ)) fun p' => g (fun j => idx A (y j) + pad (p j) (p' j).1) p p') =
      mean (unif (Fin ρ.K → ρ.Index)) fun s => mean (unif (Fin ρ.K → ρ.Fine)) fun f => g s (lowPads A s y) (highPads A s y f) := by
  have := mean_unif_congr (padsEquiv A y) fun w => g ((padsEquiv A y).symm w).1 w.1 w.2
  simp only [Equiv.symm_apply_apply, mean_unif_prod] at this
  exact this.symm

/-! ## Loops of draws -/
theorem each_map_law (p : PMF α) (f : Fin n → α → β) :
    each n (fun j => f j <$> p) = (fun w j => f j (w j)) <$> each n fun _ => p := by
  induction n with
  | zero => simp only [each_zero, map_pure]; exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    refine ext_mean fun g => ?_
    simp only [each_succ, ih, mean_bind', mean_map', mean_pure']
    refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg g (funext fun j => ?_)))
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
/-- Values that all passed have the law of draws given no failure. -/
theorem mean_every [Inhabited α] (p : PMF (Option α)) (g : Option (Fin n → α) → ℝ≥0∞) :
    mean (every <$> each n fun _ => p) g = mean (every <$> each n fun _ => p) fun o =>
      mean (each n fun _ => sure p) fun y => g (o.map fun _ => y) := by
  rw [mean_option, mean_option]
  simp only [Option.map_none, Option.map_some, mean_const]
  congr 1
  rw [ENNReal.tsum_mul_right, ← isSome_true, isSome_every_each, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [every_each_some, each_apply, ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_sure]
end RimeCapped.Mid

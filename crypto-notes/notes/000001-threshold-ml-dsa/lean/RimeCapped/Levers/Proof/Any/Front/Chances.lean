import RimeCapped.Levers.Proof.Any.Front.Tabs
import RimeCapped.Levers.Proof.Front.Redraw
/-! # Any T of N: chances of guesses, of hits and of old values -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (mean_secret redraw)
open RimeCapped.Mid (mean_seed_eq mean_dig_eq mean_padded)
variable {G : Sharing} {D : Draws G} {α β : Type} {A : Mat} {c N Q : ℕ} {t : St G} {T : Table D} {z : Spot G}

theorem mean_hides (gid : Option Dig) (u : Rec G) (z : Spot G) : mean (secret D.toDraws A) (fun σ => ind (Hides gid σ u z)) ≤ (2 ^ 384)⁻¹ := by
  have tk (x : Dig) : mean (secret D.toDraws A) (fun σ => ind (x = σ.tk)) ≤ (2 ^ 384)⁻¹ := by
    simp only [mean_secret, mean_const, mean_dig_eq]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  have sd (x : Seed) : mean (secret D.toDraws A) (fun σ => ind (x = σ.sd)) ≤ (2 ^ 384)⁻¹ := by
    simp only [mean_secret, mean_const, mean_seed_eq, le_refl]
  have sd' (x : Seed) : mean (secret D.toDraws A) (fun σ => ind (x = σ.sd')) ≤ (2 ^ 384)⁻¹ := by
    simp only [mean_secret, mean_const, mean_seed_eq, le_refl]
  have none : mean (secret D.toDraws A) (fun _ => ind False) ≤ (2 ^ 384)⁻¹ := by simp
  rcases z with y | c | d
  · exact none
  · cases c with
    | token => simp only [Hides, mean_secret, mean_const, mean_seed_eq, le_refl]
    | seeds | draw => exact tk _
    | low => exact (mean_ind_mono _ fun σ _ h => h.2.2.1).trans (sd _)
    | high => exact (mean_ind_mono _ fun σ _ h => h.2.2.1).trans (sd' _)
    | _ => exact none
  · exact none
theorem mean_covered (hs : t.Shape) (hz : ∀ d, z ≠ sealed d) (hN : t.count ≤ N) :
    mean (hidden D.toDraws A t.count) (fun ω => ind (Covered t ω z)) ≤ guess N := by
  calc _ ≤ mean (hidden D.toDraws A t.count) fun ω => ind (∃ u ∈ t.all.toFinset, Hides t.gid (ω u.run) u z) :=
        mean_ind_mono _ fun ω _ h => h.elim (fun ⟨d, e⟩ => absurd e (hz d)) fun ⟨u, hu, e⟩ => ⟨u, List.mem_toFinset.2 hu, e⟩
    _ ≤ ∑ u ∈ t.all.toFinset, mean (hidden D.toDraws A t.count) fun ω => ind (Hides t.gid (ω u.run) u z) := mean_ind_exists_le ..
    _ ≤ ∑ _u ∈ t.all.toFinset, (2 ^ 384 : ℝ≥0∞)⁻¹ := sum_le_sum fun u hu => by
        rw [redraw (hs.lt u (List.mem_toFinset.1 hu)) (secret D.toDraws A) (fun _ v => v)
          (ext_mean fun F => by simp only [mean_bind, mean_map, mean_const])]
        simp only [update_self, mean_const]
        exact mean_hides _ _ _
    _ ≤ guess N := by
        rw [sum_const, nsmul_eq_mul, guess, div_eq_mul_inv]; gcongr
        exact (List.toFinset_card_le _).trans (hs.length.trans hN)
/-- One of n cells of the hash with labels is hidden. -/
theorem mean_covered_some {n : ℕ} (hs : t.Shape) (c : Fin n → Cell G) (hN : t.count ≤ N) :
    mean (hidden D.toDraws A t.count) (fun ω => ind (∃ j, Covered t ω (cell (c j)))) ≤ n * guess N := by
  refine (mean_ind_mono _ fun ω _ ⟨j, h⟩ => (⟨j, mem_univ j, h⟩ : ∃ j ∈ univ, Covered t ω (cell (c j)))).trans ((mean_ind_exists_le ..).trans ?_)
  exact (sum_le_sum fun j _ => mean_covered hs (fun _ e => by cases e) hN).trans_eq (by simp)
/-- The values that the cells of the table and the entries of a list name. -/
theorem encard_named (hT : Tab.size T ≤ Q) {l : List β} (hN : l.length ≤ N) (f : Spot G → Option α) (g : β → α) :
    {x | (∃ z, T z ≠ none ∧ f z = some x) ∨ ∃ k ∈ l, x = g k}.encard ≤ (Q + N : ℕ) := by
  rw [Set.setOf_or, Nat.cast_add]
  refine (Set.encard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← (Option.some_injective α).injOn.encard_image]
    refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le f (Tab.dom T)).trans hT)
    rintro _ ⟨x, ⟨z, hz, e⟩, rfl⟩
    exact ⟨z, hz, e⟩
  · refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le g (l.toFinset : Finset β)).trans ?_)
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, by simpa using hk, rfl⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans hN
theorem mean_hits (hT : Tab.size T ≤ Q) (hN : t.all.length ≤ N) (z : Spot G) : mean (oracle D z) (fun v => ind (Hits t T z v)) ≤ clash Q N := by
  have hS := encard_named hT hN (fun z' => (T z').bind (mark z')) fun u => (u.watch z).getD []
  set S := {x | (∃ z', T z' ≠ none ∧ (T z').bind (mark z') = some x) ∨ ∃ u ∈ t.all, x = (u.watch z).getD []}
  have h (v : Val D z) (h : Hits t T z v) : ∃ m, mark z v = some m ∧ m ∈ S := by
    obtain ⟨m, e, ⟨z', v', e₁, e₂⟩ | ⟨k, hk, e'⟩⟩ := h
    · exact ⟨m, e, .inl ⟨z', by simp [e₁], by simp [e₁, e₂]⟩⟩
    · exact ⟨m, e, .inr ⟨k, hk, by simp [e']⟩⟩
  refine (mean_ind_mono _ fun v _ => h v).trans ?_
  rw [clash, ← Nat.cast_add]
  clear_value S
  clear h
  have dig : mean (unif Dig) (fun v => ind (List.ofFn v ∈ S)) ≤ (Q + N : ℕ) / 2 ^ 512 := by
    rw [← card_Dig]
    exact mean_unif_set {x : Dig | List.ofFn x ∈ S} _
      (le_trans (Set.encard_le_encard_of_injOn (f := List.ofFn) (t := S) (fun _ h => h) List.ofFn_injective.injOn) hS)
  rcases z with y | c | d
  · simpa [mark, oracle] using mean_take_set 64 (by norm_num) S _ hS
  · cases c with
    | low => exact (mean_ind_mono _ fun v _ ⟨m, e, h⟩ => (Option.some.inj e).symm ▸ h).trans (mean_padded D.short S _ hS)
    | high => exact (mean_ind_mono _ fun v _ ⟨m, e, h⟩ => (Option.some.inj e).symm ▸ h).trans (mean_padded D.short' S _ hS)
    | view | view2 | view3 | file => exact (mean_ind_mono _ fun v _ ⟨m, e, h⟩ => (Option.some.inj e).symm ▸ h).trans dig
    | _ => simp [mark]
  · simp [mark]
/-- The value is named by a cell of the table or by an entry of the list. -/
def Old (T : Table D) (l : List β) (f : Spot G → Option α) (g : β → α) (x : α) : Prop := (∃ z, T z ≠ none ∧ f z = some x) ∨ ∃ k ∈ l, x = g k
theorem Old.none {l : List β} {f g} {x : α} (h : ¬ Old T l f g x) {z : Spot G} (e : f z = some x) : T z = none := by
  by_contra c; exact h (.inl ⟨z, c, e⟩)
theorem mean_old [Fintype α] [Nonempty α] {l : List β} (hT : Tab.size T ≤ Q) (hN : l.length ≤ N) (f : Spot G → Option α) (g : β → α) :
    mean (unif α) (fun x => ind (Old T l f g x)) ≤ (Q + N) / Fintype.card α :=
  (mean_unif_set _ _ (encard_named hT hN f g)).trans_eq (by rw [Nat.cast_add])

/-! ## More rules for Below -/
variable {γ : Type} {post : α × Table D → β → Prop} {e ε : ℝ≥0∞} {q : PMF β}
theorem Below.fresh_unless (hz : T z = none) {f : Val D z → Code D α} {q : Val D z → PMF β} (P : Val D z → Prop)
    (hP : mean (oracle D z) (fun v => ind (P v)) ≤ ε) (h : ∀ v, ¬ P v → Below post e (f v) (update T z (some v)) (q v)) :
    Below post (ε + e) (call z >>= f) T ((oracle D z).bind q) :=
  (Below.fresh hz fun v => Below.unless (P v) (h v)).weaken (by rw [mean_add_const]; gcongr)
/-- Calls on the left alone. -/
theorem Below.left {d : Code D γ} {f : γ → Code D α} (h : ∀ r ∈ (run d T).support, Below post e (f r.1) r.2 q) : Below post e (d >>= f) T q :=
  fun F Φ h1 hn hr => by rw [run_bind, mean_bind]; exact mean_le _ fun r c => h r c F Φ h1 hn hr
/-- A value at a new cell that is read and, but for a rare event, dropped. -/
theorem Below.unread (hz : T z = none) {f : Val D z → Code D α} {v₀ : α} (P : Val D z → Prop) (hP : mean (oracle D z) (fun v => ind (P v)) ≤ ε)
    (hf : ∀ v, ¬ P v → f v = Pure.pure v₀) (h : Below post e (Pure.pure v₀) T q) : Below post (ε + e) (call z >>= f) T q := fun F Φ h1 hn hr => by
  have := h F Φ h1 hn hr
  rw [run_pure, mean_pure, hn v₀ T z hz] at this
  rw [run_bind, run_fresh hz, mean_bind, mean_map]
  calc _ ≤ mean (oracle D z) fun v => F (v₀, update T z (some v)) + ind (P v) := mean_mono _ fun v _ => by
        by_cases c : P v
        · exact (mean_le_one _ h1).trans (ind_pos c ▸ le_add_self)
        · rw [hf v c, run_pure, mean_pure]; exact le_self_add
    _ ≤ _ := by rw [mean_add, add_comm ε, ← add_assoc]; exact add_le_add this hP
theorem Nice.comp {F : β × Table D → ℝ≥0∞} (h : Nice F) (f : α → β) : Nice fun r : α × Table D => F (f r.1, r.2) := fun v T z hz => h (f v) T z hz
end RimeCapped.Levers.Any.Middle

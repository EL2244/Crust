import Common.Laws
import LowerBounds.Nonce.Grid.Proof.Walk
/-! # The strip that the pieces cost -/
noncomputable section
namespace LowerBounds.Nonce.Grid
open Common Classical Finset Function
open scoped ENNReal
variable {Key : Type} {n T M u : ℕ} [NeZero M] [NeZero u] (X : Attempt Key n T M u)

theorem response_update (j) (o : Fin T → Fin n → ZMod u) (h : Fin T) (x k i) : X.response j (update o h x) k i =
    (u * (j i).val + (x i).val : ℕ) + (∑ g ∈ univ.erase h, ((o g i).val : ℤ) + X.shift k i) := by
  have : ∑ g, ((update o h x g i).val : ℤ) = (x i).val + ∑ g ∈ univ.erase h, ((o g i).val : ℤ) := by
    rw [← add_sum_erase _ _ (mem_univ h), update_self]
    exact congrArg _ (sum_congr rfl fun g hg => by rw [update_of_ne (mem_erase.1 hg).1])
  rw [Attempt.response, this]; push_cast; ring

theorem digit_lt (j : Fin M) (x : ZMod u) : u * j.val + x.val < M * u := by
  have := x.val_lt; have := j.2; nlinarith

/-- A passing response is one that each key and each choice of the other pieces can give. -/
theorem reach (h₀ : Fin T) (hG : X.Generates) (hE : X.Exact) {j y k} (hp : X.pass j y k ≠ 0) (k') (o) :
    ∃ j' x, X.response j' (update o h₀ x) k' = X.response j y k := by
  set z := X.response j y k
  have f : Fits X (update o h₀ ((fun i => ((z i - X.shift k' i : ℤ) : ZMod u)) - ∑ g, o g + o h₀)) k' z := by
    rw [Fits, sum_update_add]; abel
  obtain ⟨j', -, e⟩ := exists_of_ne X (((at_eq X h₀ hG hE f (fits_response X j y k)).trans (at_response X j y k)).trans_ne hp)
  exact ⟨j', _, e⟩

theorem in_strip (h₀ : Fin T) (hG : X.Generates) (hE : X.Exact) {β : ℕ} (hS : X.Spans β) {j y k} (hp : X.pass j y k ≠ 0)
    (i) : ((T - 1) * (u - 1) + β : ℕ) ≤ X.response j y k i ∧ X.response j y k i + β < (M * u : ℕ) := by
  constructor
  · obtain ⟨k', hk⟩ := hS i β (by simp)
    obtain ⟨j', x, e⟩ := reach X h₀ hG hE hp k' fun _ _ => ((u - 1 : ℕ) : ZMod u)
    rw [← e, response_update, hk, ZMod.val_cast_of_lt (by have := NeZero.pos u; omega), sum_const, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨k', hk⟩ := hS i (-β) (by simp)
    obtain ⟨j', x, e⟩ := reach X h₀ hG hE hp k' 0
    have := digit_lt (j' i) (x i)
    rw [← e, response_update, hk]
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, sum_const_zero]; omega

theorem response_inj (o : Fin T → Fin n → ZMod u) (h : Fin T) (k) :
    Injective fun p : (Fin n → ZMod u) × (Fin n → Fin M) => X.response p.2 (update o h p.1) k := fun p p' e => by
  have d : ∀ i, u * (p.2 i).val + (p.1 i).val = u * (p'.2 i).val + (p'.1 i).val := fun i => by
    have := congrFun e i
    simp only [response_update, add_left_inj] at this
    exact_mod_cast this
  have x : p.1 = p'.1 := funext fun i => by
    have := congrArg (fun t : ℕ => (t : ZMod u)) (d i)
    simpa using this
  exact Prod.ext x (grid_unique X (y := update o h p.1) (k := k) (e.trans (by rw [x])))

theorem mean_pieces (h : Fin T) (g : (Fin n → Fin M) → (Fin T → Fin n → ZMod u) → ℝ≥0∞) :
    (mean (unif _) fun y => mean (unif _) fun j => g j y) =
      mean (unif _) fun o => mean (unif ((Fin n → ZMod u) × (Fin n → Fin M))) fun p => g p.2 (update o h p.1) := by
  simp only [mean_unif_prod]
  rw [unif_pi, mean_each_update _ h, mean_comm]

theorem card_pair : (Fintype.card ((Fin n → ZMod u) × (Fin n → Fin M)) : ℝ≥0∞) = ((M * u : ℕ) : ℝ≥0∞) ^ n := by
  simp [mul_pow, mul_comm]

theorem rateBound : RateBound := fun Key n T M u _ _ X β w hT hG hE hS ⟨lo, hw⟩ k => by
  let h₀ : Fin T := ⟨0, by omega⟩
  let S : Finset ℤ := Ico (((T - 1) * (u - 1) + β : ℕ) : ℤ) ((M * u : ℕ) - β) ∩ Ico lo (lo + w)
  have cS : #S ≤ min (M * u - (T - 1) * (u - 1) - 2 * β) w :=
    le_min ((card_le_card inter_subset_left).trans (by rw [Int.card_Ico]; omega))
      ((card_le_card inter_subset_right).trans (by simp))
  rw [Attempt.rate, mean_pieces h₀]
  refine mean_le _ fun o _ => ?_
  refine (mean_mono _ (g' := fun p => ind (p ∈ {p : (Fin n → ZMod u) × (Fin n → Fin M) |
    X.response p.2 (update o h₀ p.1) k ∈ Fintype.piFinset fun _ => S})) fun p _ => ?_).trans
    ((mean_unif_set _ (#S ^ n) ?_).trans ?_)
  · by_cases hp : X.pass p.2 (update o h₀ p.1) k = 0
    · exact hp.trans_le zero_le
    · refine (X.pass_le ..).trans (ind_pos (Fintype.mem_piFinset.2 fun i => mem_inter.2 ⟨mem_Ico.2 ?_, hw _ _ _ hp i⟩)).ge
      have := in_strip X h₀ hG hE hS hp i
      omega
  · refine (Set.encard_le_encard_of_injOn (t := (Fintype.piFinset fun _ : Fin n => S : Finset _))
      (f := fun p : (Fin n → ZMod u) × (Fin n → Fin M) => X.response p.2 (update o h₀ p.1) k) (fun p hp => hp)
      (response_inj X o h₀ k).injOn).trans_eq ?_
    rw [Set.encard_coe_eq_coe_finsetCard]; simp
  · rw [card_pair, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow, ← div_eq_mul_inv]
    gcongr

end LowerBounds.Nonce.Grid

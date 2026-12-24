import LookupBox.RegularSegmentedCode
/-! The segmented code: at most w rows picked AFTER the salt among rows fixed before it. -/
open Finset
set_option linter.unusedSectionVars false
namespace LookupBox.SegmentedCode
open BoxByteCode
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c d : ℕ}
def SingLe (w : ℕ) (ω : Fin d → ι → Coin c) : Prop := ∃ ζ ∈ Z, ∃ κ, (κ ≠ 0 ∧ wt κ ≤ w) ∧ ∀ j, Ker ζ κ (ω j)
/-- A singular choice of at most w of the rows gives a kernel vector of weight at most w. -/
theorem Sing.pick {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (f : ι' ↪ ι) {ω : Fin d → ι → Coin c} (h : Sing fun j r => ω j (f r)) {w : ℕ}
    (hw : Fintype.card ι' ≤ w) : SingLe w ω := by
  obtain ⟨ζ, m, κ, ne, k⟩ := h
  refine ⟨ζ, m, Function.extend f κ 0, ⟨fun z => ne (funext fun r => ?_), ?_⟩, fun j s => ?_⟩
  · simpa [f.injective.extend_apply] using congrFun z (f r)
  · refine le_trans (card_le_card (t := univ.map f) fun r hr => by_contra fun n => (mem_filter.1 hr).2 ?_) (by simpa using hw)
    exact Function.extend_apply' _ _ _ (by simpa using n)
  · rw [← k j s, sum_filter, sum_filter]
    exact (Fintype.sum_of_injective f f.injective _ _ (fun r hr => by simp [Function.extend_apply' _ _ _ hr])
      fun r => by simp [f.injective.extend_apply]).symm

/-- The union over supports of size at most w. -/
theorem union_le {Ω : Type*} [Fintype Ω] (w : ℕ) (σ : Ω → ι → Coin c) (p : ℕ → ℝ)
    (hp : ∀ ζ ∈ Z, ∀ κ, wt κ ≤ w → (#{o | Ker ζ κ (σ o)} : ℝ) ≤ p (wt κ) * Fintype.card Ω) [DecidablePred fun ω : Fin d → Ω => SingLe w fun j => σ (ω j)] :
    (#{ω : Fin d → Ω | SingLe w fun j => σ (ω j)} : ℝ) ≤
      (16 * ∑ a ∈ range (Fintype.card ι), (Fintype.card ι).choose (a+1) * (256 ^ a * if a + 1 ≤ w then p (a+1) ^ d else 0)) * Fintype.card Ω ^ d := by
  classical
  have one : ∀ ζ ∈ Z, (#{ω : Fin d → Ω | ∃ κ, (κ ≠ 0 ∧ wt κ ≤ w) ∧ ∀ j, Ker ζ κ (σ (ω j))} : ℝ) ≤
      (∑ a ∈ range (Fintype.card ι), (Fintype.card ι).choose (a+1) * (256 ^ a * if a + 1 ≤ w then p (a+1) ^ d else 0)) * Fintype.card Ω ^ d := fun ζ m => by
    have dc : #{ω : Fin d → Ω | ∃ κ, (κ ≠ 0 ∧ wt κ ≤ w) ∧ ∀ j, Ker ζ κ (σ (ω j))} * 256 ≤ ∑ κ : ι → F, if κ ≠ 0 ∧ wt κ ≤ w then #{o | Ker ζ κ (σ o)} ^ d else 0 := by
      have e (κ : ι → F) : (if κ ≠ 0 ∧ wt κ ≤ w then #{o | Ker ζ κ (σ o)} ^ d else 0) = ∑ ω : Fin d → Ω, if (κ ≠ 0 ∧ wt κ ≤ w) ∧ ∀ j, Ker ζ κ (σ (ω j)) then 1 else 0 := by
        rw [← card_filter]
        split
        · next h => rw [← Fintype.card_piFinset_const]; congr 1; ext ω; simp [h]
        · next h => simp only [h, false_and, filter_false, card_empty]
      rw [sum_congr rfl fun κ _ => e κ, sum_comm, card_filter, sum_mul]
      refine sum_le_sum fun ω _ => ?_
      split
      · next h =>
        obtain ⟨κ, ⟨ne, hw⟩, k⟩ := h
        rw [← card_filter, one_mul]
        refine (show 256 = #(univ.erase (0 : F)) by simp).trans_le <| card_le_card_of_injOn (fun t => t • κ) (fun t ht => ?_) fun t _ t' _ h => smul_left_injective F ne h
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨smul_ne_zero (ne_of_mem_erase ht) ne, by simpa [wt, ne_of_mem_erase ht] using hw⟩, fun j s => ?_⟩)
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum, k j s, mul_zero]
      · simp
    have dc' := (Nat.cast_le (α := ℝ)).2 dc
    push_cast at dc'
    have := dc'.trans (sum_le_sum (g := fun κ => if wt κ ≠ 0 ∧ wt κ ≤ w then (p (wt κ) * Fintype.card Ω) ^ d else 0) fun κ _ => by
      have : wt κ = 0 ↔ κ = 0 := by simp [wt, funext_iff]
      simp only [ne_eq, this]
      split
      · next h => exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hp ζ m κ h.2) d
      · rfl)
    rw [sum_wt fun a => if a ≠ 0 ∧ a ≤ w then (p a * Fintype.card Ω) ^ d else 0, sum_range_succ'] at this
    refine le_of_mul_le_mul_right (this.trans_eq ?_) (by norm_num : (0 : ℝ) < 256)
    simp only [sum_mul, ne_eq, Nat.succ_ne_zero, not_true, not_false_eq_true, true_and, false_and, ite_false, mul_zero, add_zero]
    exact sum_congr rfl fun a _ => by split <;> ring
  have : #{ω : Fin d → Ω | SingLe w fun j => σ (ω j)} ≤ ∑ ζ ∈ Z, #{ω : Fin d → Ω | ∃ κ, (κ ≠ 0 ∧ wt κ ≤ w) ∧ ∀ j, Ker ζ κ (σ (ω j))} :=
    le_trans (card_le_card fun ω h => by simpa [SingLe] using (mem_filter.1 h).2) card_biUnion_le
  have h := (Nat.cast_le (α := ℝ)).2 this
  rw [Nat.cast_sum] at h
  refine h.trans ((sum_le_card_nsmul _ _ _ one).trans_eq ?_)
  rw [card_Z, nsmul_eq_mul]; push_cast; ring

/-- The bound of Lemma 1(b) for at most w among M rows, in 8 bands of c slots over R rows. -/
noncomputable def LP (M w c R : ℕ) : ℝ :=
  16 * ∑ a ∈ range M, M.choose (a+1) * (256 ^ a * if a + 1 ≤ w then (fac R c (a+1) * P c (a+1)) ^ 8 else 0)
open Classical in
/-- Regular code, 8 bands of c slots: some choice of at most w of the fixed rows is singular with chance at most LP. -/
theorem picked {Rw : Type*} [Fintype Rw] [DecidableEq Rw] {m : ℕ} (sl : Rw → Fin c) (hs : ∀ s, #{x | sl x = s} = m) (ρ : ι ↪ Rw)
    (hc : 0 < c) (hm : 0 < m) {w : ℕ} (hw : 2 * w ≤ Fintype.card Rw) :
    (#{ω : Fin 8 → Equiv.Perm Rw × (ι → Fin 256) | SingLe w fun j => reg sl ρ (ω j)} : ℝ) ≤
      LP (Fintype.card ι) w c (Fintype.card Rw) * Fintype.card (Equiv.Perm Rw × (ι → Fin 256)) ^ 8 :=
  union_le (d := 8) w (reg sl ρ) (fun a => fac (Fintype.card Rw) c a * P c a) fun _ z κ h => count_reg sl hs ρ hc hm z κ (by omega)
def okP (M w c R e : ℕ) : Bool := decide ((2 : ℤ) ^ e * (16 * ∑ a ∈ range w, ch M (a+1) * (256 ^ a *
  (2 ^ kk c R (a+1) * (∑ i ∈ range (c+1), ch c i * (256 ^ (c - i) * (257 * i - c : ℤ) ^ (a+1))) ^ 8 * ((256 * c) ^ (w - (a+1))) ^ 8))) ≤ (257 ^ c * (256 * c) ^ w) ^ 8)
theorem LP_le {M w R e : ℕ} (hc : 0 < c) (h0 : 0 < R) (hw : w ≤ M) (h : okP M w c R e = true) : LP M w c R ≤ 1 / 2 ^ e := by
  have h := of_decide_eq_true h
  simp only [ch, ← Nat.choose_eq_descFactorial_div_factorial] at h
  have h : (2 : ℤ) ^ e * (16 * ∑ a ∈ range w, M.choose (a+1) * (256 ^ a * (2 ^ kk c R (a+1) * Nn c (a+1) ^ 8
    * ((256 * c) ^ (w - (a+1))) ^ 8))) ≤ (257 ^ c * (256 * c) ^ w) ^ 8 := h
  have h := (Int.cast_le (R := ℝ)).2 h
  push_cast at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_of_mul_le_mul_right (le_trans ?_ (h.trans_eq (one_mul _).symm)) (by positivity)
  rw [LP, ← sum_subset (range_subset_range.2 hw) fun a _ n => by rw [if_neg (by simpa using n)]; simp, mul_assoc, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a m => ?_) (by norm_num)) (by positivity)
  rw [mul_assoc, mul_assoc, if_pos (Nat.succ_le_of_lt (mem_range.1 m))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have q (N : ℝ) : (N / (257 ^ c * (256 * c) ^ (a+1))) ^ 8 * (257 ^ c * (256 * c) ^ w) ^ 8 = N ^ 8 * ((256 * c) ^ (w - (a+1))) ^ 8 := by
    rw [← mul_pow, ← mul_pow]; congr 1
    nth_rewrite 1 [← Nat.sub_add_cancel (Nat.succ_le_of_lt (mem_range.1 m))]
    rw [pow_add _ (w - _)]; field_simp
  rw [mul_pow, mul_assoc, P_eq, q, mul_assoc]
  exact mul_le_mul_of_nonneg_right (fac_pow h0 le_rfl _) (by positivity)
/-- The short passes of the payment session: any 4 rows of Tags, any 16 rows of an epoch tree. -/
theorem short_passes : LP (2 ^ 13) 4 8 (2 ^ 13) ≤ 1 / 2 ^ 49 ∧ LP (2 ^ 15) 4 16 (2 ^ 15) ≤ 1 / 2 ^ 53 ∧
    LP (2 ^ 17) 16 16 (2 ^ 17) ≤ 1 / 2 ^ 49 ∧ LP (2 ^ 18) 16 16 (2 ^ 18) ≤ 1 / 2 ^ 47 :=
  ⟨LP_le (by decide) (by positivity) (by norm_num) (by decide +kernel), LP_le (by decide) (by positivity) (by norm_num) (by decide +kernel),
   LP_le (by decide) (by positivity) (by norm_num) (by decide +kernel), LP_le (by decide) (by positivity) (by norm_num) (by decide +kernel)⟩
end LookupBox.SegmentedCode

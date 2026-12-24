import Glaze.Lasting.Proof.ColumnsCells

/-! # Known columns and the choice of columns

The potentials are products of the inverse sizes of the sets that fit. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

section
variable {Col Digit : Type} [Fintype Col] [Fintype Digit]

/-- One over the size of a set, and one for the empty set. -/
def inv (g : Finset Digit) : ℝ := 1 / max 1 (g.card : ℝ)

theorem inv_pos (g : Finset Digit) : 0 < inv g := one_div_pos.2 (lt_max_of_lt_left one_pos)

theorem inv_le_one (g : Finset Digit) : inv g ≤ 1 := (div_le_one (lt_max_of_lt_left one_pos)).2 (le_max_left _ _)

theorem inv_of_card {g : Finset Digit} (h : g.card = 1) : inv g = 1 := by simp [inv, h]

theorem one_le_mul_inv [Nonempty Digit] (g : Finset Digit) : 1 ≤ Fintype.card Digit * inv g := by
  rw [inv, mul_one_div, one_le_div (lt_max_of_lt_left one_pos)]
  exact max_le (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast card_le_univ g)

theorem mul_inv_univ [Nonempty Digit] : Fintype.card Digit * inv (univ : Finset Digit) = 1 := by
  have : (1 : ℝ) ≤ Fintype.card Digit := by exact_mod_cast Fintype.card_pos
  rw [inv, card_univ, max_eq_right this, mul_one_div, div_self (by linarith)]

theorem card_mul_inv_le {g g' : Finset Digit} (h : g' ⊆ g) : g'.card * inv g' ≤ g.card * inv g := by
  rcases g'.eq_empty_or_nonempty with rfl | h'
  · rw [card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (inv_pos g).le
  · have one : ∀ g : Finset Digit, g.Nonempty → g.card * inv g = 1 := fun g hg => by
      have : (1 : ℝ) ≤ g.card := by exact_mod_cast hg.card_pos
      rw [inv, max_eq_right this, mul_one_div, div_self (by linarith)]
    rw [one g' h', one g (h'.mono h)]

theorem one_le_prod_real {ι : Type} (s : Finset ι) {y : ι → ℝ} (hy : ∀ i, 1 ≤ y i) : 1 ≤ ∏ i ∈ s, y i :=
  prod_const_one.symm.trans_le (prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hy i)

/-- The chance that all columns of `J` become known is at most this product. -/
def reach (J : Finset Col) (g : Col → Finset Digit) : ℝ := ∏ c ∈ J, inv (g c)

theorem reach_nonneg (J : Finset Col) (g : Col → Finset Digit) : 0 ≤ reach J g := prod_nonneg fun _ _ => (inv_pos _).le

theorem vol_mul_reach (J : Finset Col) (g A : Col → Finset Digit) :
    vol (fun c => g c ∩ A c) * reach J (fun c => g c ∩ A c) ≤ vol g * reach J g := by
  unfold vol reach
  rw [← prod_mul_prod_compl J, ← prod_mul_prod_compl J fun c => ((g c).card : ℝ), mul_right_comm,
    mul_right_comm (∏ c ∈ J, ((g c).card : ℝ)), ← prod_mul_distrib, ← prod_mul_distrib]
  exact mul_le_mul
    (prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (inv_pos _).le) fun _ _ => card_mul_inv_le inter_subset_left)
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ _ => Nat.cast_le.2 (card_le_card inter_subset_left))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _) (prod_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (inv_pos _).le)

/-- The martingale of one pair. -/
def gain (g : Col → Finset Digit) : ℝ := ∏ c, Fintype.card Digit * inv (g c)

theorem gain_eq (g : Col → Finset Digit) : gain g = Fintype.card Digit ^ Fintype.card Col * reach univ g := by
  rw [gain, prod_mul_distrib, prod_const, card_univ, reach]

theorem gain_nonneg (g : Col → Finset Digit) : 0 ≤ gain g :=
  prod_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (inv_pos _).le

theorem gain_univ [Nonempty Digit] : gain (fun _ : Col => (univ : Finset Digit)) = 1 := prod_eq_one fun _ _ => mul_inv_univ

theorem vol_mul_gain (g A : Col → Finset Digit) :
    vol (fun c => g c ∩ A c) * gain (fun c => g c ∩ A c) ≤ vol g * gain g := by
  rw [gain_eq, gain_eq, mul_left_comm, mul_left_comm (vol g)]
  exact mul_le_mul_of_nonneg_left (vol_mul_reach univ g A) (by positivity)

theorem pow_le_gain [Nonempty Digit] (g : Col → Finset Digit) {k : ℕ}
    (h : k ≤ (univ.filter fun c => (g c).card = 1).card) : (Fintype.card Digit : ℝ) ^ k ≤ gain g := by
  have one : (1 : ℝ) ≤ Fintype.card Digit := by exact_mod_cast Fintype.card_pos
  rw [gain, ← prod_filter_mul_prod_filter_not univ fun c => (g c).card = 1,
    prod_congr rfl fun c hc => by rw [inv_of_card (mem_filter.1 hc).2, mul_one], prod_const]
  exact (pow_le_pow_right₀ one h).trans (le_mul_of_one_le_right (by positivity)
    (one_le_prod_real _ fun c => one_le_mul_inv (g c)))

theorem prod_one_add_le {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) {y : ι → ℝ} (hy : ∀ i, 1 ≤ y i) :
    ∏ i ∈ s, (1 + a * y i) ≤ 1 + ((1 + a) ^ s.card - 1) * ∏ i ∈ s, y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    have h1 : 1 ≤ (1 + a) ^ s.card := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ ∏ i ∈ s, y i := one_le_prod_real s hy
    have h3 := hy i
    set θ := (1 + a) ^ s.card
    set M := ∏ i ∈ s, y i
    have e1 : a * y i ≤ a * (y i * M) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h2) ha
    have e2 : (θ - 1) * M ≤ (θ - 1) * (y i * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) h3) (by linarith)
    calc _ ≤ (1 + a * y i) * (1 + (θ - 1) * M) := mul_le_mul_of_nonneg_left ih (by nlinarith)
      _ ≤ _ := by nlinarith

theorem one_add_pow_le {b : ℕ} (hb : 1 ≤ b) {u : ℝ} (h1 : 1 ≤ 2 ^ b * u) (h2 : u ≤ 1) :
    (1 + u) ^ b ≤ (1 + 1 / 2 ^ b) ^ b * (2 ^ b * u) := by
  have hK : (2 : ℝ) ≤ 2 ^ b := le_self_pow₀ one_le_two (by omega)
  have e2 : (1 + 1 : ℝ) ^ b = 2 ^ b := by norm_num
  set K : ℝ := 2 ^ b
  have hl0 : 0 ≤ (K * u - 1) / (K - 1) := div_nonneg (by linarith) (by linarith)
  have hl1 : 0 ≤ 1 - (K * u - 1) / (K - 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; nlinarith
  have cv := (convexOn_pow (𝕜 := ℝ) b).2 (show (1 + 1 : ℝ) ∈ Set.Ici 0 from by norm_num)
    (show (1 + 1 / K : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 (by positivity)) hl0 hl1 (by ring)
  have hK1 : K - 1 ≠ 0 := by linarith
  have hK0 : K ≠ 0 := by linarith
  have e : (K * u - 1) / (K - 1) * (1 + 1) + (1 - (K * u - 1) / (K - 1)) * (1 + 1 / K) = 1 + u := by
    field_simp; ring
  have e' : K * u = (K * u - 1) / (K - 1) * K + (1 - (K * u - 1) / (K - 1)) := by
    field_simp; ring
  simp only [smul_eq_mul] at cv
  rw [e, e2] at cv
  have one : 1 ≤ (1 + 1 / K) ^ b := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  set l := (K * u - 1) / (K - 1)
  rw [e']
  have : l * K ≤ (1 + 1 / K) ^ b * (l * K) := le_mul_of_one_le_left (mul_nonneg hl0 (by linarith)) one
  linarith

end

theorem Below.all {Pair Col Digit : Type} [Fintype Pair] [Fintype Col] [Fintype Digit] [all : Fintype (Pair → Col → Digit)]
    {F G : (Pair → Col → Digit) → State Pair Col Digit → ℝ} (h : Below F G) :
    ∑ Δ ∈ @univ _ all, F Δ start ≤ ∑ Δ ∈ @univ _ all, G Δ start := by
  have := h start _ cell_start
  rwa [show Fintype.piFinset _ = @univ _ all from by ext; simp] at this

theorem card_digit (b : ℕ) : (Fintype.card (Fin (2 ^ b)) : ℝ) = 2 ^ b := by simp

theorem knownClaim : KnownClaim := by
  intro V f n b g σ
  have hK : (0 : ℝ) < 2 ^ (g * b) := by positivity
  have sup : Super fun (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) =>
      ∑ p, ∏ _i : Unit, factor m p 0 (gain (G p) / 2 ^ (g * b)) :=
    Super.sum univ fun p => super_prod (fun _ : Unit => p) (fun _ _ _ => rfl) (fun _ => 0) (fun _ x => gain x / 2 ^ (g * b))
      (fun _ => le_rfl) (fun _ _ => div_nonneg (gain_nonneg _) hK.le) fun _ x A => by
        rw [mul_zero, add_zero, ← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (vol_mul_gain x A) hK.le
  have pos : ∀ (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) p,
      0 ≤ ∏ _i : Unit, factor m p 0 (gain (G p) / 2 ^ (g * b)) := fun m G p =>
    prod_nonneg fun _ _ => le_factor le_rfl (div_nonneg (gain_nonneg _) hK.le)
  have := (sup.hit σ (fun m G => sum_nonneg fun p _ => pos m G p) (fun s => ∃ p, p ∉ s.marked ∧ g ≤ (s.known p).card)
    fun s ⟨p, hp, hg⟩ => le_trans (by
      rw [Fintype.prod_unique, factor_not hp, one_le_div hK, mul_comm, pow_mul, ← card_digit]
      exact pow_le_gain _ hg) (single_le_sum (fun p _ => pos _ _ p) (mem_univ p))).all
  rw [chance_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine this.trans (le_of_eq ?_)
  simp only [start, Fintype.prod_unique, factor_not (Set.notMem_empty _), gain_univ, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

theorem mem_fits {Pair Col Digit : Type} [Fintype Digit] (σ : List Bool → Test Pair Col Digit) (Δ : Pair → Col → Digit)
    (t : ℕ) (p : Pair) (c : Col) : Δ p c ∈ (play σ Δ start t).fits p c := by
  induction t generalizing p c with
  | zero => exact mem_univ _
  | succ t ih =>
    rw [play, Function.iterate_succ_apply']
    change _ ∈ (step σ Δ (play σ Δ start t)).fits p c
    unfold step
    dsimp only
    split_ifs with h1 h2
    · exact ih p c
    · by_cases e : p = (σ (play σ Δ start t).verdicts).pair
      · subst e
        simp only [Function.update_self]
        exact mem_inter.2 ⟨ih _ c, h2 c⟩
      · simp only [Function.update_of_ne e]
        exact ih p c
    · exact ih p c

theorem passedClaim : PassedClaim := by
  intro V f n b t σ Δ s test s' h
  have e : s' = step σ Δ s := Function.iterate_succ_apply' _ _ _
  by_cases h1 : test.pair ∈ s.marked
  · rw [e, step_marked σ Δ h1] at h; simp at h
  by_cases h2 : ∀ c, Δ test.pair c ∈ test.pass c
  · rw [e, step_pass σ h1 h2]
    refine ⟨h1, fun c => ⟨mem_inter.2 ⟨mem_fits σ Δ t _ c, h2 c⟩, ?_⟩⟩
    simp only [State.known, onPass, mem_filter, mem_univ, true_and, test, Function.update_self]
    congr!
  · rw [e, step_fail σ h1 h2] at h; simp [onFail] at h

end Glaze.Lasting

end

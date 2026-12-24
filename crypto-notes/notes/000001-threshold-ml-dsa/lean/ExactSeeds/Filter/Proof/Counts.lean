import ExactSeeds.Filter.Statement.Tails
import ExactSeeds.Filter.Proof.Hole
import ExactSeeds.Proof.MiddlePass
import ExactSeeds.Proof.OneTotalRates
import ExactSeeds.Proof.Delta
/-! # Counts of values inside and outside the hole -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof
open scoped BigOperators ENNReal
variable {r : ℕ}

/-! ## One coefficient -/

/-- The values of a cell outside the hole. -/
def outW (r : ℕ) (α : ZMod 16) : Finset Fq := {w | top w = α ∧ ¬ HoleW r w ∧ kindW w ≠ .lone}
theorem outW_iff (hr : r ≤ 196) {w : Fq} : ¬ HoleW r w ∧ kindW w ≠ .lone ↔ r ≤ kappa w ∧ kappa w ≤ 523775 - r := by
  have := kappa_range w
  rw [HoleW, Ne, kindW_lone]; rcases distW_cases w with d | d <;> omega
theorem card_outW (hr : r ≤ 196) (α : ZMod 16) : #{w ∈ outW r α | kindW w ≠ .far} = 1024 - 2 * r ∧ #{w ∈ outW r α | ¬ kindW w ≠ .far} = 522752 := by
  have all : #(outW r α) = 523776 - 2 * r := by
    rw [card_of_kappa α _ (Icc r (523775 - r)) (fun k hk => by rw [mem_Icc] at hk; omega) fun w => by
      rw [outW, mem_filter, and_iff_right (mem_univ _), outW_iff hr, mem_Icc], Int.card_Icc]
    omega
  have far : #{w ∈ outW r α | ¬ kindW w ≠ .far} = 522752 := by
    rw [card_of_kappa α _ (Icc 512 523263) (fun k hk => by rw [mem_Icc] at hk; omega) fun w => by
      rw [mem_filter, outW, mem_filter, and_iff_right (mem_univ _), outW_iff hr, mem_Icc, not_not, kindW_far, and_assoc]
      exact and_congr_right fun _ => by omega, Int.card_Icc]
    rfl
  have := card_filter_add_card_filter_not (s := outW r α) fun w => kindW w ≠ .far
  exact ⟨by omega, far⟩
theorem card_holeW (hr : r ≤ 196) (α : ZMod 16) {e : ℤ} (he : |e| ≤ 196) : (#{w ∈ passW α e | HoleW r w} : ℤ) = x r e := by
  have he' := abs_le.1 he
  rw [card_of_kappa α _ (Icc (197 - e) (r - 1) ∪ Icc (523776 - r) (523579 - e))
    (fun k hk => by simp only [mem_union, mem_Icc] at hk; omega) fun w => by
      rw [mem_filter, mem_passW, passW_iff w he, mem_union, mem_Icc, mem_Icc, HoleW, and_assoc]
      exact and_congr_right fun _ => by rcases distW_cases w with d | d <;> omega,
    card_union_of_disjoint (disjoint_left.2 fun k h h' => by rw [mem_Icc] at h h'; omega)]
  simp only [Nat.cast_add, Int.card_Icc, x]; omega
theorem card_holeY (hr : r ≤ 196) {e : ℤ} (he : |e| ≤ 196) : (#{y ∈ passY e | HoleY r y} : ℤ) = x r (-e) := by
  have he' := abs_le.1 he
  have : {y ∈ passY e | HoleY r y} = Icc (-524091 - e) (r - 524288) ∪ Icc (524289 - r) (524091 - e) := ext fun y => by
    rw [mem_filter, passY, mem_union, mem_Icc, mem_Icc, mem_Icc, HoleY]
    rcases distY_cases y with d | d <;> omega
  rw [this, card_union_of_disjoint (disjoint_left.2 fun k h h' => by rw [mem_Icc] at h h'; omega)]
  simp only [Nat.cast_add, Int.card_Icc, x]; omega
/-- Vectors with entries in sets of `n` values, of which some entry meets a test. -/
theorem card_some {ι β : Type} [Fintype ι] [DecidableEq ι] (T : ι → Finset β) (P : β → Prop) {n : ℕ} (hn : ∀ i, #(T i) = n) (z : ι → ℤ)
    (hz : ∀ i, (#{v ∈ T i | P v} : ℤ) = z i) (W : Finset (ι → β)) (hW : ∀ w ∈ W, w ∈ Fintype.piFinset T ∧ ∃ i, P (w i)) :
    (#W : ℝ) * n ≤ (∑ i, z i : ℤ) * (n : ℝ) ^ Fintype.card ι := by
  have one (i : ι) : #{w ∈ Fintype.piFinset T | P (w i)} * n = #{v ∈ T i | P v} * n ^ Fintype.card ι := by
    have : {w ∈ Fintype.piFinset T | P (w i)} = Fintype.piFinset (Function.update T i {v ∈ T i | P v}) := ext fun w => by
      rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun h j => ?_, fun h => ⟨fun j => ?_, ?_⟩⟩
      · by_cases e : j = i
        · subst e; rw [Function.update_self]; exact mem_filter.2 ⟨h.1 j, h.2⟩
        · rw [Function.update_of_ne e]; exact h.1 j
      · have := h j
        by_cases e : j = i
        · subst e; rw [Function.update_self] at this; exact (mem_filter.1 this).1
        · rwa [Function.update_of_ne e] at this
      · have := h i
        rw [Function.update_self] at this; exact (mem_filter.1 this).2
    rw [this, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i), Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1, hn], prod_const, card_erase_of_mem (mem_univ i), card_univ,
      mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
  have : #W ≤ ∑ i, #{w ∈ Fintype.piFinset T | P (w i)} :=
    (card_le_card fun w hw => by
      obtain ⟨h, i, hi⟩ := hW w hw
      exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨h, hi⟩⟩).trans card_biUnion_le
  have := Nat.mul_le_mul_right n this
  simp only [sum_mul, one] at this
  simp only [← hz, ← sum_mul] at this ⊢
  exact_mod_cast this

/-! ## Chances as real numbers -/

/-- The chance of an event. -/
def pr {α : Type} (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal
section Pr
variable {α : Type} (p : PMF α) {E E' : α → Prop}
theorem ofReal_pr (E : α → Prop) : ENNReal.ofReal (pr p E) = mean p fun a => ind (E a) := by
  rw [pr, ENNReal.ofReal_toReal (event_ne_top _ _), mean_ind]
theorem pr_eq (E : α → Prop) : pr p E = (mean p fun a => ind (E a)).toReal := by rw [mean_ind, pr]
theorem pr_nonneg (E : α → Prop) : 0 ≤ pr p E := ENNReal.toReal_nonneg
theorem pr_le_one (E : α → Prop) : pr p E ≤ 1 := by
  rw [pr_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_ind_le_one _ _)
theorem pr_mono (h : ∀ a ∈ p.support, E a → E' a) : pr p E ≤ pr p E' := by
  rw [pr_eq, pr_eq]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ h)
theorem pr_congr (h : ∀ a ∈ p.support, E a ↔ E' a) : pr p E = pr p E' :=
  (pr_mono p fun a m => (h a m).1).antisymm (pr_mono p fun a m => (h a m).2)
theorem pr_split (E E' : α → Prop) : pr p E = pr p (fun a => E a ∧ E' a) + pr p fun a => E a ∧ ¬ E' a := by
  rw [pr_eq, pr_eq, pr_eq, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  exact congrArg _ (congrArg _ (funext fun a => by rw [ind_and, ind_and, ← mul_add, ind_add_ind_not, mul_one]))
theorem pr_of_eq {z : ℝ} (hz : 0 ≤ z) (h : (mean p fun a => ind (E a)) = .ofReal z) : pr p E = z := by
  rw [pr_eq, h, ENNReal.toReal_ofReal hz]
end Pr
theorem pr_unif {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) (T : Finset α) (h : ∀ a, a ∈ T ↔ E a) :
    pr (unif α) E = #T / Fintype.card α := by
  have := sum_ind_mul univ E fun _ => 1
  simp only [mul_one, sum_const, nsmul_one] at this
  rw [pr_eq, mean_unif, this, show ({a | E a} : Finset α) = T from ext fun a => by simp [h], ENNReal.toReal_div]; rfl
theorem pr_nonce {n : ℕ} (E : Vec n ℤ → Prop) (T : Finset (Vec n ℤ)) (h : ∀ y, y ∈ T ↔ (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧ E y) :
    pr (nonce n) E = #T / 1048576 ^ (n * 256) := by
  rw [pr, nonce_measure {a | E a} T h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]; rfl
theorem odds_both (P : Vec 6 Fq → Prop) (Q : Vec 5 ℤ → Prop) : odds (fun d => P d.2 ∧ Q d.1) = pr (unif _) P * pr (nonce 5) Q := by
  rw [show odds _ = pr middleDraw _ from rfl, pr_eq, One.middle_both, ENNReal.toReal_mul, pr_eq, pr_eq]
theorem pr_parts (P : Vec 3 ℤ → Prop) (Q : Vec 2 ℤ → Prop) :
    pr (nonce 5) (fun y => P (keptOf y) ∧ Q (freshOf y)) = pr (nonce 3) P * pr (nonce 2) Q := by
  rw [pr_eq, One.nonce_both, ENNReal.toReal_mul, pr_eq, pr_eq]
theorem card_vec (n m : ℕ) [NeZero m] : (Fintype.card (Vec n (ZMod m)) : ℝ) = m ^ (n * 256) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
theorem card_low : (Fintype.card (Vec 6 Fq) : ℝ) = q ^ 1536 := card_vec 6 q
theorem card_tops : (Fintype.card Tops : ℝ) = 16 ^ 1536 := (card_vec 6 16).trans (by rw [Nat.cast_ofNat])
/-- An event is the sum of its parts in the cells. -/
theorem pr_cells (E : Vec 6 Fq → Prop) {z : ℝ} (h : ∀ a, pr (unif _) (fun w => tops w = a ∧ E w) = z) : pr (unif _) E = 16 ^ 1536 * z := by
  have : pr (unif _) E = ∑ a, pr (unif _) fun w => tops w = a ∧ E w := by
    simp only [pr_eq]
    rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _, ← mean_sum]
    refine congrArg _ (congrArg _ (funext fun w => ?_))
    rw [sum_eq_single (tops w) (fun a _ n => ind_neg fun c => n c.1.symm) (fun n => absurd (mem_univ _) n)]
    exact ind_congr (and_iff_right rfl).symm
  rw [this, sum_congr rfl fun a _ => h a, sum_const, card_univ, nsmul_eq_mul, card_tops]

/-! ## The low part, in one cell -/

theorem pow_six (z : ℝ) : z ^ (6 * 256) = z ^ 1536 := rfl
theorem pow_five (z : ℝ) : z ^ (5 * 256) = z ^ 1280 := rfl
variable (σ : Sorting 6) (a : Tops) {e : Vec 6 ℤ}
theorem cell_kept (hr : r ≤ 196) : pr (unif _) (fun w => tops w = a ∧ Kept σ r w) =
    ((523776 - 2 * r) / q) ^ 1536 * (1 - σ.rate ((1024 - 2 * r) / (523776 - 2 * r))) := by
  have mem (w : Vec 6 Fq) : w ∈ Fintype.piFinset (fun k => outW r (a k)) ↔ tops w = a ∧ (∀ k, ¬ HoleW r (w k)) ∧ ∀ k, kindW (w k) ≠ .lone := by
    simp only [Fintype.mem_piFinset, outW, mem_filter, mem_univ, true_and, forall_and, funext_iff]; rfl
  have sum : ((1024 - 2 * r + 522752 : ℕ) : ℝ) = 523776 - 2 * r := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have ovr := card_rate σ (fun k => outW r (a k)) (fun w => kindW w ≠ .far) (a := 1024 - 2 * r) (b := 522752) (by omega)
    (fun k => by convert (card_outW hr (a k)).1) (fun k => by convert (card_outW hr (a k)).2)
    (fun w => near (leakW w 0)) (fun w k => by rw [mem_near, leakW_fst]) _ fun w => mem_filter
  have all := card_rate (One.always 6) (fun k => outW r (a k)) (fun w => kindW w ≠ .far) (a := 1024 - 2 * r) (b := 522752) (by omega)
    (fun k => by convert (card_outW hr (a k)).1) (fun k => by convert (card_outW hr (a k)).2)
    (fun w => near (leakW w 0)) (fun w k => by rw [mem_near, leakW_fst]) _ fun w => (and_iff_left trivial).symm
  rw [One.always_rate, mul_one] at all
  rw [sum, Nat.cast_sub (by omega)] at ovr
  rw [sum] at all
  have s := pr_split (unif (Vec 6 Fq)) (fun w => w ∈ Fintype.piFinset fun k => outW r (a k)) fun w => σ.Over (near (leakW w 0))
  rw [pr_unif _ _ fun _ => Iff.rfl, pr_unif _ _ fun _ => mem_filter, all, ovr, card_low] at s
  rw [pr_congr _ (E' := fun w => (w ∈ Fintype.piFinset fun k => outW r (a k)) ∧ ¬ σ.Over (near (leakW w 0))) fun w _ => by
    rw [mem, Kept, and_assoc, and_assoc], eq_sub_of_add_eq' s.symm, div_pow, pow_six, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat]
  generalize (523776 - 2 * r : ℝ) ^ 1536 = u
  generalize (q : ℝ) ^ 1536 = v
  ring
theorem cell_pass (he : ∀ k, |e k| ≤ 196) : pr (unif _) (fun w => tops w = a ∧ AllPass (leakW w e)) = (523383 / q) ^ 1536 := by
  rw [pr_unif _ {w | tops w = a ∧ ∀ k, ¬ Refused (leakW w e k)} fun w => by simp only [mem_filter, mem_univ, true_and, AllPass],
    card_pass_low a he, card_low, div_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem cell_clear (he : ∀ k, |e k| ≤ 196) : pr (unif _) (fun w => tops w = a ∧ AllPass (leakW w e) ∧ ¬ σ.Over (near (leakW w 0))) =
    (523383 / q) ^ 1536 * (1 - σ.rate (631 / 523383)) := by
  have s := pr_split (unif (Vec 6 Fq)) (fun w => tops w = a ∧ AllPass (leakW w e)) fun w => σ.Over (near (leakW w e))
  rw [cell_pass a he, pr_unif _ {w | tops w = a ∧ (∀ k, ¬ Refused (leakW w e k)) ∧ σ.Over (near (leakW w e))}
    fun w => by simp only [mem_filter, mem_univ, true_and, AllPass, and_assoc], (middleLow σ a e he).2, card_low] at s
  rw [pr_congr _ (E' := fun w => (tops w = a ∧ AllPass (leakW w e)) ∧ ¬ σ.Over (near (leakW w e))) fun w _ => by
    rw [near_leakW w e 0, and_assoc], eq_sub_of_add_eq' s.symm, div_pow]
  generalize (523383 : ℝ) ^ 1536 = u
  generalize (q : ℝ) ^ 1536 = v
  ring
theorem cell_hole (hr : r ≤ 196) (he : ∀ k, |e k| ≤ 196) :
    pr (unif _) (fun w => tops w = a ∧ AllPass (leakW w e) ∧ ∃ k, HoleW r (w k)) ≤ (523383 / q) ^ 1536 * ((∑ k, x r (e k) : ℤ) / 523383) := by
  have := card_some (fun k => passW (a k) (e k)) (HoleW r) (fun k => card_passW (a k) (he k)) _ (fun k => by convert card_holeW hr (a k) (he k))
    {w ∈ Fintype.piFinset fun k => passW (a k) (e k) | ∃ k, HoleW r (w k)} fun _ => mem_filter.1
  rw [pr_unif _ {w ∈ Fintype.piFinset fun k => passW (a k) (e k) | ∃ k, HoleW r (w k)} fun w => by
    rw [mem_filter, mem_pi_passW, and_assoc]; rfl, card_low, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show Fintype.card (Fin (6 * 256)) = 1536 from Fintype.card_fin _, Nat.cast_ofNat] at this
  have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ q ^ 1536 by positivity)
  generalize (q : ℝ) ^ 1536 = u at *
  generalize (523383 : ℝ) ^ 1536 = v at *
  linarith

/-! ## A part of the nonce -/

variable {n : ℕ} (τ : Sorting n) {d : Vec n ℤ}
theorem part_out (hr : r ≤ 196) : pr (nonce n) (fun y => ∀ i, ¬ HoleY r (y i)) = (1 - 2 * r / 1048576) ^ (n * 256) := by
  rw [pr_nonce _ (Fintype.piFinset fun _ => Icc (-524287 + r : ℤ) (524288 - r)) fun y => by
    rw [Fintype.mem_piFinset, ← forall_and]
    refine forall_congr' fun i => ?_
    rw [mem_Icc]
    exact ⟨fun h => ⟨by omega, (outside r _ (by omega) (by omega) (by omega)).2 h⟩, fun h => (outside r _ h.1.1 h.1.2 (by omega)).1 h.2⟩,
    Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc, Nat.cast_pow, ← div_pow,
    show (524288 - r + 1 - (-524287 + r) : ℤ).toNat = 1048576 - 2 * r by omega, Nat.cast_sub (by omega)]
  congr 1; push_cast; ring
theorem part_pass (hd : ∀ i, |d i| ≤ 196) : pr (nonce n) (fun y => AllPass (leakY y d)) = (1048183 / 1048576) ^ (n * 256) := by
  rw [pr, show {y | AllPass (leakY y d)} = {y | ∀ i, ¬ Refused (leakY y d i)} from rfl, nonce_pass hd, ENNReal.toReal_pow, ENNReal.toReal_div]
  rfl
theorem part_clear (hd : ∀ i, |d i| ≤ 196) : pr (nonce n) (fun y => τ.Clear (leakY y d)) =
    (1048183 / 1048576) ^ (n * 256) * (1 - τ.rate (631 / 1048183)) := by
  have s := pr_split (nonce n) (fun y => AllPass (leakY y d)) fun y => τ.Over (near (leakY y d))
  rw [part_pass hd, show pr (nonce n) (fun y => AllPass (leakY y d) ∧ τ.Over (near (leakY y d))) = _ from middleNonce n τ d hd] at s
  refine (pr_congr _ (E' := fun y => AllPass (leakY y d) ∧ ¬ τ.Over (near (leakY y d))) fun y _ => and_comm).trans ?_
  rw [eq_sub_of_add_eq' s.symm]
  ring
theorem part_hole (hr : r ≤ 196) (hd : ∀ i, |d i| ≤ 196) : pr (nonce n) (fun y => AllPass (leakY y d) ∧ ∃ i, HoleY r (y i)) ≤
    (1048183 / 1048576) ^ (n * 256) * ((∑ i, x r (-d i) : ℤ) / 1048183) := by
  have := card_some (fun i => passY (d i)) (HoleY r) (fun i => card_passY (d i)) _ (fun i => by convert card_holeY hr (hd i))
    {y ∈ Fintype.piFinset fun i => passY (d i) | ∃ i, HoleY r (y i)} fun _ => mem_filter.1
  rw [pr_nonce _ {y ∈ Fintype.piFinset fun i => passY (d i) | ∃ i, HoleY r (y i)} fun y => by
    rw [mem_filter, mem_pi_passY hd, and_assoc]; rfl, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Fintype.card_fin, Nat.cast_ofNat] at this
  have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1048576 ^ (n * 256) by positivity)
  linarith
end ExactSeeds.Filter.Proof

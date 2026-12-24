import ExactSeeds.Proof.GuessFiner
/-! # The chance of an overflow with all places passing, in the middle run -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open scoped BigOperators ENNReal

/-- The sorting that always overflows. -/
def always (n : ℕ) : Sorting n := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩
theorem rate_always (n : ℕ) (r : ℝ) : (always n).rate r = 1 := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin (n * 256)) r (1 - r)
  rw [Fintype.card_fin, add_sub_cancel, one_pow] at h
  unfold Sorting.rate
  rw [filter_true_of_mem (p := (always n).Over) fun _ _ => trivial]
  exact h
theorem overRate_nonneg {n : ℕ} (σ : Sorting n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ σ.rate r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)
theorem overDelta_nonneg (σ : Slots) : 0 ≤ σ.delta :=
  add_nonneg (add_nonneg (overRate_nonneg _ (by norm_num) (by norm_num)) (overRate_nonneg _ (by norm_num) (by norm_num)))
    (overRate_nonneg _ (by norm_num) (by norm_num))

/-- An event that has `c` points in each fibre of a map. -/
theorem mean_fibres {α κ : Type} [Fintype α] [Nonempty α] [Fintype κ] (f : α → κ) (P : κ → α → Prop)
    [∀ a, DecidablePred fun w => f w = a ∧ P a w] {c : ℝ} (h : ∀ a, (#{w | f w = a ∧ P a w} : ℝ) = c) :
    mean (unif α) (fun w => ind (P (f w) w)) = .ofReal (Fintype.card κ * c / Fintype.card α) := by
  have e : #{w | P (f w) w} = ∑ a, #{w | f w = a ∧ P a w} := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun a _ => congrArg card (ext fun w => ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨p, e⟩ => ⟨e, e ▸ p⟩, fun ⟨e, p⟩ => ⟨e ▸ p, e⟩⟩
  have e' : (#{w | P (f w) w} : ℝ) = Fintype.card κ * c := by
    rw [e, Nat.cast_sum, sum_congr rfl fun a _ => h a, sum_const, card_univ, nsmul_eq_mul]
  rw [mean_unif, ← e', ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  simp only [ind, sum_boole]

/-- No place is refused, and the near places overflow the sorting. -/
def Spills {n : ℕ} (σ : Sorting n) (l : Leak n) : Prop := (∀ i, ¬ Refused (l i)) ∧ σ.Over (near l)

theorem mean_spillsY (hN : MiddleNonce) {n : ℕ} (σ : Sorting n) {e : Vec n ℤ} (he : ∀ i, |e i| ≤ 196) :
    mean (nonce n) (fun y => ind (Spills σ (leakY y e))) =
      .ofReal ((1048183 / 1048576) ^ (n * 256) * σ.rate (631 / 1048183)) := by
  rw [mean_ind, ← hN n σ e he, ENNReal.ofReal_toReal (event_ne_top _ _)]
  rfl
theorem share_eq (n : ℕ) (r : ℝ) : (Fintype.card (Fin n → ZMod 16) : ℝ) * (523383 ^ n * r) / Fintype.card (Fin n → Fq) =
    (8374128 / 8380417) ^ n * r := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    ← mul_assoc, ← mul_pow, mul_div_right_comm, ← div_pow]
  norm_num [q]
theorem mean_spillsW (hL : MiddleLow) (σ : Sorting 6) {e : Tops → Vec 6 ℤ} (he : ∀ a k, |e a k| ≤ 196) :
    mean (unif (Vec 6 Fq)) (fun w => ind (Spills σ (leakW w (e (tops w))))) =
      .ofReal ((8374128 / 8380417) ^ (6 * 256) * σ.rate (631 / 523383)) := by
  have h := mean_fibres tops (fun a w => (∀ k, ¬ Refused (leakW w (e a) k)) ∧ σ.Over (near (leakW w (e a))))
    fun a => (hL σ a (e a) (he a)).2
  exact h.trans (congrArg _ (share_eq (6 * 256) _))

/-- The chance that all places pass in the middle run. -/
def allPass : ℝ := (8374128 / 8380417) ^ (6 * 256) * ((1048183 / 1048576) ^ (3 * 256) * (1048183 / 1048576) ^ (2 * 256))
set_option exponentiation.threshold 2000 in
theorem allPass_le : allPass ≤ 0.195356 := by norm_num [allPass]
theorem allPass_nonneg : 0 ≤ allPass := by unfold allPass; positivity

variable (hL : MiddleLow) (hN : MiddleNonce) {eW : Tops → Vec 6 ℤ} {eY : Tops → Vec 5 ℤ} (hW : ∀ a k, |eW a k| ≤ 196)
  (hY : ∀ a i, |eY a i| ≤ 196)
include hL hN hW hY
/-- The three parts pass and overflow independently. -/
theorem mean_three (σw : Sorting 6) (σk : Sorting 3) (σf : Sorting 2) :
    mean middleDraw (fun x => ind (Spills σw (leakW x.2 (eW (tops x.2)))) *
      (ind (Spills σk (keptOf (leakY x.1 (eY (tops x.2))))) * ind (Spills σf (freshOf (leakY x.1 (eY (tops x.2))))))) =
      .ofReal (allPass * (σw.rate (631 / 523383) * (σk.rate (631 / 1048183) * σf.rate (631 / 1048183)))) := by
  have k0 := overRate_nonneg σk (r := 631 / 1048183) (by norm_num) (by norm_num)
  have w0 := overRate_nonneg σw (r := 631 / 523383) (by norm_num) (by norm_num)
  have inner (a : Tops) : mean (nonce 5) (fun y => ind (Spills σk (keptOf (leakY y (eY a)))) *
      ind (Spills σf (freshOf (leakY y (eY a))))) = .ofReal ((1048183 / 1048576) ^ (3 * 256) * σk.rate (631 / 1048183)) *
        .ofReal ((1048183 / 1048576) ^ (2 * 256) * σf.rate (631 / 1048183)) := by
    simp only [mean_nonce_join, keptOf_leakY, freshOf_leakY, keptOf_join, freshOf_join, mean_mul, mean_mul_const]
    rw [mean_spillsY hN σk (e := keptOf (eY a)) fun _ => hY a _, mean_spillsY hN σf (e := freshOf (eY a)) fun _ => hY a _]
  rw [mean_middle_parts, mean_comm]
  simp only [mean_mul, inner, mean_mul_const]
  rw [mean_spillsW hL σw hW, allPass]
  generalize hx : ((8374128 : ℝ) / 8380417) ^ (6 * 256) = x
  generalize hy : ((1048183 : ℝ) / 1048576) ^ (3 * 256) = y
  generalize ((1048183 : ℝ) / 1048576) ^ (2 * 256) = z
  have x0 : 0 ≤ x := hx ▸ pow_nonneg (by norm_num) _
  have y0 : 0 ≤ y := hy ▸ pow_nonneg (by norm_num) _
  rw [← ENNReal.ofReal_mul (mul_nonneg y0 k0), ← ENNReal.ofReal_mul (mul_nonneg x0 w0)]
  exact congrArg _ (by ring)

/-- In the middle run, all places pass and a part overflows with chance at most `0.195356 δ`. -/
theorem middle_over (σ : Slots) :
    mean middleDraw (fun x => ind ((∀ k, ¬ Refused (leakW x.2 (eW (tops x.2)) k)) ∧
      (∀ i, ¬ Refused (leakY x.1 (eY (tops x.2)) i)) ∧ σ.Over (leakW x.2 (eW (tops x.2))) (leakY x.1 (eY (tops x.2))))) ≤
      .ofReal (0.195356 * σ.delta) := by
  have point (lw : Leak 6) (ly : Leak 5) : ind ((∀ k, ¬ Refused (lw k)) ∧ (∀ i, ¬ Refused (ly i)) ∧ σ.Over lw ly) ≤
      ind (Spills σ.low lw) * (ind (Spills (always 3) (keptOf ly)) * ind (Spills (always 2) (freshOf ly))) +
      ind (Spills (always 6) lw) * (ind (Spills σ.kept (keptOf ly)) * ind (Spills (always 2) (freshOf ly))) +
      ind (Spills (always 6) lw) * (ind (Spills (always 3) (keptOf ly)) * ind (Spills σ.fresh (freshOf ly))) := by
    simp only [← ind_and]
    refine le_trans (ind_mono fun ⟨a, b, c⟩ => ?_) ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
    obtain ⟨bk, bf⟩ := (forall_parts ly fun x => ¬ Refused x).1 b
    rcases c with c | c | c
    · exact .inl (.inl ⟨⟨a, c⟩, ⟨bk, trivial⟩, bf, trivial⟩)
    · exact .inl (.inr ⟨⟨a, trivial⟩, ⟨bk, c⟩, bf, trivial⟩)
    · exact .inr ⟨⟨a, trivial⟩, ⟨bk, trivial⟩, bf, c⟩
  refine (mean_mono _ fun x _ => point _ _).trans ?_
  have k0 := overRate_nonneg σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have f0 := overRate_nonneg σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have w0 := overRate_nonneg σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have a0 := allPass_nonneg
  rw [mean_add, mean_add, mean_three hL hN hW hY, mean_three hL hN hW hY, mean_three hL hN hW hY]
  simp only [rate_always, mul_one, one_mul]
  rw [← ENNReal.ofReal_add (mul_nonneg a0 w0) (mul_nonneg a0 k0),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg a0 w0) (mul_nonneg a0 k0)) (mul_nonneg a0 f0), ← mul_add, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right allPass_le (overDelta_nonneg σ))

/-- In the real run the same event has chance at most `0.195356 δ + ε_w`. -/
theorem real_over (σ : Slots) (B : ℕ) (A : Mat) :
    mean (realDraw A) (fun x => ind ((∀ k, ¬ Refused (leakW x.2 (eW (tops x.2)) k)) ∧
      (∀ i, ¬ Refused (leakY x.1 (eY (tops x.2)) i)) ∧ σ.Over (leakW x.2 (eW (tops x.2))) (leakY x.1 (eY (tops x.2))))) ≤
      .ofReal (0.195356 * σ.delta + wide B A) := by
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (overDelta_nonneg σ)) (wide_nonneg B A)]
  exact (leaks_real_le B A eW eY (φ := fun _ lw ly => ind ((∀ k, ¬ Refused (lw k)) ∧ (∀ i, ¬ Refused (ly i)) ∧ σ.Over lw ly))
    fun _ _ _ => ind_le_one _).trans (add_le_add (middle_over hL hN hW hY σ) le_rfl)
end ExactSeeds.Proof

import ExactSeeds.Proof.OnePlan
import ExactSeeds.Proof.OneJoin
/-! # The chance that all places pass in the middle run, with and without an overflow -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open scoped BigOperators ENNReal

theorem rate_nonneg' {n : ℕ} (σ : Sorting n) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : 0 ≤ σ.rate r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg r0 _) (pow_nonneg (sub_nonneg.2 r1) _)

/-- The sorting that always overflows. -/
def always (n : ℕ) : Sorting n := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩
theorem always_rate (n : ℕ) (r : ℝ) : (always n).rate r = 1 := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin (n * 256)) r (1 - r)
  rw [Fintype.card_fin, add_sub_cancel, one_pow] at h
  rw [← h, Sorting.rate]
  exact sum_congr (filter_true_of_mem fun _ _ => trivial) fun _ _ => rfl

/-- The chance that a part of the nonce passes at all places and overflows. -/
theorem nonce_over (hN : MiddleNonce) (n : ℕ) (σ : Sorting n) :
    mean (nonce n) (fun y => ind (AllPass (leakY y 0) ∧ σ.Over (near (leakY y 0)))) =
      .ofReal ((1048183 / 1048576) ^ (n * 256) * σ.rate (631 / 1048183)) := by
  rw [mean_ind, ← hN n σ 0 fun _ => by norm_num, ENNReal.ofReal_toReal (event_ne_top _ _)]
  rfl
/-- The chance that a part of the nonce passes at all places. -/
theorem nonce_pass (hN : MiddleNonce) (n : ℕ) :
    mean (nonce n) (fun y => ind (AllPass (leakY y 0))) = .ofReal ((1048183 / 1048576) ^ (n * 256)) := by
  have h := nonce_over hN n (always n)
  rw [always_rate, mul_one] at h
  rw [← h]
  exact congrArg _ (funext fun y => ind_congr ⟨fun a => ⟨a, trivial⟩, fun a => a.1⟩)

theorem sum_tops : ∑ _a : Tops, (1 : ℝ≥0∞) = 16 ^ 1536 := by
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_one, Nat.cast_pow, Nat.cast_ofNat]
theorem share_eq (n : ℕ) : (523383 / 8380417 : ℝ≥0∞) ^ n * 16 ^ n = .ofReal ((8374128 / 8380417) ^ n) := by
  rw [← mul_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  norm_num

/-- The chance that the low part passes at all places and overflows. -/
theorem low_over (hO : LowOver) (σ : Sorting 6) :
    mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w 0) ∧ σ.Over (near (leakW w 0)))) =
      .ofReal ((8374128 / 8380417) ^ 1536 * σ.rate (631 / 523383)) := by
  have h := hO σ 0 (fun _ => 1) fun _ _ => by norm_num
  simp only [mul_one, Pi.zero_apply] at h
  rw [h, sum_tops, mul_right_comm, share_eq, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
/-- The chance that the low part passes at all places. -/
theorem low_pass (hO : LowOver) :
    mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w 0))) = .ofReal ((8374128 / 8380417) ^ 1536) := by
  have h := low_over hO (always 6)
  rw [always_rate, mul_one] at h
  rw [← h]
  exact congrArg _ (funext fun y => ind_congr ⟨fun a => ⟨a, trivial⟩, fun a => a.1⟩)

theorem mean_middle_draw (g : Draw → ℝ≥0∞) :
    mean middleDraw g = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun w => g (y, w) := by
  simp only [middleDraw, mean_bind', mean_pure']
/-- Events on the two sides of a middle draw are independent. -/
theorem middle_both (P : Vec 6 Fq → Prop) (Q : Vec 5 ℤ → Prop) :
    mean middleDraw (fun x => ind (P x.2 ∧ Q x.1)) =
      mean (unif (Vec 6 Fq)) (fun w => ind (P w)) * mean (nonce 5) fun y => ind (Q y) := by
  simp only [mean_middle_draw, ind_and, mean_mul_const, mean_mul]
/-- Events on the two parts of a nonce are independent. -/
theorem nonce_both (P : Vec 3 ℤ → Prop) (Q : Vec 2 ℤ → Prop) :
    mean (nonce 5) (fun y => ind (P (keptOf y) ∧ Q (freshOf y))) =
      mean (nonce 3) (fun k => ind (P k)) * mean (nonce 2) fun f => ind (Q f) := by
  simp only [mean_nonce_join, keptOf_join, freshOf_join, ind_and, mean_mul_const, mean_mul]

theorem allPass_parts (y : Vec 5 ℤ) :
    AllPass (leakY y 0) ↔ AllPass (leakY (keptOf y) 0) ∧ AllPass (leakY (freshOf y) 0) :=
  forall_parts (fun x => ¬ Refused x) (leakY y 0)

theorem rho_split : ((1048183 : ℝ) / 1048576) ^ (3 * 256) * (1048183 / 1048576) ^ (2 * 256) = (1048183 / 1048576) ^ 1280 := by
  rw [← pow_add]

theorem kept_over (hN : MiddleNonce) (σ : Sorting 3) :
    mean (nonce 5) (fun y => ind (AllPass (leakY y 0) ∧ σ.Over (near (keptOf (leakY y 0))))) =
      .ofReal ((1048183 / 1048576) ^ 1280 * σ.rate (631 / 1048183)) := by
  have h := nonce_both (fun k => AllPass (leakY k 0) ∧ σ.Over (near (leakY k 0))) fun f => AllPass (leakY f 0)
  rw [nonce_over hN, nonce_pass hN, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by norm_num) _)
    (rate_nonneg' _ (by norm_num) (by norm_num))), mul_right_comm, rho_split] at h
  rw [← h]
  refine congrArg _ (funext fun y => ind_congr ?_)
  rw [allPass_parts, show keptOf (leakY y 0) = leakY (keptOf y) 0 from rfl]
  tauto
theorem fresh_over (hN : MiddleNonce) (σ : Sorting 2) :
    mean (nonce 5) (fun y => ind (AllPass (leakY y 0) ∧ σ.Over (near (freshOf (leakY y 0))))) =
      .ofReal ((1048183 / 1048576) ^ 1280 * σ.rate (631 / 1048183)) := by
  have h := nonce_both (fun k => AllPass (leakY k 0)) fun f => AllPass (leakY f 0) ∧ σ.Over (near (leakY f 0))
  rw [nonce_over hN, nonce_pass hN, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ← mul_assoc, rho_split] at h
  rw [← h]
  refine congrArg _ (funext fun y => ind_congr ?_)
  rw [allPass_parts, show freshOf (leakY y 0) = leakY (freshOf y) 0 from rfl]
  tauto

/-- All places pass with chance at most 0.1954. -/
theorem all_pass_le (hO : LowOver) (hN : MiddleNonce) :
    mean middleDraw (fun x => ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0))) ≤ .ofReal 0.1954 := by
  rw [middle_both (fun w => AllPass (leakW w 0)) fun y => AllPass (leakY y 0), low_pass hO, nonce_pass hN,
    ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), mul_comm]
  exact ENNReal.ofReal_le_ofReal LowerBounds.Exact.numbers

/-- All places pass and a part overflows with chance at most `0.1954 δ`. -/
theorem all_pass_over_le (hO : LowOver) (hN : MiddleNonce) (σ : Slots) :
    mean middleDraw (fun x => ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ σ.Over (leakW x.2 0) (leakY x.1 0))) ≤
      .ofReal (0.1954 * σ.delta) := by
  have r1 := rate_nonneg' σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have r2 := rate_nonneg' σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have r3 := rate_nonneg' σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have num := LowerBounds.Exact.numbers
  have p1 : (0 : ℝ) ≤ (8374128 / 8380417) ^ 1536 := pow_nonneg (by norm_num) _
  have p2 : (0 : ℝ) ≤ (1048183 / 1048576) ^ 1280 := pow_nonneg (by norm_num) _
  have a := middle_both (fun w => AllPass (leakW w 0) ∧ σ.low.Over (near (leakW w 0))) fun y => AllPass (leakY y 0)
  have b := middle_both (fun w => AllPass (leakW w 0))
    fun y => AllPass (leakY y 0) ∧ σ.kept.Over (near (keptOf (leakY y 0)))
  have c := middle_both (fun w => AllPass (leakW w 0))
    fun y => AllPass (leakY y 0) ∧ σ.fresh.Over (near (freshOf (leakY y 0)))
  rw [low_over hO, nonce_pass hN, show ((1048183 : ℝ) / 1048576) ^ (5 * 256) = (1048183 / 1048576) ^ 1280 from rfl,
    ← ENNReal.ofReal_mul (mul_nonneg p1 r1)] at a
  rw [low_pass hO, kept_over hN, ← ENNReal.ofReal_mul p1] at b
  rw [low_pass hO, fresh_over hN, ← ENNReal.ofReal_mul p1] at c
  generalize ((8374128 : ℝ) / 8380417) ^ 1536 = u at *
  generalize ((1048183 : ℝ) / 1048576) ^ 1280 = v at *
  have sum : ENNReal.ofReal (u * σ.low.rate (631 / 523383) * v) + (.ofReal (u * (v * σ.kept.rate (631 / 1048183))) +
      .ofReal (u * (v * σ.fresh.rate (631 / 1048183)))) ≤ .ofReal (0.1954 * σ.delta) := by
    have n2 := mul_nonneg p1 (mul_nonneg p2 r2)
    have n3 := mul_nonneg p1 (mul_nonneg p2 r3)
    rw [← ENNReal.ofReal_add n2 n3, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg p1 r1) p2) (add_nonneg n2 n3)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right num (add_nonneg (add_nonneg r1 r2) r3)
    rw [Slots.delta]
    linarith
  refine le_trans ?_ sum
  rw [← a, ← b, ← c, ← mean_add, ← mean_add]
  refine mean_mono _ fun x _ => le_trans (ind_mono ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
  rintro ⟨h1, h2, h | h | h⟩
  · exact .inl ⟨⟨h1, h⟩, h2⟩
  · exact .inr (.inl ⟨h1, h2, h⟩)
  · exact .inr (.inr ⟨h1, h2, h⟩)
end ExactSeeds.Proof.One

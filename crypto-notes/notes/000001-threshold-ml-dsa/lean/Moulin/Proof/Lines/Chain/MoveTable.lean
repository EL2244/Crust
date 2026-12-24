import Moulin.Proof.Lines.Chain.MoveGauss
import Moulin.Proof.Lines.Chain.MoveRows
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open scoped ENNReal

section
variable {β : Type} [Fintype β] [Nonempty β] {f : β → ℝ} {c t F : ℝ}
theorem markov (f0 : ∀ b, 0 ≤ f b) (ht : 0 ≤ t) (h : ¬ avg (unif β) (fun b => .ofReal (f b)) ≤ .ofReal c) :
    1 ≤ xp (-(t * (Fintype.card β * c))) * ∏ b, xp (t * f b) := by
  have p : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [avg_unif f0] at h
  have l : Fintype.card β * c ≤ ∑ b, f b :=
    (le_div_iff₀' p).1 (le_of_not_ge fun x => h (ENNReal.ofReal_le_ofReal x))
  rw [← xp_sum, ← xp_add, ← mul_sum, ← xp_zero]
  exact xp_mono (by nlinarith)
theorem point_mean (f0 : ∀ b, 0 ≤ f b) (f1 : ∀ b, f b ≤ F) (hc : (∑ b, f b) / Fintype.card β ≤ c) (ht : 0 ≤ t)
    (h1 : t * F ≤ 1) : avg (unif β) (fun b => xp (t * f b)) ≤ xp (t * c + t ^ 2 * F ^ 2) := by
  have p : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have one (b : β) : Real.exp (t * f b) ≤ 1 + t ^ 2 * F ^ 2 + t * f b := by
    have x0 := mul_nonneg ht (f0 b)
    have x1 := mul_le_mul_of_nonneg_left (f1 b) ht
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t * f b) (by rw [abs_of_nonneg x0]; linarith))).2
    nlinarith
  rw [avg_unif fun b => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
  rw [div_le_iff₀ p] at hc ⊢
  refine (sum_le_sum fun b _ => one b).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hc ht]
end

theorem exp_nat_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
theorem pow_le_exp {c : ℝ} (h0 : 0 ≤ c) {m : ℕ} (h : c ≤ 2.7182818283 ^ m) (n : ℕ) : c ^ n ≤ Real.exp (n * m) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ h0 (h.trans (exp_nat_ge m)) n
theorem exp_sixteen : Real.exp 16 ≤ 2 ^ 24 := by
  rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 16).trans (by norm_num)
theorem card_box (n : ℕ) : ((Fintype.piFinset fun _ : Fin n => Icc (-500 : ℤ) 500).card : ℝ) ≤ Real.exp (n * (7 : ℕ)) := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_exp (Nat.cast_nonneg _) (by rw [Int.card_Icc, show ((500 : ℤ) + 1 - -500).toNat = 1001 from rfl]; norm_num) n
theorem card_bytes (n : ℕ) : (Fintype.card (Fin n → Fin 256) : ℝ) ≤ Real.exp (n * (6 : ℕ)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_exp (Nat.cast_nonneg _) (by norm_num) n
theorem card_zmod (n m : ℕ) [NeZero m] : Fintype.card (Fin n → ZMod m) = m ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_omega : (2 ^ 250 * 2 ^ 30 : ℝ) ≤ Fintype.card Omega :=
  le_of_le_of_eq (by norm_num [Moulin.P]) (congrArg Nat.cast (card_zmod 12 Moulin.P)).symm

theorem exists_pairs (m n : ℕ) (P : (Fin n → ℤ) → Prop) (hP : ∀ s, P s → ∀ i, s i ∈ Icc (-500 : ℤ) 500) :
    ∃ K : Finset ((Fin m → Fin 256) × (Fin n → ℤ)), (∀ k, k ∈ K ↔ P k.2) ∧
      (K.card : ℝ) ≤ Real.exp (m * (6 : ℕ) + n * (7 : ℕ)) := by
  refine ⟨univ ×ˢ (Fintype.piFinset fun _ => Icc (-500 : ℤ) 500).filter P, fun k => ?_, ?_⟩
  · simp only [mem_product, mem_univ, true_and, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => h.2, fun h => ⟨hP _ h, h⟩⟩
  · rw [card_product, Nat.cast_mul, card_univ, Real.exp_add]
    exact mul_le_mul (card_bytes m) (le_trans (Nat.cast_le.2 (card_filter_le _ _)) (card_box n)) (Nat.cast_nonneg _)
      (Real.exp_pos _).le
theorem small_of_cap (s1 : Vec 5 ℤ) (h : norm2 s1 ≤ 250040) (i : Fin (5 * 256)) : s1 i ∈ Icc (-500 : ℤ) 500 := by
  have : ((s1 i : ℝ)) ^ 2 ≤ 250040 :=
    (single_le_sum (f := fun i => (s1 i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have : s1 i ^ 2 ≤ 250040 := by exact_mod_cast this
  rw [mem_Icc]; constructor <;> nlinarith
def pairs : Finset (Dig × Vec 5 ℤ) := (exists_pairs 64 (5 * 256) _ small_of_cap).choose
theorem mem_pairs (k : Dig × Vec 5 ℤ) : k ∈ pairs ↔ norm2 k.2 ≤ 250040 :=
  (exists_pairs 64 (5 * 256) _ small_of_cap).choose_spec.1 k
theorem card_pairs : (pairs.card : ℝ) ≤ Real.exp 9344 :=
  (exists_pairs 64 (5 * 256) _ small_of_cap).choose_spec.2.trans_eq (by norm_num)
def point (a : ℝ) (s1 : Vec 5 ℤ) (w : Weights) : ℝ≥0∞ := xp (1 / 2 ^ 149 * Real.exp (lam a * rows w s1))
def against (a : ℝ) : ℝ≥0∞ := xp (-(1 / 2 ^ 149 * (Fintype.card Omega * (Psi a ^ 21 + 1 / 2 ^ 100))))
variable {a : ℝ}
theorem unfair_cover {g : (z : Ora) → z.Ans} (h : ¬ Fair a g) :
    1 ≤ ∑ k ∈ pairs, against a * ∏ ω : Omega, point a k.2 (g (.tie k.1 ω)) := by
  obtain ⟨rid, h⟩ := not_forall.1 h
  obtain ⟨s1, h⟩ := not_forall.1 h
  obtain ⟨hs, h⟩ := Classical.not_imp.1 h
  refine (markov (fun _ => (Real.exp_pos _).le) (t := 1 / 2 ^ 149) (by norm_num) h).trans ?_
  exact single_le_sum (f := fun k : Dig × Vec 5 ℤ => against a * ∏ ω : Omega, point a k.2 (g (.tie k.1 ω)))
    (fun _ _ => zero_le) (a := (rid, s1)) ((mem_pairs _).2 hs)
theorem unfair_one (ha : 1 < a) (hb : a ≤ 2 ^ 16) {s1 : Vec 5 ℤ} (h : norm2 s1 ≤ 250040) :
    against a * ∏ _ω : Omega, avg (unif Weights) (point a s1) ≤ xp (-2 ^ 30) := by
  have top (w : Weights) : Real.exp (lam a * rows w s1) ≤ 2 ^ 24 := (Real.exp_le_exp.2
    ((mul_le_mul_of_nonneg_left (rows_le w h) (lam_pos ha).le).trans (lam_rows ha hb))).trans exp_sixteen
  have m := point_mean (t := 1 / 2 ^ 149) (fun _ => (Real.exp_pos _).le) top (rows_mean ha hb h) (by norm_num) (by norm_num)
  have N := card_omega
  rw [prod_const, card_univ, against]
  refine (mul_le_mul_right (pow_le_pow_left' m _) _).trans ?_
  rw [xp_pow, ← xp_add]
  refine xp_mono ?_
  generalize (Fintype.card Omega : ℝ) = n at N ⊢
  generalize Psi a ^ 21 = y
  have : -(1 / 2 ^ 149 * (n * (y + 1 / 2 ^ 100))) + n * (1 / 2 ^ 149 * y + (1 / 2 ^ 149) ^ 2 * (2 ^ 24) ^ 2) =
      -(n / 2 ^ 250) := by ring
  rw [this, neg_le_neg_iff, le_div_iff₀' (by positivity)]
  exact N
theorem unfair_mean (ha : 1 < a) (hb : a ≤ 2 ^ 16) :
    ∑ k ∈ pairs, against a * ∏ _ω : Omega, avg (unif Weights) (point a k.2) ≤ .ofReal eTable := by
  refine (sum_le_card_nsmul _ _ _ fun k hk => unfair_one ha hb ((mem_pairs k).1 hk)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal card_pairs) _).trans ?_
  exact (xp_add ..).symm.le.trans (xp_mono (by norm_num))
end Moulin.Proof.Lines.Chain.Move

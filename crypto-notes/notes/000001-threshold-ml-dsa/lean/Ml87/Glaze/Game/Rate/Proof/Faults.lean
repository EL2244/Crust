import Ml87.Glaze.Game.Statement.KeyRateRefusing
import Ml87.Glaze.Game.Rate.Proof.Wider
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Game.Rate.Proof.Faults` at the constants of ML-DSA-87.
/-! # The chance of a faulty deal -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Classical Finset Real Function
open scoped ENNReal
variable {α ι : Type} {P : PMF α} {E E' : α → Prop} {a b : ℕ} {ρ : Row}

/-- The event has the chance `2⁻ᵇ` at most. -/
def Seldom (P : PMF α) (E : α → Prop) (b : ℕ) : Prop := mean P (fun x => ind (E x)) ≤ 2⁻¹ ^ b

theorem halves (a b : ℕ) : (2 : ℝ≥0∞) ^ a * 2⁻¹ ^ (a + b) = 2⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
theorem Seldom.mono (h : Seldom P E' b) (k : ∀ x, E x → E' x) : Seldom P E b := (mean_ind_mono P fun x _ => k x).trans h
theorem Seldom.anti (h : Seldom P E b) (k : a ≤ b) : Seldom P E a := le_trans h (pow_le_pow_right_of_le_one' (by simp) k)
theorem Seldom.or (h : Seldom P E (1 + b)) (h' : Seldom P E' (1 + b)) : Seldom P (fun x => E x ∨ E' x) b :=
  (mean_ind_or_le P E E').trans ((add_le_add h h').trans_eq (by rw [← two_mul, ← halves 1 b, pow_one]))
theorem Seldom.some [Fintype ι] {F : ι → α → Prop} (hs : Fintype.card ι ≤ 2 ^ a) (h : ∀ i, Seldom P (F i) (a + b)) :
    Seldom P (fun x => ∃ i, F i x) b := by
  have c : (Fintype.card ι : ℝ≥0∞) ≤ 2 ^ a := by exact_mod_cast hs
  refine le_trans (mean_ind_mono P (E' := fun x => ∃ i ∈ univ, F i x) fun x _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩)
    ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_))
  rw [nsmul_eq_mul, card_univ, ← halves a b]
  exact mul_le_mul' c le_rfl
theorem Seldom.never (h : ∀ x, ¬ E x) : Seldom P E b := mean_le P fun x _ => by rw [ind_neg (h x)]; exact bot_le

/-! ## Long entries -/
theorem gauss_long {s : ℝ} {T : ℤ} (hs : s ≠ 0) (T0 : 0 ≤ T) (h : 352 * s ^ 2 ≤ T ^ 2) : Seldom (gauss s) (fun x => T ≤ |x|) 175 := by
  have k := Gauss.tail_abs hs (T := T) (by exact_mod_cast T0)
  refine le_trans (mean_ind_mono _ fun x _ e => by exact_mod_cast e) (k.trans ?_)
  have s0 : 0 < 2 * s ^ 2 := by positivity
  have e1 : exp (-(T : ℝ) ^ 2 / (2 * s ^ 2)) ≤ exp (-1) ^ 176 := by
    rw [← exp_nat_mul]; refine exp_le_exp.2 ?_
    rw [div_le_iff₀ s0]; push_cast; linarith
  have e2 : exp (-1) ≤ 2⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have e3 : 2 * exp (-(T : ℝ) ^ 2 / (2 * s ^ 2)) ≤ 2⁻¹ ^ 175 :=
    (mul_le_mul_of_nonneg_left (e1.trans (pow_le_pow_left₀ (exp_pos _).le e2 176)) two_pos.le).trans_eq (by norm_num)
  refine (ENNReal.ofReal_le_ofReal e3).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem each_long {m : ℕ} (hm : m ≤ 2 ^ 11) {s : ℝ} {T : ℤ} (hs : s ≠ 0) (T0 : 0 ≤ T) (h : 352 * s ^ 2 ≤ T ^ 2) :
    Seldom (each m fun _ => gauss s) (fun x => ∃ k, T ≤ |x k|) 164 :=
  Seldom.some (a := 11) (by rwa [Fintype.card_fin]) fun k =>
    (Gauss.mean_each_coord (fun _ => gauss s) k fun x => ind (T ≤ |x|)).trans_le (gauss_long hs T0 h)
theorem pair_long {v w₁ w₂ : ℚ} {T : ℤ} (h0 : 0 < v ∧ 0 < w₁ ∧ 0 < w₂) (T0 : 0 ≤ T) (h : 352 * (v * w₁ ^ 2) ≤ T ^ 2 ∧ 352 * (v * w₂ ^ 2) ≤ T ^ 2) :
    Seldom (gauss₂ (√v * w₁) (√v * w₂)) (Oversize T) 163 := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast h0.1
  have one {w : ℚ} (w0 : 0 < w) (k : 352 * (v * w ^ 2) ≤ T ^ 2) : √v * (w : ℝ) ≠ 0 ∧ 352 * (√v * (w : ℝ)) ^ 2 ≤ T ^ 2 :=
    ⟨(mul_pos (sqrt_pos.2 v0) (by exact_mod_cast w0)).ne', by rw [mul_pow, sq_sqrt v0.le]; exact_mod_cast k⟩
  refine Seldom.or ?_ ?_
  · unfold Seldom; rw [Gauss.mean_gauss₂]; simp only [mean_const]
    exact each_long (by norm_num) (one h0.2.1 h.1).1 T0 (one h0.2.1 h.1).2
  · unfold Seldom; rw [Gauss.mean_gauss₂]; simp only [mean_const]
    exact each_long (by norm_num) (one h0.2.2 h.2).1 T0 (one h0.2.2 h.2).2
theorem short_sum (s : Finset ι) (c : ι → ℕ) (x : ι → Pair) {D : ℕ} {B : ℤ} (hx : ∀ U ∈ s, ¬ Oversize 501 (x U)) (hc : ∀ U, c U ≤ D)
    (hB : (#s * (D * 500) : ℕ) < B) : ¬ Oversize B (∑ U ∈ s, c U • x U) := by
  have one (y : ι → ℤ) (hy : ∀ U ∈ s, ¬ 501 ≤ |y U|) : ¬ B ≤ |∑ U ∈ s, c U • y U| := by
    refine not_le.2 (lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (D * 500 : ℤ) fun U hU => ?_).trans_eq ?_)) hB)
    · rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hc U) (by have := hy U hU; omega) (abs_nonneg _) (by positivity)
    · rw [nsmul_eq_mul]; push_cast; rfl
  rintro (⟨k, e⟩ | ⟨k, e⟩)
  · rw [Prod.fst_sum, Finset.sum_apply] at e
    exact one (fun U => (x U).1 k) (fun U hU f => hx U hU (.inl ⟨k, f⟩)) e
  · rw [Prod.snd_sum, Finset.sum_apply] at e
    exact one (fun U => (x U).2 k) (fun U hU f => hx U hU (.inr ⟨k, f⟩)) e
theorem long_add {x y : Pair} (h : Oversize (2 ^ 36) (x + y)) (hx : ¬ Oversize (2 ^ 35) x) : Oversize (2 ^ 35) y := by
  rcases h with ⟨k, e⟩ | ⟨k, e⟩
  · have := not_le.1 fun f => hx (.inl ⟨k, f⟩)
    exact .inl ⟨k, by have := e.trans (abs_add_le (x.1 k) (y.1 k)); omega⟩
  · have := not_le.1 fun f => hx (.inr ⟨k, f⟩)
    exact .inr ⟨k, by have := e.trans (abs_add_le (x.2 k) (y.2 k)); omega⟩

/-! ## A rounded sum that meets a given value -/
theorem few_round {w Q : ℤ} (Q0 : 0 < Q) (hw : Q < 2 * w) (r t : ℤ) : {n : ℤ | round (((w * n + r : ℤ) : ℚ) / Q) = t}.encard ≤ (3 : ℕ) := by
  rcases Set.eq_empty_or_nonempty {n : ℤ | round (((w * n + r : ℤ) : ℚ) / Q) = t} with e | ⟨m, hm⟩
  · rw [e]; simp
  refine (Set.encard_le_encard (t := ↑({m - 1, m, m + 1} : Finset ℤ)) fun n hn => ?_).trans ?_
  · have a := abs_sub_round (((w * n + r : ℤ) : ℚ) / Q)
    have b := abs_sub_round (((w * m + r : ℤ) : ℚ) / Q)
    rw [show round _ = t from hn, abs_le] at a
    rw [show round _ = t from hm, abs_le] at b
    have q : (0 : ℚ) < Q := by exact_mod_cast Q0
    have k : |((w * n + r : ℤ) : ℚ) / Q - ((w * m + r : ℤ) : ℚ) / Q| ≤ 1 := abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    rw [← sub_div, abs_div, abs_of_pos q, div_le_one q, ← Int.cast_sub, ← Int.cast_abs, Int.cast_le, abs_le] at k
    have u : n - m < 2 := by by_contra f; nlinarith [k.2]
    have l : -2 < n - m := by by_contra f; nlinarith [k.1]
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_le_three
theorem gauss_few {s : ℝ} (hs : 3 ≤ s) {A : Set ℤ} (h : A.encard ≤ (3 : ℕ)) : mean (gauss s) (fun x => ind (x ∈ A)) ≤ 2⁻¹ := by
  have d : Gauss.delta 2 ≤ 1 / 8 := Gauss.delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show -(112.9 : ℝ) ≤ -((3 : ℕ) : ℝ) by norm_num)).trans_eq (by rw [rpow_neg two_pos.le, rpow_natCast]; norm_num))
  have r : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have t : 6 ≤ Gauss.theta s 0 := le_trans (by
    have : 7.5 ≤ s * √(2 * π) := by nlinarith
    nlinarith) (Gauss.theta_mem two_pos (by linarith) 0).1
  refine (mean_ind_mem_le _ (ε := .ofReal 6⁻¹) (fun x => (Gauss.gauss_le (by linarith) 0 x).trans
    (ENNReal.ofReal_le_ofReal (inv_anti₀ (by norm_num) t))) A 3 h).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
  norm_num
theorem each_few {m : ℕ} (hm : 200 ≤ m) {s : ℝ} (hs : 3 ≤ s) {A : Fin m → Set ℤ} (h : ∀ k, (A k).encard ≤ (3 : ℕ)) :
    Seldom (each m fun _ => gauss s) (fun x => ∀ k, x k ∈ A k) 200 := by
  refine Seldom.anti (le_trans (mean_mono _ (g' := fun x => ∏ k, ind (x k ∈ A k)) fun x _ => ?_) ?_) hm
  · by_cases e : ∀ k, x k ∈ A k
    · rw [ind_pos e, prod_eq_one fun k _ => ind_pos (e k)]
    · rw [ind_neg e]; exact bot_le
  · rw [Gauss.mean_each_prod (fun _ => gauss s) fun k x => ind (x ∈ A k)]
    exact (prod_le_pow_card _ _ _ fun k _ => gauss_few hs (h k)).trans_eq (by rw [card_univ, Fintype.card_fin])

/-! ## The deal -/
theorem wide_eq (ρ : Row) (v : ℚ) : wide ρ v = gauss₂ (√v * (ρ.width.1 : ℚ)) (√v * (ρ.width.2 : ℚ)) := rfl
/-- The numbers of a row that the bounds read. -/
def Fit (ρ : Row) : Prop := ρ.N ≤ 25 ∧ (ρ.N - 1).choose (ρ.T - 1) * (ρ.D * 500) < 2 ^ 40 ∧ (0 < ρ.α ∧ 0 < ρ.width.1 ∧ 0 < ρ.width.2) ∧
  (352 * (ρ.α * ρ.width.1 ^ 2) ≤ (501 : ℤ) ^ 2 ∧ 352 * (ρ.α * ρ.width.2 ^ 2) ≤ (501 : ℤ) ^ 2) ∧
  ∀ v ∈ ρ.α₀, 0 < v ∧ 352 * (v * ρ.width.1 ^ 2) ≤ (2 ^ 35 : ℤ) ^ 2 ∧ 352 * (v * ρ.width.2 ^ 2) ≤ (2 ^ 35 : ℤ) ^ 2
theorem rows_fit : ∀ ρ ∈ rows, Fit ρ := by unfold Fit; decide +kernel
theorem rows_own : ∀ ρ ∈ rows.take 9, (∃ v ∈ ρ.groups[0]?, 9 ≤ v * ρ.width.1 ^ 2 ∧ 0 < ρ.width.1) ∧ 0 < (ρ.Q : ℤ) ∧ ρ.Q < 2 * ρ.weight 1 1 := by decide +kernel

/-- An event of a deal, with the estimate of one group drawn last. -/
theorem seldom_deal {F : Deal ρ → Prop} (G : Finset (Party ρ)) (h : ∀ s e, Seldom ((ρ.noise G).elim (pure 0) fun a =>
    (∑ U with Disjoint U.1 G, s U + ·) <$> wide ρ a) (fun n => F ⟨s, update e G n⟩) b) : Seldom (deal ρ) F b := by
  unfold Seldom deal
  simp only [mean_bind', mean_pure']
  refine mean_le _ fun s _ => ?_
  rw [indep_update _ G, mean_bind]
  refine mean_le _ fun e _ => ?_
  rw [mean_map]
  exact h s e
/-- Some piece has a long entry. -/
def Big (d : Deal ρ) : Prop := ∃ U, Oversize 501 (d.piece U)
theorem card_sets (h : Fit ρ) : Fintype.card (Finset (Party ρ)) ≤ 2 ^ 25 := by
  rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos h.1
theorem card_pieces (h : Fit ρ) : Fintype.card (PieceSet ρ) ≤ 2 ^ 25 := (Fintype.card_subtype_le _).trans (card_sets h)
theorem big_seldom (h : Fit ρ) : Seldom (deal ρ) Big 138 := Seldom.some (a := 25) (card_pieces h) fun U => by
  have := Subgaussian.mean_pi_apart (fun _ : PieceSet ρ => wide ρ ρ.α) U (fun x => ind (Oversize 501 x)) (fun _ => 1) fun _ _ => rfl
  unfold Seldom
  simp only [deal, mean_bind', mean_pure', mean_const, indep_eq_pi, mul_one] at this ⊢
  rw [this, wide_eq]
  exact pair_long h.2.2.1 (by norm_num) h.2.2.2.1
theorem centre_seldom (h : Fit ρ) : Seldom (deal ρ) (fun d => Oversize (2 ^ 36) (d.estimate ∅) ∧ ¬ Big d) 163 := by
  refine seldom_deal ∅ fun s e => ?_
  simp only [update_self, Row.noise, if_true]
  rcases a : ρ.α₀ with _ | v
  · unfold Seldom
    rw [Option.elim, mean_pure', ind_neg]
    · exact bot_le
    · rintro ⟨⟨k, f⟩ | ⟨k, f⟩, -⟩ <;> simp at f <;> omega
  · obtain ⟨v0, k⟩ := h.2.2.2.2 v a
    unfold Seldom
    rw [Option.elim, mean_map', wide_eq]
    refine Seldom.mono (pair_long ⟨v0, h.2.2.1.2⟩ (by norm_num) k) fun n hn => long_add hn.1 ?_
    have := short_sum (univ.filter fun U : PieceSet ρ => Disjoint U.1 ∅) (fun _ => 1) s (D := 1) (B := 2 ^ 35)
      (fun U _ f => hn.2 ⟨U, f⟩) (fun _ => le_rfl) (by
        have := (card_le_univ (univ.filter fun U : PieceSet ρ => Disjoint U.1 ∅)).trans (card_pieces h)
        omega)
    simpa only [one_smul] using this
theorem share_short (h : Fit ρ) {d : Deal ρ} (hd : ¬ Big d) (S i) : ¬ Oversize (2 ^ 40) ((d.heldBy i).share S i) := by
  refine short_sum _ _ _ (D := ρ.D) (fun U hU f => hd ⟨U, ?_⟩) (fun _ => Nat.div_le_self ..) ?_
  · simpa only [Deal.heldBy, if_neg (mem_filter.1 hU).2] using f
  · have c : #(univ.filter fun U : PieceSet ρ => i ∉ U.1) ≤ (ρ.N - 1).choose (ρ.T - 1) := by
      refine (card_le_card_of_injOn (t := powersetCard (ρ.T - 1) (univ.erase i)) (·.1) (fun U hU => ?_) Subtype.val_injective.injOn).trans_eq ?_
      · exact mem_coe.2 (mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hU)).2⟩, U.2⟩)
      · rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.mul_le_mul_right _ c).trans_lt h.2.1
/-- A rest is zero with chance at most `2⁻²⁰⁰`: at most three values of an entry of the party's own estimate round to a given value. -/
theorem bare_own (z : Size) (h : ρ.sized z ∈ rows.take 9) {S : Finset (Party ρ)} {i : Party ρ} (hi : i ∈ S) :
    Seldom (deal ρ) (fun d => (d.heldBy i).share S i - (ρ.sized z).cut S i (d.heldBy i).estimate = 0) 200 := by
  obtain ⟨⟨v, hv, v9, w0⟩, Q0, hw⟩ := rows_own _ h
  refine seldom_deal {i} fun s e => ?_
  have nv : ρ.noise {i} = some v := by rw [Row.noise, if_neg (singleton_ne_empty i), card_singleton]; exact hv
  have w0 : (0 : ℝ) < (ρ.width.1 : ℚ) := by exact_mod_cast w0
  have v9 : (9 : ℝ) ≤ v * (ρ.width.1 : ℚ) ^ 2 := by exact_mod_cast v9
  have s3 : 3 ≤ √v * ((ρ.width.1 : ℚ) : ℝ) := by
    rw [← sqrt_sq w0.le, ← sqrt_mul (by nlinarith [sq_nonneg ((ρ.width.1 : ℚ) : ℝ), pow_pos w0 2])]
    exact le_sqrt_of_sq_le (by linarith)
  generalize hσ : (ρ.sized z).weight = wt at hw
  unfold Seldom
  rw [nv, Option.elim, mean_map', wide_eq, Gauss.mean_gauss₂]
  generalize ∑ U with Disjoint U.1 {i}, s U = c
  let r : Pair := ∑ G ∈ (univ.filter (i ∈ ·)).erase {i}, wt #G #(G ∩ S) • e G
  refine le_trans (mean_mono _ fun x _ => mean_le _ fun y _ => ind_mono fun f k => ?_) (each_few (by norm_num) s3 fun k =>
    few_round Q0 hw (wt 1 1 * c.1 k + r.1 k) (((Deal.heldBy ⟨s, e⟩ i).share S i).1 k))
  have sum : ∑ G with i ∈ G, wt #G #(G ∩ S) • (Deal.heldBy ⟨s, update e {i} (c + (x, y))⟩ i).estimate G = wt 1 1 • (c + (x, y)) + r := by
    rw [← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ {i}, mem_singleton_self i⟩)]
    congr 1
    · simp [Deal.heldBy, singleton_inter_of_mem hi]
    · exact sum_congr rfl fun G hG => by
        simp [Deal.heldBy, (mem_filter.1 (mem_erase.1 hG).2).2, update_of_ne (mem_erase.1 hG).1]
  have f := congrFun (congrArg Prod.fst (sub_eq_zero.1 f)) k
  simp only [Row.cut, hσ] at f
  refine Eq.trans ?_ f.symm
  congr 3
  refine Eq.trans ?_ (congrFun (congrArg Prod.fst sum.symm) k)
  show _ = wt 1 1 * (c.1 k + x k) + r.1 k
  ring
theorem bare_seldom (z : Size) (h : ρ.sized z ∈ rows) {S : Finset (Party ρ)} {i : Party ρ} (hi : i ∈ S) : Seldom (deal ρ)
    (fun d => (d.heldBy i).share S i - (ρ.sized z).cut S i (d.heldBy i).estimate = 0 ∧ (d.heldBy i).share S i ≠ 0) 200 := by
  rcases List.mem_append.1 ((List.take_append_drop 9 rows).symm ▸ h) with k | k
  · exact (bare_own z k hi).mono fun _ e => e.1
  · exact Seldom.never fun d e => e.2 (by simpa only [cut_even k, sub_zero] using e.1)

theorem faultsRare : FaultsRare := by
  intro ρ h Δ cut ro
  have fit := rows_fit ρ h
  have bare : Seldom (deal ρ) (fun d => ∃ S, ∃ i, i ∈ S ∧ Δ.rest d S i = 0 ∧ (d.heldBy i).share S i ≠ 0) 170 :=
    Seldom.some (a := 25) (card_sets fit) fun S => Seldom.some (a := 5) (by have := fit.1; rw [Fintype.card_fin]; omega) fun i => by
      by_cases hi : i ∈ S
      · exact (bare_seldom _ (ro #S) hi).mono fun d e => ⟨by have := e.2.1; rwa [Dealer.rest, cut] at this, e.2.2⟩
      · exact Seldom.never fun _ e => hi e.1
  rw [← mean_ind]
  refine Seldom.mono (b := 100) (((big_seldom fit).anti (by norm_num)).or (Seldom.or (b := 101) ((centre_seldom fit).anti (by norm_num))
    (bare.anti (by norm_num)))) fun d hd => ?_
  by_cases big : Big d
  · exact .inl big
  rcases hd with ⟨-, e⟩ | ⟨S, -, -, i, hi, e | e⟩
  exacts [.inr (.inl ⟨e, big⟩), .inr (.inr ⟨S, i, hi, e⟩), absurd e (share_short fit big S i)]
end Glaze.Game.Rate

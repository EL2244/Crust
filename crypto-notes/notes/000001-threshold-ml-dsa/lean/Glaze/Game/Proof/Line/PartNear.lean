import Glaze.Game.Proof.Line.Plan
/-! # The part of a round -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open scoped ENNReal
namespace Part

/-! ## A pick among three -/
theorem below_count {N k : ℕ} (pos : 0 < N) (le : k ≤ N) : (N : ℝ≥0∞) * mean (Common.unif (Fin (N - 1 + 1))) (fun r => ind (r.val < k)) = k := by
  have n0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
  have e := chance_apply (a := k) pos
  rw [← mean_ind_eq, chance, mean_map, min_eq_left (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast le))] at e
  simp only [decide_eq_true_eq] at e
  rw [e, ENNReal.mul_div_cancel n0 (ENNReal.natCast_ne_top _)]
theorem pick_eq {a b d : ℕ} (pos : 0 < a + b + d) :
    ((Common.unif (Fin (a + b + d - 1 + 1))).map fun r => if r.val < a then (0 : Fin 3) else if r.val < a + b then 1 else 2) =
      weighted fun j => ((![a, b, d] j : ℕ) : ℝ≥0∞) := by
  have s : ∑' j, ((![a, b, d] j : ℕ) : ℝ≥0∞) = (a + b + d : ℕ) := by simp [tsum_fintype, Fin.sum_univ_three]
  refine PMF.ext fun j => (ENNReal.mul_right_inj (a := (a + b + d : ℕ)) (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top _)).1 ?_
  have w := weighted_apply (w := fun j => ((![a, b, d] j : ℕ) : ℝ≥0∞)) (s ▸ ENNReal.natCast_ne_top _) j
  rw [s] at w
  rw [w, ← mean_ind_eq, mean_map]
  have step {k k' m : ℕ} (e : k' = m + k) (le : k' ≤ a + b + d) {F : Fin (a + b + d - 1 + 1) → Prop} (h : ∀ r, ind (F r) + ind (r.val < k) = ind (r.val < k')) :
      ((a + b + d : ℕ) : ℝ≥0∞) * mean (Common.unif _) (fun r => ind (F r)) = m := by
    have u := below_count pos le
    rw [← funext h, mean_add, mul_add, below_count pos (by omega), e, Nat.cast_add m] at u
    exact (ENNReal.add_left_inj (ENNReal.natCast_ne_top _)).1 u
  fin_cases j
  · refine step (k := 0) (k' := a) rfl (by omega) fun r => ?_
    by_cases x : r.val < a <;> by_cases y : r.val < a + b <;> simp [ind, x, y]
  · refine step (k := a) (k' := a + b) (add_comm ..) (by omega) fun r => ?_
    by_cases x : r.val < a
    · simp [ind, x, show r.val < a + b by omega]
    · by_cases y : r.val < a + b <;> simp [ind, x, y]
  · refine step (k := a + b) (k' := a + b + d) (add_comm ..) le_rfl fun r => ?_
    have z : r.val < a + b + d := by have := r.isLt; omega
    by_cases x : r.val < a
    · simp [ind, x, z, show r.val < a + b by omega]
    · by_cases y : r.val < a + b <;> simp [ind, x, y, z]
theorem weighted_scale {ι : Type} [Inhabited ι] (w : ι → ℝ≥0∞) {k : ℝ≥0∞} (k0 : k ≠ 0) (k1 : k ≠ ⊤) : weighted (fun j => w j * k) = weighted w := by
  unfold weighted
  by_cases h : ∑' x, w x ≠ 0 ∧ ∑' x, w x ≠ ⊤
  · rw [dif_pos h, dif_pos (by rw [ENNReal.tsum_mul_right]; exact ⟨mul_ne_zero h.1 k0, ENNReal.mul_ne_top h.2 k1⟩)]
    refine PMF.ext fun j => ?_
    rw [PMF.normalize_apply, PMF.normalize_apply, ENNReal.tsum_mul_right, ENNReal.mul_inv (.inr k1) (.inr k0), mul_mul_mul_comm,
      ENNReal.mul_inv_cancel k0 k1, mul_one]
  · rw [dif_neg h, dif_neg fun g => h ?_]
    rw [ENNReal.tsum_mul_right] at g
    exact ⟨left_ne_zero_of_mul g.1, fun z => g.2 (by rw [z, ENNReal.top_mul k0])⟩
theorem weighted_real {M M' : Fin 3 → ℝ} {δ : ℝ} (h0 : ∀ j, 0 ≤ M j) (h0' : ∀ j, 0 ≤ M' j) (pos : 0 < ∑ j, M j) (δ0 : 0 ≤ δ) (small : δ ≤ 2⁻¹)
    (h : ∑ j, |M j - M' j| ≤ δ * ∑ j, M j) :
    Common.excess (weighted fun j => .ofReal (M j)) (weighted fun j => .ofReal (M' j)) ≤ .ofReal (2 * δ) := by
  have s := ENNReal.ofReal_sum_of_nonneg (s := univ) fun j _ => h0 j
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine weighted_near (s ▸ ENNReal.ofReal_ne_top) (s ▸ (ENNReal.ofReal_pos.2 pos).ne') ?_ ?_
  · rw [← s, ← ENNReal.ofReal_mul δ0]
    refine le_trans (sum_le_sum fun j _ => ?_) ((ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _).ge.trans (ENNReal.ofReal_le_ofReal h))
    rw [← ENNReal.ofReal_sub _ (h0' j), ← ENNReal.ofReal_sub _ (h0 j)]
    rcases le_total (M j) (M' j) with g | g
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 g), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 g)]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 g), add_zero, abs_of_nonneg (sub_nonneg.2 g)]
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal small

/-! ## Roundings -/
theorem floor_near (k : ℕ) {A : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1) : |((min (2 ^ k) ⌊2 ^ k * A⌋₊ : ℕ) : ℝ) / 2 ^ k - A| ≤ 2⁻¹ ^ k := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  rw [min_eq_right (Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_right p.le A1)), div_sub' p.ne', abs_div, abs_of_pos p, inv_pow,
    div_le_iff₀ p, inv_mul_cancel₀ p.ne', abs_le]
  have := Nat.floor_le (mul_nonneg p.le A0)
  have := Nat.lt_floor_add_one (2 ^ k * A)
  constructor <;> linarith
theorem prod_near {ι : Type} {C : Finset ι} (hC : #C ≤ 19) {m m' : ι → ℝ} (h : ∀ l ∈ C, 1 / 2 ≤ m l ∧ m l ≤ 2 ^ 140 ∧ |m' l - m l| ≤ 2⁻¹ ^ 300) :
    2⁻¹ ^ 19 ≤ ∏ l ∈ C, m l ∧ ∏ l ∈ C, m l ≤ 2 ^ 2660 ∧ |∏ l ∈ C, m' l - ∏ l ∈ C, m l| ≤ 2⁻¹ ^ 290 * ∏ l ∈ C, m l := by
  have m0 (l) (hl : l ∈ C) : 0 ≤ m l := le_trans (by norm_num) (h l hl).1
  have p := prod_nonneg m0
  have lo : ∏ l ∈ C, (1 - 2⁻¹ ^ 299) * m l ≤ ∏ l ∈ C, m' l := prod_le_prod₀ (fun l hl => mul_nonneg (by norm_num) (m0 l hl)) fun l hl => by
    linarith [(abs_le.1 (h l hl).2.2).1, (h l hl).1]
  have hi : ∏ l ∈ C, m' l ≤ ∏ l ∈ C, (1 + 2⁻¹ ^ 299) * m l := prod_le_prod₀ (fun l hl => by linarith [(abs_le.1 (h l hl).2.2).1, (h l hl).1]) fun l hl => by
    linarith [(abs_le.1 (h l hl).2.2).2, (h l hl).1]
  rw [prod_mul_distrib, prod_const] at lo hi
  have a : (1 - 2⁻¹ ^ 290 : ℝ) ≤ (1 - 2⁻¹ ^ 299) ^ #C := le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hC)
  have b : (1 + 2⁻¹ ^ 299 : ℝ) ^ #C ≤ 1 + 2⁻¹ ^ 290 := (pow_le_pow_right₀ (by norm_num) hC).trans (by norm_num)
  have := mul_le_mul_of_nonneg_right a p
  have := mul_le_mul_of_nonneg_right b p
  refine ⟨?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hC).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun l hl => by linarith [(h l hl).1]
  · refine (prod_le_prod₀ m0 fun l hl => (h l hl).2.1).trans ?_
    rw [prod_const]
    exact (pow_le_pow_right₀ (by norm_num) hC).trans_eq (by rw [← pow_mul])
theorem one_part {A M s K : ℝ} (A0 : 0 ≤ A) (hs : |s - A| ≤ 2⁻¹ ^ 4096) (M0 : 0 ≤ M) (M1 : M ≤ 2 ^ 2660) (hK : |K - M| ≤ 2⁻¹ ^ 290 * M) :
    |A * M - s * K| ≤ 2⁻¹ ^ 1400 + 2⁻¹ ^ 290 * (A * M) := by
  have k : |K| ≤ 2 ^ 2661 := by
    have := abs_le.1 hK
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [show A * M - s * K = -((s - A) * K + A * (K - M)) by ring, abs_neg]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul hs k (abs_nonneg _) (by positivity)).trans (by norm_num)
  · rw [abs_mul, abs_of_nonneg A0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hK A0

/-! ## The masses -/
variable {ρ : Row}
/-- The part of a mass that reads no entry. -/
def bareMass (Q : Proposal) (ρ : Row) (n : ℕ) : ℝ := ((∑' y, pointMass Q.I (Q.σ * Q.t) y) * Q.scoresMass).toReal *
  exp (-(Q.σ * Q.t * (Q.edge ρ * unit))) * exp (Q.t * margin ρ Q.σ) ^ n
theorem mass_eq {C : Finset (Party ρ)} {e : Party ρ → Option Entry} {c : Chal} (Q : Proposal) {x : Party ρ → Entry} (hx : ∀ l ∈ C, x l ∈ e l)
    {m : Party ρ → ℝ} (m0 : ∀ l ∈ C, 0 ≤ m l) (hm : ∀ l ∈ C, turnedMass ρ c Q.σ Q.t (x l) = .ofReal (exp (Q.t * margin ρ Q.σ) * m l))
    (top : (∑' y, pointMass Q.I (Q.σ * Q.t) y) * Q.scoresMass ≠ ⊤) : Q.mass C e c = .ofReal (bareMass Q ρ #C * ∏ l ∈ C, m l) := by
  rw [Proposal.mass, prod_congr rfl (g := fun l => .ofReal (exp (Q.t * margin ρ Q.σ) * m l)) fun l hl => by rw [Option.mem_def.1 (hx l hl), Option.elim, hm l hl],
    ← ENNReal.ofReal_prod_of_nonneg fun l hl => mul_nonneg (exp_pos _).le (m0 l hl), ← ENNReal.ofReal_toReal top,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul' (exp_pos _).le, prod_mul_distrib, prod_const, bareMass]
  congr 1; ring
theorem turnedMass_zero (c : Chal) (σ : ℤ) (x : Entry) : turnedMass ρ c σ 0 x = 1 := by
  have := projLaw_prob 256 1
  have : IsProbabilityMeasure shape := by unfold shape; infer_instance
  simp [turnedMass]
end Part

open Part in
theorem partNear (mass : MassNear) : PartNear := by
  intro ρ C e c h o fit
  have T : ρ.T ≤ 20 ∧ 1 ≤ ρ.chain := (by decide : ∀ ρ ∈ rows, ρ.T ≤ 20 ∧ 1 ≤ ρ.chain) ρ o.row
  have hC : #C ≤ 19 := by have := o.one; have := o.sum; omega
  have n : ρ.T - h = #C := by have := o.sum; omega
  obtain ⟨pts, sum⟩ := (masses ρ o.row).2 C h e c o.one o.most o.sum fun l hl => let ⟨x, a, b⟩ := fit l hl; ⟨x, a, b.2.2⟩
  have : Nonempty Entry := ⟨⟨0, 0, 0, 0⟩⟩
  choose! x hx small using fit
  have top (j) : (∑' y, pointMass (proposal ρ h j).I ((proposal ρ h j).σ * (proposal ρ h j).t) y) * (proposal ρ h j).scoresMass ≠ ⊤ := by
    refine ENNReal.mul_ne_top (pts j) ?_
    fin_cases j
    exacts [ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ENNReal.pow_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)]
  let k : Fin 3 → ℕ := ![means C e c, means C e c, 2 ^ (640 * #C)]
  have S : (0 : ℝ) < 2 ^ (640 * #C) := by positivity
  have part (j : Fin 3) : ∃ M : ℝ, (proposal ρ h j).mass C e c = .ofReal (bareMass (proposal ρ h j) ρ #C * M) ∧
      2⁻¹ ^ 19 ≤ M ∧ M ≤ 2 ^ 2660 ∧ |k j / 2 ^ (640 * #C) - M| ≤ 2⁻¹ ^ 290 * M := by
    have em : (means C e c : ℝ) / 2 ^ (640 * #C) = ∏ l ∈ C, (massBy (slope ρ c (tilt ρ) (x l)) : ℝ) / 2 ^ 640 := by
      rw [means, prod_ite_mem, univ_inter, prod_div_distrib, prod_const, pow_mul, Nat.cast_prod]
      exact congrArg (· / _) (prod_congr rfl fun l hl => by rw [Option.mem_def.1 (hx l hl), Option.elim])
    have tilted (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (Q : Proposal) (q : Q.σ = σ) (q' : Q.t = tilt ρ)
        (top : (∑' y, pointMass Q.I (Q.σ * Q.t) y) * Q.scoresMass ≠ ⊤) : ∃ M : ℝ, Q.mass C e c = .ofReal (bareMass Q ρ #C * M) ∧
        2⁻¹ ^ 19 ≤ M ∧ M ≤ 2 ^ 2660 ∧ |means C e c / 2 ^ (640 * #C) - M| ≤ 2⁻¹ ^ 290 * M := by
      choose! m a b d f using fun l hl => mass ρ c σ (tilt ρ) (x l) ⟨o.row, o.fit, hσ, le_rfl, small l hl⟩
      exact ⟨_, mass_eq Q hx (fun l hl => le_trans (by norm_num) (a l hl)) (fun l hl => by rw [q, q', d l hl]) top,
        em ▸ prod_near hC fun l hl => ⟨a l hl, b l hl, (f l hl).1⟩⟩
    fin_cases j
    · exact tilted 1 (.inl rfl) _ rfl rfl (top 0)
    · exact tilted (-1) (.inr rfl) _ rfl rfl (top 1)
    · refine ⟨1, (mass_eq (m := fun _ => 1) (proposal ρ h 2) hx (fun _ _ => zero_le_one) (fun l _ => (turnedMass_zero ..).trans ?_) (top 2)).trans
        (by rw [prod_const_one]; rfl), by norm_num, by norm_num, ?_⟩
      · simp [proposal]
      · rw [show (k ⟨2, by omega⟩ : ℝ) = 2 ^ (640 * #C) from Nat.cast_pow .., div_self S.ne', sub_self, abs_zero]; positivity
  choose M em lo hi near using part
  have A0 (j) : 0 ≤ bareMass (proposal ρ h j) ρ #C := by unfold bareMass; positivity
  have M0 (j) : 0 ≤ M j := le_trans (by positivity) (lo j)
  have w0 (j) := mul_nonneg (A0 j) (M0 j)
  have last : (2⁻¹ ^ 85 : ℝ) ≤ bareMass (proposal ρ h 2) ρ #C * M 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (w0 2), ← em, Proposal.mass]
    have a : (e · |>.elim 1 (turnedMass ρ c (proposal ρ h 2).σ (proposal ρ h 2).t)) = fun _ => 1 := funext fun l => by
      cases e l; exacts [rfl, turnedMass_zero ..]
    have b : ENNReal.ofReal (2⁻¹ ^ 8) ≤ ∑' y, pointMass (Set.Ico 0 ρ.chain) ((1 : ℤ) * 0) y := by
      refine le_trans ?_ (ENNReal.le_tsum (0, 0))
      rw [pointMass, if_pos (by simp; omega), mul_zero, zero_mul, exp_zero, ENNReal.ofReal_one, mul_one, ← Qty.Honest.ofReal_two_zpow,
        ← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have d : ENNReal.ofReal (2⁻¹ ^ 77) ≤ h * 2⁻¹ ^ 77 := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact le_mul_of_one_le_left' (by exact_mod_cast o.one)
    rw [a, prod_const_one, mul_one, show (proposal ρ h 2).t = 0 from rfl, mul_zero, zero_mul, neg_zero, exp_zero, ENNReal.ofReal_one, mul_one,
      show (2⁻¹ ^ 85 : ℝ) = 2⁻¹ ^ 8 * 2⁻¹ ^ 77 by norm_num, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (by rw [mul_zero] at b; exact b) d
  have all : (2⁻¹ ^ 85 : ℝ) ≤ ∑ j, bareMass (proposal ρ h j) ρ #C * M j := last.trans (single_le_sum (fun j _ => w0 j) (mem_univ 2))
  have A1 (j) : bareMass (proposal ρ h j) ρ #C ≤ 1 := by
    have := (single_le_sum (f := fun j => (proposal ρ h j).mass C e c) (fun _ _ => zero_le) (mem_univ j)).trans sum
    rw [em, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    nlinarith [mul_le_mul_of_nonneg_left (lo j) (A0 j)]
  have each (j) : |bareMass (proposal ρ h j) ρ #C * M j - share ρ h j / 2 ^ 4096 * (k j / 2 ^ (640 * #C))| ≤
      2⁻¹ ^ 1400 + 2⁻¹ ^ 290 * (bareMass (proposal ρ h j) ρ #C * M j) :=
    one_part (A0 j) (by rw [← n] at A0 A1 ⊢; exact floor_near 4096 (A0 j) (A1 j)) (M0 j) (hi j) (near j)
  have near := weighted_real (M' := fun j => share ρ h j / 2 ^ 4096 * (k j / 2 ^ (640 * #C))) (δ := 2⁻¹ ^ 289) w0 (fun j => by positivity)
    (lt_of_lt_of_le (by positivity) all) (by positivity) (by norm_num) ((sum_le_sum fun j _ => each j).trans (by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith))
  have pos : 0 < share ρ h 2 * 2 ^ (640 * #C) := by
    refine Nat.mul_pos (Nat.pos_of_ne_zero fun z => ?_) (by positivity)
    have := each 2
    rw [z, Nat.cast_zero, zero_div, zero_mul, sub_zero, abs_of_nonneg (w0 2)] at this
    linarith
  have scale : (0 : ℝ) < (2 ^ 4096 * 2 ^ (640 * #C))⁻¹ := by positivity
  rw [partBy, pick_eq (by rw [n]; omega), n, funext em,
    ← weighted_scale (fun j => ((![share ρ h 0 * means C e c, share ρ h 1 * means C e c, share ρ h 2 * 2 ^ (640 * #C)] j : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal_pos.2 scale).ne' ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq (congrArg _ (congrArg _ (funext fun j => ?_)))) (near.trans ?_)
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_mul_div_comm, div_eq_mul_inv, ← Nat.cast_mul]
    congr 3
    fin_cases j <;> rfl
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line

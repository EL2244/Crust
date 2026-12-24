import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Untested.Squares
import Ml87.Glaze.Game.Proof.Untested.Nonce
-- A copy of `Glaze.Game.Proof.Untested.StrictSquares` at the constants of ML-DSA-87.
/-! # Least squares on simulated answers -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian Function Classical JointTest Real Matrix
open Finset hiding image pi
open scoped ENNReal
namespace StrictSquares
open Squares
section Tails
variable {ρ : Row} {A : Mat} {n : ℕ} (row : ρ ∈ rows) (smooth : Smooth A) (few : n ≤ 2 ^ 64) (t : Fin n → Common.Vec 8 Fq)
  (u : Fin n → RealPair)
include row smooth few
/-- The upper tail of a linear form in independent nonces on cosets, around their centres. -/
theorem tail_one (v : Fin n → Common.Vec 7 ℝ) {S l T : ℝ} (hS : ∑ b, ∑ i, v b i ^ 2 ≤ S) (hl : 0 ≤ l) :
    mean (pi fun b => coset ρ A (u b) (t b)) (fun y => ind (T ≤ ∑ b, ∑ i, v b i * ((y b).1 i - (u b).1 i))) ≤
      .ofReal (exp (2⁻¹ ^ 44 + 2205000000 * (l ^ 2 * S) / 2 - l * T)) := by
  refine Gauss.chernoff _ (fun y : Fin n → Pair => ∑ b, ∑ i, v b i * ((y b).1 i - (u b).1 i)) hl ?_
  have e (y : Fin n → Pair) : ENNReal.ofReal (exp (l * ∑ b, ∑ i, v b i * ((y b).1 i - (u b).1 i))) =
      ∏ b, ENNReal.ofReal (exp (∑ i, (l • v b) i * ((y b).1 i - (u b).1 i))) := by
    rw [← ofReal_exp_sum, mul_sum]
    simp only [mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [e]
  rw [mean_pi_prod (fun b => coset ρ A (u b) (t b)) fun b y => ENNReal.ofReal (exp (∑ i, (l • v b) i * (y.1 i - (u b).1 i)))]
  refine (prod_le_prod' fun b _ => Nonce.mgf row smooth (u b) (t b) (l • v b)).trans ?_
  simp only [Nonce.E, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 108 by norm_num)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum, exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (factor_le few) (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, ← sum_div]
  have a : 0 ≤ ∑ b, ∑ i, v b i ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul (dev_le row) (mul_le_mul_of_nonneg_left hS (sq_nonneg l))
    (mul_nonneg (sq_nonneg l) a) (by norm_num)) two_pos.le
/-- Both tails. -/
theorem tail_two (v : Fin n → Common.Vec 7 ℝ) {S l T : ℝ} (hS : ∑ b, ∑ i, v b i ^ 2 ≤ S) (hl : 0 ≤ l) :
    mean (pi fun b => coset ρ A (u b) (t b)) (fun y => ind (T ≤ |∑ b, ∑ i, v b i * ((y b).1 i - (u b).1 i)|)) ≤
      .ofReal (2 * exp (2⁻¹ ^ 44 + 2205000000 * (l ^ 2 * S) / 2 - l * T)) := by
  have h1 := tail_one row smooth few t u v hS hl (T := T)
  have h2 := tail_one row smooth few t u (-v) (by simpa using hS) hl (T := T)
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add h1 h2))
  simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib] using le_abs.1 hx
/-- No nonce lies far from its centre. -/
theorem wraps : mean (pi fun b => coset ρ A (u b) (t b)) (fun y => ind (∃ b i, 2500000 ≤ |(y b).1 i - (u b).1 i|)) ≤ .ofReal (2⁻¹ ^ 100) := by
  have one (x : Fin n × Fin (7 * 256)) := tail_two row smooth few t u (Pi.single x.1 (Pi.single x.2 1)) (S := 1) (l := 1 / 2000) (T := 2500000)
    (by rw [sum_eq_single x.1 (fun b _ ne => by simp [ne]) (by simp), sum_eq_single x.2 (fun b _ ne => by simp [ne]) (by simp)]; simp)
    (by norm_num)
  refine le_trans (mean_ind_mono _ ?_) ((mean_ind_exists_le univ _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => one x).trans ?_))
  · rintro y - ⟨b, i, big⟩
    refine ⟨(b, i), mem_univ _, ?_⟩
    rw [sum_eq_single b (fun b _ ne => by simp [ne]) (by simp), sum_eq_single i (fun b _ ne => by simp [ne]) (by simp)]
    simpa only [Pi.single_eq_same, one_mul] using big
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : exp (2⁻¹ ^ 44 + 2205000000 * ((1 / 2000) ^ 2 * 1) / 2 - 1 / 2000 * 2500000) ≤ 2⁻¹ ^ 200 := by
      refine (exp_le_exp.2 (show _ ≤ (200 : ℕ) * (-1 : ℝ) by norm_num)).trans ?_
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) _
    have b : ((n * (7 * 256) : ℕ) : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : n * (7 * 256) ≤ 2 ^ 75)
    calc _ ≤ (2 : ℝ) ^ 75 * (2 * 2⁻¹ ^ 200) := by gcongr
      _ ≤ _ := by norm_num
/-- No error of least squares reaches one half. -/
theorem errs (o : Fin n → Option Chal) (wide : ∀ j, 2 ^ 40 ≤ ∑ b, (o b).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2) :
    mean (pi fun b => coset ρ A (u b) (t b)) (fun y => ind (∃ i : Fin (7 * 256), 1 / 2 ≤ |((gram fun b => mat (o b))⁻¹ *ᵥ
      ∑ b, (mat (o b))ᵀ *ᵥ fun k => slice (y b).1 i.divNat k - (u b).1 (finProdFinEquiv (i.divNat, k))) i.modNat|)) ≤
      .ofReal (0.95 * 2⁻¹ ^ 63) := by
  have one (i : Fin (7 * 256)) : mean (pi fun b => coset ρ A (u b) (t b)) (fun y => ind (1 / 2 ≤ |((gram fun b => mat (o b))⁻¹ *ᵥ
      ∑ b, (mat (o b))ᵀ *ᵥ fun k => slice (y b).1 i.divNat k - (u b).1 (finProdFinEquiv (i.divNat, k))) i.modNat|)) ≤
      .ofReal (2 * exp (2⁻¹ ^ 44 + 2205000000 * (200 ^ 2 * (2 ^ 40)⁻¹) / 2 - 200 * (1 / 2))) := by
    obtain ⟨w, len, form⟩ := error_form (by positivity) (low_of_roots o wide) i.modNat
    let v (b : Fin n) : Common.Vec 7 ℝ := fun j => if j.divNat = i.divNat then (mat (o b) *ᵥ w) j.modNat else 0
    have sums (b : Fin n) (f : ℝ → Fin (7 * 256) → ℝ) (f0 : ∀ j, f 0 j = 0) :
        ∑ j, f (v b j) j = ∑ k, f ((mat (o b) *ᵥ w) k) (finProdFinEquiv (i.divNat, k)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single i.divNat (fun p _ ne => ?_) (by simp)]
      · simp only [v, Negacyclic.divNat_pair, Negacyclic.modNat_pair, if_true]
      · simp only [v, Negacyclic.divNat_pair, if_neg ne, f0, sum_const_zero]
    refine le_of_eq_of_le (congrArg _ (funext fun y => ?_)) (tail_two row smooth few t u v
      (le_of_eq_of_le (sum_congr rfl fun b _ => sums b (fun a _ => a ^ 2) (by simp)) len) (by norm_num))
    rw [form, sum_congr rfl fun b _ => sums b (fun a j => a * ((y b).1 j - (u b).1 j)) (by simp)]
    rfl
  refine (mean_ind_mono _ fun y _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans
    ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => one i).trans ?_))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : exp (2⁻¹ ^ 44 + 2205000000 * (200 ^ 2 * (2 ^ 40)⁻¹) / 2 - 200 * (1 / 2)) ≤ 0.3678794412 ^ 59 * (1 / 1.8) := by
    refine (exp_le_exp.2 (show _ ≤ (59 : ℕ) * (-1 : ℝ) + -0.8 by norm_num)).trans ?_
    rw [exp_add, exp_nat_mul, exp_neg 0.8, one_div]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le _)
      (inv_anti₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp _))) (by positivity) (by positivity)
  calc _ ≤ ((7 * 256 : ℕ) : ℝ) * (2 * (0.3678794412 ^ 59 * (1 / 1.8))) := by gcongr
    _ ≤ _ := by norm_num
end Tails

/-- A rest that passes the key check moves no coefficient far. -/
theorem shift_le {ρ : Row} (row : ρ ∈ rows) {x : Pair} {κ : Fin 128 → ℤ} (p : (ρ.checked x κ).Passes 60 54.9 0.0159925) {c : Chal} (f : Fit c)
    (i : Fin (7 * 256)) : |(shifted c ((ρ.D : ℝ)⁻¹ • real x)).1 i| ≤ 10000 := by
  have k := (keyCheck' _ _ _ _ _ _ (Prem.inRange row) p (JointTest.Proof.fit_admissible f)).2.1
  rw [Glaze.Proof.shiftSq_eq (Prem.inRange row)] at k
  let j : Fin (15 * 256) := ⟨i, by omega⟩
  have one := (single_le_sum (fun l _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ j)).trans k
  have e : ((ρ.checked x κ).matrix *ᵥ fun k => (c k : ℝ)) j = (shifted c ((ρ.D : ℝ)⁻¹ • real x)).1 i :=
    congrFun (congrArg Prod.fst (Prem.parts_shift (ρ := ρ) (x := x) (κ := κ) (c := c))) i
  have l : j.divNat.val < 7 := by rw [Fin.coe_divNat]; show i.val / 256 < 7; omega
  have d : (ρ.checked x κ).dev j.divNat ^ 2 + (ρ.checked x κ).round ^ 2 = ρ.dev.1 ^ 2 := by
    simp only [Row.checked, if_pos l, (Prem.dev_sq row).1, sub_add_cancel]
  have b := (Prem.rowFacts row).B
  have s := (Prem.rowFacts row).dev.1
  rw [e, d, div_le_iff₀ (by positivity), show (ρ.checked x κ).len = ρ.B from rfl] at one
  refine abs_le_of_sq_le_sq (one.trans ?_) (by norm_num)
  have : ρ.B ^ 2 ≤ 0.158 ^ 2 := pow_le_pow_left₀ (by linarith) b.2 2
  nlinarith [dev_le row, sq_nonneg ρ.dev.1]
/-- The centre of the nonce for a pick. -/
def centre (x : RealPair) (o : Option Chal) : RealPair := o.elim 0 fun c => -shifted c x
/-- The image, and the pick if the attempt passes. -/
def chosen (pick : Common.Vec 8 Fq → Option Chal) (a : ℝ≥0∞) : PMF (Common.Vec 8 Fq × Option Chal) :=
  inside.bind fun t => (biased a).map fun b => (t, if b then pick t else none)
theorem thinned_eq (ρ : Row) (A : Mat) (pick) (x : RealPair) (s : Common.Vec 7 ℤ) (a : ℝ≥0∞) : thinned ρ A pick x s a =
    (chosen pick a).bind fun z => (coset ρ A (centre x z.2) z.1).map fun y => z.2.map fun c => (c, modq y.1 + scale c (modq s)) := by
  rw [thinned, chosen, PMF.bind_bind]
  refine congrArg _ (funext fun t => ?_)
  rw [PMF.bind_map]
  have z : (coset ρ A 0 t).map (fun _ => (none : Option Heard)) = .pure none := PMF.map_const ..
  cases pick t with
  | none => exact ((congrArg _ (funext fun b => by cases b <;> exact z)).trans (PMF.bind_const ..)).symm
  | some c => exact congrArg (biased a).bind (funext fun b => by cases b; exacts [z.symm, rfl])
/-- The centres add up to the negative of the rest. -/
theorem sum_centre {n : ℕ} (o : Fin n → Option Chal) (x : RealPair) (p : Fin 7) :
    ∑ b, (mat (o b))ᵀ *ᵥ (fun k => (centre x (o b)).1 (finProdFinEquiv (p, k))) =
      -(gram (fun b => mat (o b)) *ᵥ fun k => x.1 (finProdFinEquiv (p, k))) := by
  rw [Squares.gram, sum_mulVec, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  cases o b with
  | none => simp [mat]
  | some c =>
    rw [← mulVec_mulVec, ← mulVec_neg]
    refine congrArg _ (funext fun k => congrArg Neg.neg ?_)
    simp only [shifted, scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, mat, Option.elim_some, times, mulVec, dotProduct]
end StrictSquares
open Squares StrictSquares

theorem thinnedSolves : ThinnedSolves := by
  intro Γ P r k d sane small pick fit a n few
  have key := sane.check.2
  set x := realRest Γ d P.S P.i
  simp only [Join.listLaw, thinned_eq, ← pi_eq_each, pi_bind, pi_map, mean_map, mean_bind]
  refine mean_le _ fun z hz => ?_
  have fits (b) : ∀ c ∈ (z b).2, Fit c := fun c hc => by
    obtain ⟨t, -, m⟩ := (PMF.mem_support_bind_iff ..).1
      (prod_ne_zero_iff.1 (show ∏ b, chosen pick a (z b) ≠ 0 from hz) b (mem_univ b))
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [← e] at hc
    cases v
    · cases hc
    · exact fit t c hc
  have list (y : Fin n → Pair) : (List.ofFn fun b => (z b).2.map fun c => (c, modq (y b).1 + scale c (modq d.secret.1))).filterMap id =
      (List.ofFn (id : Fin n → Fin n)).filterMap fun b => (z b).2.map fun c => (c, modq (y b).1 + scale c (modq d.secret.1)) := by
    simp only [List.ofFn_eq_map, List.filterMap_map, Function.comp_def, id]
  simp only [list]
  by_cases wide : ∀ j, 2 ^ 40 ≤ ∑ b, (z b).2.elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2
  swap
  · refine (mean_le _ fun y _ => (ind_neg fun e => wide fun j => ?_).le).trans zero_le
    refine (e.1 j).trans_eq ((sum_filterMap ..).trans (sum_congr rfl fun b _ => ?_))
    dsimp only [id]
    cases (z b).2 <;> rfl
  have unit := gram_unit (by positivity) (low_of_roots _ wide)
  refine (mean_ind_mono _ fun y _ e => ?_).trans ((mean_ind_or_le _ _ _).trans
    ((add_le_add (wraps sane.row sane.smooth few (z · |>.1) fun b => centre x (z b).2)
      (errs sane.row sane.smooth few (z · |>.1) (fun b => centre x (z b).2) _ wide)).trans ?_))
  · by_contra no
    obtain ⟨near, b⟩ := not_or.1 no
    refine e.2 fun i => ?_
    rw [leastSquares_eq id (fun b => (z b).2) (fun b => (y b).1) d.secret.1 (fun b c hc => ?_) unit i]
    · have err := not_le.1 (not_exists.1 b i)
      have split : ∑ b, (mat (z b).2)ᵀ *ᵥ slice (y b).1 i.divNat =
          ∑ b, (mat (z b).2)ᵀ *ᵥ (fun k => slice (y b).1 i.divNat k - (centre x (z b).2).1 (finProdFinEquiv (i.divNat, k))) +
          ∑ b, (mat (z b).2)ᵀ *ᵥ fun k => (centre x (z b).2).1 (finProdFinEquiv (i.divNat, k)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ => by rw [← mulVec_add]; exact congrArg _ (funext fun k => (sub_add_cancel ..).symm)
      simp only [id]
      rw [split, sum_centre, mulVec_add, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec, Pi.add_apply, Pi.neg_apply,
        Negacyclic.pair_div_mod]
      generalize ((gram fun b => mat (z b).2)⁻¹ *ᵥ _) i.modNat = ε at err
      have h := abs_le.1 (abs_sub_round (ε + -x.1 i))
      have h' := abs_lt.1 err
      change |((d.secret.1 i + round (ε + -x.1 i) : ℤ) : ℝ) - ((d.secret.1 i : ℝ) - x.1 i)| < 1
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have s := size_scale_le (fit_abs (fits b c hc)) d.secret.1
      have l : size (y b).1 ≤ 2510000 := size_le_iff_abs.2 fun j => by
        have u := not_le.1 (not_exists.1 (not_exists.1 near b) j)
        have v := shift_le sane.row key (fits b c hc) j
        rw [show (z b).2 = some c from hc] at u
        have w : |((y b).1 j : ℝ)| ≤ 2510000 := by
          have u' := abs_lt.1 (show |((y b).1 j : ℝ) - -(shifted c x).1 j| < 2500000 from u)
          have v' := abs_le.1 (show |(shifted c x).1 j| ≤ 10000 from v)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        exact_mod_cast w
      exact (size_add_le ..).trans (by simp only [q, id]; omega)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Untested.Proof

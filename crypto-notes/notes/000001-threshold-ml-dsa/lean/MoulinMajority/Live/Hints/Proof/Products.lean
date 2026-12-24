import MoulinMajority.Live.Hints.Plan
import Common.Tools.ChallengeMomentBase
/-! # Sums over places as coefficients of products of polynomials -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Classical Polynomial
open scoped ENNReal

/-- No coefficient is negative. -/
def Pos (P : ℝ[X]) : Prop := ∀ j, 0 ≤ P.coeff j
/-- The order of the partial sums of coefficients. -/
def Below (P Q : ℝ[X]) : Prop := ∀ m, cum P m ≤ cum Q m
theorem Pos.mul {P Q : ℝ[X]} (a : Pos P) (b : Pos Q) : Pos (P * Q) := fun j => by
  rw [coeff_mul]; exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _)
theorem Pos.one : Pos 1 := fun j => by rw [coeff_one]; split_ifs <;> norm_num
theorem Pos.pow {P : ℝ[X]} (a : Pos P) : ∀ k, Pos (P ^ k)
  | 0 => by rw [pow_zero]; exact .one
  | k + 1 => by rw [pow_succ]; exact (a.pow k).mul a
theorem Pos.prod {ι : Type} {P : ι → ℝ[X]} (a : ∀ i, Pos (P i)) (s : Finset ι) : Pos (∏ i ∈ s, P i) :=
  prod_induction P Pos (fun _ _ => .mul) .one fun i _ => a i
theorem Pos.cum {P : ℝ[X]} (a : Pos P) (m : ℕ) : 0 ≤ cum P m := sum_nonneg fun _ _ => a _
theorem cum_add (P Q : ℝ[X]) (m : ℕ) : cum (P + Q) m = cum P m + cum Q m := by simp only [cum, coeff_add, sum_add_distrib]
theorem cum_sum {ι : Type} (s : Finset ι) (P : ι → ℝ[X]) (m : ℕ) : cum (∑ i ∈ s, P i) m = ∑ i ∈ s, cum (P i) m := by
  simp only [cum, finsetSum_coeff]; exact sum_comm
theorem cum_C_mul (c : ℝ) (P : ℝ[X]) (m : ℕ) : cum (C c * P) m = c * cum P m := by simp only [cum, coeff_C_mul, mul_sum]
theorem cum_monomial (k : ℕ) (c : ℝ) (m : ℕ) : cum (monomial k c) m = if k ≤ m then c else 0 := by
  simp only [cum, coeff_monomial, sum_ite_eq, mem_range, Nat.lt_succ_iff]
theorem cum_C (c : ℝ) (m : ℕ) : cum (C c) m = c := by rw [← monomial_zero_left, cum_monomial, if_pos (Nat.zero_le _)]
theorem cum_mul (P Q : ℝ[X]) (m : ℕ) : cum (P * Q) m = ∑ j ∈ range (m + 1), P.coeff j * cum Q (m - j) := by
  simp only [cum, coeff_mul, mul_sum]
  rw [sum_congr rfl fun j _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b) j,
    sum_range_diag_flip (m + 1) fun a b => P.coeff a * Q.coeff b]
  exact sum_congr rfl fun j hj => by rw [show m + 1 - j = m - j + 1 by have := mem_range.1 hj; omega]
theorem Below.left {P Q R : ℝ[X]} (h : Below P Q) (a : Pos R) : Below (R * P) (R * Q) := fun m => by
  rw [cum_mul, cum_mul]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (a _)
theorem Below.prod {ι : Type} {P Q : ι → ℝ[X]} (h : ∀ i, Below (P i) (Q i)) (a : ∀ i, Pos (P i)) (b : ∀ i, Pos (Q i)) (s : Finset ι) :
    Below (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => le_rfl
  | insert i s hi ih =>
    intro m
    rw [prod_insert hi, prod_insert hi]
    refine le_trans ?_ (ih.left (b i) m)
    rw [mul_comm (P i), mul_comm (Q i)]
    exact (h i).left (Pos.prod a s) m
theorem prod_monomials {ι : Type} (s : Finset ι) (k : ι → ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, monomial (k i) (c i) = monomial (∑ i ∈ s, k i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, sum_insert hi, ih, monomial_mul_monomial]
theorem cum_prod {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] (b : R → ℕ) (W : ι → R → ℝ) (m : ℕ) :
    cum (∏ i, ∑ x, monomial (b x) (W i x)) m = ∑ r : ι → R, if ∑ i, b (r i) ≤ m then ∏ i, W i (r i) else 0 := by
  rw [prod_univ_sum, Fintype.piFinset_univ, cum_sum]
  exact sum_congr rfl fun r _ => by rw [prod_monomials, cum_monomial]
theorem pos_sum {R : Type} [Fintype R] (b : R → ℕ) {w : R → ℝ} (h : ∀ x, 0 ≤ w x) : Pos (∑ x, monomial (b x) (w x)) := fun j => by
  rw [finsetSum_coeff]
  exact sum_nonneg fun x _ => by rw [coeff_monomial]; split_ifs; exacts [h x, le_rfl]

/-! ## Maclaurin's step -/
theorem cum_lines {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ℝ[X]) (u : ι → ℝ) (m : ℕ) : cum (∏ i, (C (u i) * Q + P)) m =
    ∑ j ∈ range (Fintype.card ι + 1), cum (Q ^ j * P ^ (Fintype.card ι - j)) m * ∑ t ∈ powersetCard j univ, ∏ i ∈ t, u i := by
  rw [prod_add, sum_powerset, cum_sum, card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [cum_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_univ_sdiff, (mem_powersetCard.1 ht).2, ← map_prod, mul_assoc, cum_C_mul, mul_comm]
theorem cum_line (N : ℕ) (P Q : ℝ[X]) (v : ℝ) (m : ℕ) : cum ((C v * Q + P) ^ N) m =
    ∑ j ∈ range (N + 1), cum (Q ^ j * P ^ (N - j)) m * (N.choose j * v ^ j) := by
  have := cum_lines (ι := Fin N) P Q (fun _ => v) m
  rw [prod_const, card_univ, Fintype.card_fin] at this
  refine this.trans (sum_congr rfl fun j _ => congrArg _ ?_)
  rw [sum_congr rfl fun t ht => by rw [prod_const, (mem_powersetCard.1 ht).2], sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
theorem maclaurin {N : ℕ} {P Q : ℝ[X]} (a : Pos P) (b : Pos Q) {u : Fin N → ℝ} {v : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : 0 ≤ v)
    (h : ∑ i, u i ≤ N * v) (m : ℕ) : cum (∏ i, (C (u i) * Q + P)) m ≤ cum ((C v * Q + P) ^ N) m := by
  rw [cum_lines, cum_line, Fintype.card_fin]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (((b.pow _).mul (a.pow _)).cum m)
  have := Challenge.esymm_le u univ (fun i _ => hu i) j v hv (by rwa [card_univ, Fintype.card_fin])
  rwa [card_univ, Fintype.card_fin] at this
theorem convex_line (N : ℕ) {P Q : ℝ[X]} (a : Pos P) (b : Pos Q) (m : ℕ) : ConvexOn ℝ (Set.Ici 0) fun v => cum ((C v * Q + P) ^ N) m := by
  simp only [cum_line]
  induction range (N + 1) using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  | insert j s hj ih =>
    simp only [sum_insert hj, ← mul_assoc]
    simp only [← mul_assoc] at ih
    exact ((convexOn_pow j).smul (mul_nonneg (((b.pow _).mul (a.pow _)).cum m) (Nat.cast_nonneg _))).add ih

/-! ## One place -/
theorem q_pos : (0 : ℝ) < q := by norm_num [q]
/-- The polynomial of a place with its extra value at a. -/
def place (a : ZMod 1024) (g : ZMod 1024 → ℝ) : ℝ[X] := ∑ x, monomial (bin x) (((8184 + if x = a then 1 else 0 : ℕ) : ℝ) / q * g x)
theorem place_pos (a) {g : ZMod 1024 → ℝ} (h : ∀ x, 0 ≤ g x) : Pos (place a g) :=
  pos_sum _ fun x => mul_nonneg (div_nonneg (Nat.cast_nonneg _) q_pos.le) (h x)
theorem gen_eq (g : ZMod 1024 → ℝ) (g₀ : ℝ) : gen g g₀ = C (g₀ / q) + ∑ r, monomial (bin r) (8184 / q * g r) := by
  delta gen; congr 1
theorem gen_pos {g : ZMod 1024 → ℝ} {g₀ : ℝ} (h : ∀ x, 0 ≤ g x) (h₀ : 0 ≤ g₀) : Pos (gen g g₀) := fun j => by
  rw [gen_eq, coeff_add]
  have p : Pos (∑ r, monomial (bin r) (8184 / q * g r)) := pos_sum _ fun x => mul_nonneg (div_nonneg (by norm_num) q_pos.le) (h x)
  refine add_nonneg ?_ (p j)
  rw [coeff_C]; split_ifs; exacts [div_nonneg h₀ q_pos.le, le_rfl]
theorem cum_gen (g : ZMod 1024 → ℝ) (g₀ : ℝ) (m : ℕ) :
    cum (gen g g₀) m = g₀ / q + ∑ x, (if bin x ≤ m then 8184 / q else 0 : ℝ) * g x := by
  simp only [gen_eq, cum_add, cum_C, cum_sum, cum_monomial, ite_mul, zero_mul]
theorem cum_place (a) (g : ZMod 1024 → ℝ) (m : ℕ) :
    cum (place a g) m = (if bin a ≤ m then g a / q else 0) + ∑ x, (if bin x ≤ m then 8184 / q else 0 : ℝ) * g x := by
  have e (x : ZMod 1024) : (if bin x ≤ m then ((8184 + if x = a then 1 else 0 : ℕ) : ℝ) / q * g x else 0) =
      (if x = a then (if bin a ≤ m then g a / q else 0) else 0) + (if bin x ≤ m then 8184 / q else 0 : ℝ) * g x := by
    by_cases h : x = a
    · subst h; by_cases k : bin x ≤ m <;> simp [k]; ring
    · by_cases k : bin x ≤ m <;> simp [h, k]
  simp only [place, cum_sum, cum_monomial, e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
theorem gen_line (α β : ZMod 1024 → ℝ) (η v : ℝ) : gen (fun r => 1 + η * (α r + β r * v)) (1 + 3 * η) =
    C v * gen (fun r => η * β r) 0 + gen (fun r => 1 + η * α r) (1 + 3 * η) := by
  simp only [gen_eq, zero_div, map_zero, zero_add, mul_sum, C_mul_monomial]
  rw [add_left_comm, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by rw [← map_add]; congr 1; ring)
theorem heavy_eq (α β : ZMod 1024 → ℝ) (η v : ℝ) (m : ℕ) : heavy α β η v m =
    cum ((C v * gen (fun r => η * β r) 0 + gen (fun r => 1 + η * α r) (1 + 3 * η)) ^ 1536) m := by
  delta heavy; rw [gen_line]
theorem under_eq (a : Fin (6 * 256) → ZMod 1024) (m : ℕ) {G : Fin (6 * 256) → ZMod 1024 → ℝ} (h : ∀ i x, 0 ≤ G i x) :
    under a (fun r => ind (Low m r) * ∏ i, .ofReal (G i (r i))) = .ofReal (cum (∏ i, place (a i) (G i)) m) := by
  have w (i) (x : ZMod 1024) : 0 ≤ ((8184 + if x = a i then 1 else 0 : ℕ) : ℝ) / q * G i x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) q_pos.le) (h i x)
  simp only [place]
  rw [cum_prod bin fun i x => ((8184 + if x = a i then 1 else 0 : ℕ) : ℝ) / q * G i x, under,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by split_ifs; exacts [prod_nonneg fun i _ => w i _, le_rfl]]
  refine sum_congr rfl fun r _ => ?_
  by_cases l : Low m r
  · rw [ind, if_pos l, if_pos (show ∑ i, bin (r i) ≤ m from l), one_mul, ENNReal.ofReal_prod_of_nonneg fun i _ => w i _, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) q_pos.le), ENNReal.ofReal_div_of_pos q_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  · rw [ind, if_neg l, if_neg (show ¬ ∑ i, bin (r i) ≤ m from l), zero_mul, mul_zero, ENNReal.ofReal_zero]
theorem under_low (a : Fin (6 * 256) → ZMod 1024) (m : ℕ) :
    under a (fun r => ind (Low m r)) = .ofReal (cum (∏ i, place (a i) 1) m) := by
  rw [← under_eq a m (G := fun _ => 1) fun _ _ => zero_le_one]
  simp only [Pi.one_apply, ENNReal.ofReal_one, prod_const_one, mul_one]
theorem pow_eq_prod (P : ℝ[X]) : P ^ 1536 = ∏ _i : Fin (6 * 256), P := by rw [prod_const, card_univ, Fintype.card_fin]

set_option maxRecDepth 20000 in
theorem products : Products := by
  have one (x : ZMod 1024) : (0 : ℝ) ≤ (1 : ZMod 1024 → ℝ) x := zero_le_one
  have iq : (0 : ℝ) ≤ 1 / q := div_nonneg zero_le_one q_pos.le
  refine ⟨fun a m => ?_, fun a m => ?_, fun a m Φ α β η v L hη hΦ hα env cap hv => ?_, fun m α β η hη hα => ?_, fun a b Φ => ?_⟩
  · rw [under_low, pow_eq_prod]
    refine ENNReal.ofReal_le_ofReal (Below.prod (fun i k => ?_) (fun _ => gen_pos one le_rfl) (fun _ => place_pos _ one) _ m)
    rw [cum_gen, cum_place, zero_div]
    refine add_le_add ?_ le_rfl
    split_ifs; exacts [iq, le_rfl]
  · rw [under_low, pow_eq_prod]
    refine ENNReal.ofReal_le_ofReal (Below.prod (fun i k => ?_) (fun _ => place_pos _ one) (fun _ => gen_pos one zero_le_one) _ m)
    rw [cum_gen, cum_place]
    refine add_le_add ?_ le_rfl
    split_ifs; exacts [le_rfl, iq]
  · have G (i) (x : ZMod 1024) : 0 ≤ 1 + η * Φ x (L i) := add_nonneg zero_le_one (mul_nonneg hη (hΦ x _).1)
    have h₀ : 0 ≤ 1 + 3 * η := by linarith
    have v0 : 0 ≤ v := by have := (sum_nonneg fun i _ => sq_nonneg (L i)).trans hv; linarith
    rw [under_eq a m G, heavy_eq]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (maclaurin (N := 6 * 256) (u := fun i => L i ^ 2)
      (gen_pos (fun x => add_nonneg zero_le_one (mul_nonneg hη (hα x).1)) h₀) (gen_pos (fun x => mul_nonneg hη (hα x).2) le_rfl)
      (fun i => sq_nonneg _) v0 (hv.trans_eq (by norm_num)) m))
    simp only [← gen_line]
    refine Below.prod (fun i k => ?_) (fun i => place_pos _ (G i)) (fun i => gen_pos (fun x => add_nonneg zero_le_one
      (mul_nonneg hη (add_nonneg (hα x).1 (mul_nonneg (hα x).2 (sq_nonneg _))))) h₀) _ m
    rw [cum_gen, cum_place]
    refine add_le_add ?_ ?_
    · split_ifs
      · exact div_le_div_of_nonneg_right (by nlinarith [(hΦ (a i) (L i)).2]) q_pos.le
      · exact div_nonneg h₀ q_pos.le
    · have := env (fun j => if (j + 15) / 16 ≤ k then 8184 / q else 0) (L i)
        (fun j => by split_ifs; exacts [div_nonneg (by norm_num) q_pos.le, le_rfl]) (cap i)
      simp only [mul_add _ (1 : ℝ), sum_add_distrib, mul_left_comm _ η, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hη)
  · simp only [heavy_eq]
    exact convex_line _ (gen_pos (fun x => add_nonneg zero_le_one (mul_nonneg hη (hα x).1)) (by linarith))
      (gen_pos (fun x => mul_nonneg hη (hα x).2) le_rfl) m
  · refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun r => ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, add_left_inj]
end MoulinMajority.Live.Hints

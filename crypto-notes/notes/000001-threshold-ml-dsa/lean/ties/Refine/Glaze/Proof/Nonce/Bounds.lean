import Refine.Glaze.Proof.Nonce.Mass
import Refine.Gauss.Proof.Size
/-! # No sum of the centres passes 128 bits -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

variable {l k : ℕ} {t : Rest} {n : List R}

/-- The sampler's values lie within 16 deviations. -/
theorem bound_le {v : ℕ × ℕ} (h : Gauss.Allowed v) : Rime.Lemmas.Sampler.bound v.1 v.2 ^ 2 * v.2 ≤ 2 ^ 8 * v.1 := by
  obtain ⟨num, den⟩ := v
  have e : ∃ j, num ≤ 496 * 4 ^ j * den := ⟨12, h.2.2⟩
  have hle : Nat.find e ≤ 12 := Nat.find_min' e h.2.2
  have len := (Gauss.ladder_len num den).trans (Gauss.ladderJ_eq (j := Nat.find e) (by omega) (Nat.find_spec e)
    fun i hi => not_le.1 (Nat.find_min e hi))
  have low : ∀ i < Nat.find e, 496 * 4 ^ i * den < num := fun i hi => not_le.1 (Nat.find_min e hi)
  have small := Gauss.ladder_small num den
  unfold Rime.Lemmas.Sampler.bound
  dsimp only
  rw [Gauss.half_div, len]
  generalize Nat.find e = J at *
  generalize Rime.Lemmas.Sampler.ladder num den = m at *
  have h1 : (min 255 (Nat.sqrt (144 * num / (4 ^ J * den)))) ^ 2 * (4 ^ J * den) ≤ 144 * num :=
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (min_le_right _ _) 2).trans (Nat.sqrt_le' _))).trans (Nat.div_mul_le_self _ _)
  generalize min 255 _ = s at *
  have h1 : (2 ^ J * (s : ℤ)) ^ 2 * den ≤ 144 * num := by
    rw [mul_pow, ← pow_mul, mul_comm J, pow_mul]; norm_num; zify at h1; linarith
  have h2 (n : ℕ) : ∑ l ∈ range n, (m.getD l 0 : ℤ) * 2 ^ l ≤ 14 * (2 ^ n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : (m.getD n 0 : ℤ) * 2 ^ n ≤ 14 * 2 ^ n := mul_le_mul_of_nonneg_right (by exact_mod_cast small n) (by positivity)
      rw [sum_range_succ, pow_succ]; linarith
  have h3 : 0 ≤ ∑ l ∈ range J, (m.getD l 0 : ℤ) * 2 ^ l := sum_nonneg fun _ _ => by positivity
  have h4 : ((∑ l ∈ range J, (m.getD l 0 : ℤ) * 2 ^ l) / 2) ^ 2 * den ≤ num := by
    cases J with
    | zero => simp
    | succ J =>
      have a := low J (by omega)
      have b := h2 (J + 1)
      have c : ((∑ l ∈ range (J + 1), (m.getD l 0 : ℤ) * 2 ^ l) / 2) ^ 2 ≤ (14 * 2 ^ J) ^ 2 :=
        pow_le_pow_left₀ (by omega) (by rw [pow_succ] at b; omega) 2
      rw [mul_pow, ← pow_mul, mul_comm J, pow_mul] at c
      have := mul_le_mul_of_nonneg_right c (by positivity : (0 : ℤ) ≤ den)
      zify at a
      have : (0 : ℤ) ≤ 4 ^ J * den := by positivity
      norm_num at *; linarith
  generalize (∑ l ∈ range J, (m.getD l 0 : ℤ) * 2 ^ l) / 2 = b at *
  generalize 2 ^ J * (s : ℤ) = a at *
  nlinarith [mul_nonneg (sq_nonneg (a - 4 * b)) (by positivity : (0 : ℤ) ≤ den)]
theorem KeyIn.allowed (h : KeyIn l k t) : Gauss.Allowed t.v₀ := h.wide.elim (· ▸ h.fits.2.1) (·.1.1)
theorem var_one {j : ℕ} (hj : j ∈ Ico 0 l) : t.var l j = t.v₁ := if_pos (mem_Ico.1 hj).2
theorem var_at {j : ℕ} (hj : j ∈ Ico l (l + 1)) : t.var l j = t.v₀ := by
  have := mem_Ico.1 hj
  rw [Rest.var, if_neg (by omega), if_pos (by omega)]
theorem var_two {j b : ℕ} (hj : j ∈ Ico (l + 1) b) : t.var l j = t.v₂ := by
  have := mem_Ico.1 hj
  rw [Rest.var, if_neg (by omega), if_neg (by omega)]
theorem var_same (e : t.v₀ = t.v₂) {j b : ℕ} (hj : j ∈ Ico l b) : t.var l j = t.v₂ := by
  have := mem_Ico.1 hj
  rw [Rest.var, if_neg (by omega), e, ite_self]
theorem KeyIn.var (h : KeyIn l k t) (j : ℕ) : let v := t.var l j
    0 < v.1 ∧ v.1 < 2 ^ 50 ∧ 0 < v.2 ∧ v.2 < 2 ^ 31 ∧ Rime.Lemmas.Sampler.bound v.1 v.2 ^ 2 * v.2 ≤ 2 ^ 8 * v.1 ∧
      Rime.Lemmas.Sampler.bound v.1 v.2 < 2 ^ 21 := by
  have one (v) (hv : v ∈ [t.v₁, t.v₂, t.v₀]) (a : Gauss.Allowed v) : 0 < v.1 ∧ v.1 < 2 ^ 50 ∧ 0 < v.2 ∧ v.2 < 2 ^ 31 ∧
      Rime.Lemmas.Sampler.bound v.1 v.2 ^ 2 * v.2 ≤ 2 ^ 8 * v.1 ∧ Rime.Lemmas.Sampler.bound v.1 v.2 < 2 ^ 21 :=
    ⟨by unfold Gauss.Allowed at a; omega, (h.variances v hv).1, a.1, (h.variances v hv).2, bound_le a, Gauss.bound_lt a⟩
  unfold Rest.var
  split_ifs
  · exact one _ (by simp) h.fits.1
  · exact one _ (by simp) h.allowed
  · exact one _ (by simp) h.fits.2.1
theorem KeyIn.sizes (h : KeyIn l k t) : 11 ≤ l + k ∧ l + k ≤ 15 := ⟨h.fits.2.2.1, h.fits.2.2.2.1⟩
theorem Drawn.get (hn : Drawn l k t n) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) :
    |(n[j]!)[i]!| ≤ Rime.Lemmas.Sampler.bound (t.var l j).1 (t.var l j).2 :=
  hn.2 j hj _ (by rw [getElem!_pos _ i hi]; exact Vector.getElem_mem hi)
theorem KeyIn.small (h : KeyIn l k t) {j : ℕ} (hj : j < l + k) : Small 62 t.x[j]! := by
  refine small_iff.2 fun i hi => ?_
  have h1 := (h.rest j hj).2
  have h2 : (t.x[j]!)[i]! ^ 2 ≤ Glaze.sq t.x[j]!.toList := by
    rw [sq_range]; exact single_le_sum (f := fun e => (t.x[j]!)[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
  have := h.scale
  rw [← getElem!_pos _ i hi]
  exact (abs_le_of_sq_le_sq (h2.trans h1) (by nlinarith)).trans_lt (by nlinarith)

/-- One term of a part, over the variance and the scale, is at most 8. -/
theorem term_le (h : KeyIn l k t) (hn : Drawn l k t n) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) :
    ((t.var l j).2 : ℤ) * mass n[j]! (adjoint t.x[j]!) i ≤ 8 * (t.var l j).1 * t.scale := by
  obtain ⟨v1, -, v2, -, v3, -⟩ := h.var j
  have hs := h.scale
  have h1 := (h.rest j hj).1
  have h2 := sq_le_of (a := n[j]!) (s := 1) (by norm_num) fun i hi => by rw [one_mul]; exact hn.get hj i hi
  generalize Rime.Lemmas.Sampler.bound (t.var l j).1 (t.var l j).2 = B at *
  refine mass_le i hi (by have := hs.1; positivity) ?_
  rw [sq_adjoint]
  have p1 := sq_nonneg' n[j]!
  have p2 := sq_nonneg' t.x[j]!
  generalize Glaze.sq n[j]!.toList = N at *
  generalize Glaze.sq t.x[j]!.toList = X at *
  generalize (t.var l j).1 = a at *
  generalize (t.var l j).2 = d at *
  have hN : N * d ≤ 2 ^ 16 * a := by
    have : N * d ≤ (16 * B) ^ 2 * d := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have := mul_le_mul hN h1 (by positivity) (by positivity)
  nlinarith
theorem term_fits (h : KeyIn l k t) (hn : Drawn l k t n) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) :
    mass n[j]! (adjoint t.x[j]!) i ≤ 2 ^ 76 := by
  obtain ⟨-, v1, v2, -⟩ := h.var j
  have := term_le h hn hj i hi
  have hs := h.scale
  have p := mass_nonneg n[j]! (adjoint t.x[j]!) i
  have : ((t.var l j).1 : ℤ) * t.scale ≤ 2 ^ 50 * 2 ^ 23 :=
    mul_le_mul (by exact_mod_cast v1.le) hs.2.le (by omega) (by norm_num)
  have : (1 : ℤ) ≤ (t.var l j).2 := by exact_mod_cast v2
  nlinarith
theorem part_le (h : KeyIn l k t) (hn : Drawn l k t n) (a b : ℕ) (hb : b ≤ l + k) (v : ℕ × ℕ) (hv : ∀ j ∈ Ico a b, t.var l j = v)
    (i : Fin 256) : (v.2 : ℤ) * |part t n a b i| ≤ (b - a : ℕ) * (8 * v.1 * t.scale) := by
  rw [part]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum, ← Nat.card_Ico, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun j hj => ?_
  rw [← hv j hj, get_fin]
  exact (mul_le_mul_of_nonneg_left (product_le _ _ _ i.isLt) (by positivity)).trans
    (term_le h hn (by have := (mem_Ico.1 hj).2; omega) _ i.isLt)
theorem cut_le {s c d m : ℤ} (hd : 0 < d) (hc : 0 ≤ c) (h : c * |s| ≤ m * d) : |(s * (c * 2 ^ 96)).tdiv d| ≤ m * 2 ^ 96 := by
  have e := Int.mul_tdiv_add_tmod (s * (c * 2 ^ 96)) d
  have h1 : d * |(s * (c * 2 ^ 96)).tdiv d| ≤ |s * (c * 2 ^ 96)| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_tdiv, ← Int.natAbs_of_nonneg hd.le]
    exact_mod_cast Nat.mul_div_le _ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * 2 ^ 96)] at h1
  refine le_of_mul_le_mul_left ?_ hd
  nlinarith
theorem cut_small (h : KeyIn l k t) (hn : Drawn l k t n) (a b : ℕ) (hb : b ≤ l + k) (v : ℕ × ℕ) (v1 : 0 < v.1)
    (hv : ∀ j ∈ Ico a b, t.var l j = v) (i : Fin 256) : |cut t n a b v i| ≤ 2 ^ 103 := by
  have hs := h.scale.1
  have := part_le h hn a b hb v hv i
  have n1 : (0 : ℤ) < v.1 := by omega
  have c : ((b - a : ℕ) : ℤ) ≤ 15 := by have := h.sizes.2; omega
  refine (cut_le (m := 8 * (b - a : ℕ)) (by positivity) (by positivity) (by linarith)).trans (by nlinarith)
/-- What key::weigh_rest needs of the rest, of the values n and of its divisor t.scale. -/
structure Weighs (l k : ℕ) (t : Rest) (n : List R) : Prop where
  lengths : t.x.length = l + k ∧ n.length = l + k ∧ l + k ≤ 15
  wide : t.v₀ = t.v₂ ∨ 1 ≤ k
  scale : 1 ≤ t.scale ∧ t.scale < 2 ^ 46
  vars : ∀ v ∈ [t.v₁, t.v₂, t.v₀], 0 < v.1 ∧ v.1 < 2 ^ 50 ∧ 0 < v.2 ∧ v.2 < 2 ^ 31
  small : ∀ j < l + k, Small 62 t.x[j]!
  mass : ∀ j < l + k, ∀ i < 256, mass n[j]! (adjoint t.x[j]!) i ≤ 2 ^ 76
  cuts : ∀ i, |cut t n 0 l t.v₁ i| ≤ 2 ^ 103 ∧ (t.v₀ = t.v₂ → |cut t n l (l + k) t.v₂ i| ≤ 2 ^ 103) ∧
    (t.v₀ ≠ t.v₂ → |cut t n l (l + 1) t.v₀ i| ≤ 2 ^ 103 ∧ |cut t n (l + 1) (l + k) t.v₂ i| ≤ 2 ^ 103)
theorem KeyIn.positive (h : KeyIn l k t) : 0 < t.v₁.1 ∧ 0 < t.v₂.1 ∧ 0 < t.v₀.1 := by
  have a1 := h.fits.1; have a2 := h.fits.2.1; have a3 := h.allowed
  unfold Gauss.Allowed at a1 a2 a3
  omega
theorem KeyIn.weighs (h : KeyIn l k t) (hn : Drawn l k t n) : Weighs l k t n := by
  obtain ⟨p1, p2, p0⟩ := h.positive
  refine ⟨⟨h.length, hn.1, h.sizes.2⟩, h.wide.imp id (·.2), ⟨h.scale.1, h.scale.2.trans (by norm_num)⟩, fun v hv => ?_,
    fun _ => h.small, fun _ => term_fits h hn, fun i => ⟨cut_small h hn 0 l (by omega) _ p1 (fun _ => var_one) i,
      fun e => cut_small h hn l _ le_rfl _ p2 (fun _ => var_same e) i, fun e => ?_⟩⟩
  · have := h.variances v hv
    have a1 := h.fits.1.1; have a2 := h.fits.2.1.1; have a3 := h.allowed.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  · have := (h.wide.resolve_left e).2
    exact ⟨cut_small h hn l _ (by omega) _ p0 (fun _ => var_at) i, cut_small h hn _ _ le_rfl _ p2 (fun _ => var_two) i⟩
/-- One term over the variance and the scale, against its share of the load. -/
theorem term_load (h : KeyIn l k t) (hn : Drawn l k t n) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) :
    ((t.var l j).2 : ℝ) * mass n[j]! (adjoint t.x[j]!) i / ((t.var l j).1 * t.scale) ≤
      2 ^ 14 * ((Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1 / t.scale ^ 2) + 1 := by
  obtain ⟨v1, -, v2, -, v3, -⟩ := h.var j
  have hs : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have h2 := sq_le_of (a := n[j]!) (s := 1) (by norm_num) fun i hi => by rw [one_mul]; exact hn.get hj i hi
  have h3 := mass_sq n[j]! (adjoint t.x[j]!) i hi
  rw [sq_adjoint] at h3
  have p2 := sq_nonneg' t.x[j]!
  generalize Rime.Lemmas.Sampler.bound (t.var l j).1 (t.var l j).2 = B at *
  generalize Glaze.sq n[j]!.toList = N at *
  generalize Glaze.sq t.x[j]!.toList = X at *
  generalize mass n[j]! (adjoint t.x[j]!) i = m at *
  generalize (t.var l j).1 = a at *
  generalize (t.var l j).2 = d at *
  have hN : N * d ≤ 2 ^ 16 * a := by
    have : N * d ≤ (16 * B) ^ 2 * d := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h4 : m ^ 2 * d ≤ 2 ^ 16 * a * X := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℤ) ≤ d)
    nlinarith [mul_le_mul_of_nonneg_right hN p2]
  have h4 : (m : ℝ) ^ 2 * d ≤ 2 ^ 16 * a * X := by exact_mod_cast h4
  have a0 : (0 : ℝ) < a := by exact_mod_cast v1
  have d0 : (0 : ℝ) < d := by exact_mod_cast v2
  have : ((d : ℝ) * m / (a * t.scale)) ^ 2 ≤ 2 ^ 16 * (X * d / a / t.scale ^ 2) := by
    rw [div_pow, div_le_iff₀ (by positivity), show (2 : ℝ) ^ 16 * (X * d / a / t.scale ^ 2) * (a * t.scale) ^ 2 = 2 ^ 16 * a * X * d by
      field_simp]
    nlinarith [mul_le_mul_of_nonneg_right h4 d0.le]
  nlinarith [sq_nonneg ((d : ℝ) * m / (a * t.scale) - 2)]
theorem cut_load (h : KeyIn l k t) (hn : Drawn l k t n) (a b : ℕ) (hb : b ≤ l + k) (v : ℕ × ℕ) (v1 : 0 < v.1)
    (hv : ∀ j ∈ Ico a b, t.var l j = v) (i : Fin 256) : (|cut t n a b v i| : ℤ) ≤ (2 : ℝ) ^ 96 *
      ∑ j ∈ Ico a b, (2 ^ 14 * ((Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1 / t.scale ^ 2) + 1) := by
  unfold cut
  have hs := h.scale.1
  have d0 : (0 : ℤ) < v.1 * t.scale := by positivity
  have h1 : v.1 * t.scale * |(part t n a b i * (v.2 * 2 ^ 96)).tdiv (v.1 * t.scale)| ≤ |part t n a b i * (v.2 * 2 ^ 96)| := by
    generalize (v.1 : ℤ) * t.scale = d at d0
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_tdiv, ← Int.natAbs_of_nonneg d0.le]
    exact_mod_cast Nat.mul_div_le _ _
  have h2 : |part t n a b i| ≤ ∑ j ∈ Ico a b, mass n[j]! (adjoint t.x[j]!) i :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by rw [get_fin]; exact product_le _ _ _ i.isLt)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ v.2 * 2 ^ 96)] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  generalize |(part t n a b i * (v.2 * 2 ^ 96)).tdiv (v.1 * t.scale)| = c at *
  have h3 : (v.1 : ℝ) * t.scale * c ≤ (∑ j ∈ Ico a b, (mass n[j]! (adjoint t.x[j]!) i : ℝ)) * (v.2 * 2 ^ 96) := by exact_mod_cast h3
  have d0 : (0 : ℝ) < v.1 * t.scale := by exact_mod_cast d0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
    term_load h hn (by have := (mem_Ico.1 hj).2; omega) _ i.isLt) (by positivity))
  rw [sum_congr rfl fun j hj => by rw [hv j hj], ← sum_div, ← mul_sum, ← mul_div_assoc, le_div_iff₀ d0]
  linarith
theorem weighed_le (h : KeyIn l k t) (hn : Drawn l k t n) (i : ℕ) (hi : i < 256) : |(weighed l k t n)[i]!| ≤ 2 ^ 101 := by
  rw [weighed, ofFn_get _ i hi]
  obtain ⟨p1, p2, p0⟩ := h.positive
  have c1 := cut_load h hn 0 l (by omega) t.v₁ p1 (fun _ => var_one) ⟨i, hi⟩
  have c2 : (|if t.v₀ = t.v₂ then cut t n l (l + k) t.v₂ ⟨i, hi⟩ else
      cut t n l (l + 1) t.v₀ ⟨i, hi⟩ + cut t n (l + 1) (l + k) t.v₂ ⟨i, hi⟩| : ℤ) ≤ (2 : ℝ) ^ 96 * ∑ j ∈ Ico l (l + k),
      (2 ^ 14 * ((Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1 / t.scale ^ 2) + 1) := by
    split_ifs with e
    · exact cut_load h hn l (l + k) le_rfl t.v₂ p2 (fun _ => var_same e) ⟨i, hi⟩
    · have := (h.wide.resolve_left e).2
      have a := cut_load h hn l (l + 1) (by omega) t.v₀ p0 (fun _ => var_at) ⟨i, hi⟩
      have b := cut_load h hn (l + 1) (l + k) le_rfl t.v₂ p2 (fun _ => var_two) ⟨i, hi⟩
      rw [← sum_Ico_consecutive _ (Nat.le_succ l) (by omega : l + 1 ≤ l + k), mul_add]
      refine le_trans ?_ (add_le_add a b)
      exact_mod_cast abs_add_le _ _
  have hs : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have all := add_le_add c1 c2
  rw [← mul_add, sum_Ico_consecutive _ (Nat.zero_le l) (Nat.le_add_right l k), ← range_eq_Ico, sum_add_distrib, ← mul_sum, ← sum_div,
    sum_const, card_range, nsmul_eq_mul, mul_one] at all
  have ld := (div_le_iff₀' (by positivity : (0 : ℝ) < t.scale ^ 2)).2 (h.load.trans_eq (div_eq_mul_one_div _ _))
  have : ((l + k : ℕ) : ℝ) ≤ 15 := by exact_mod_cast h.sizes.2
  refine (abs_add_le _ _).trans ?_
  have : _ ≤ (2 : ℝ) ^ 101 := all.trans (by linarith)
  exact_mod_cast this

/-- g_0 with 96 bits after the point. -/
def lifted (g : List ℤ) : R := Vector.ofFn fun i => g[i.val]! * (2 : ℤ) ^ 16
theorem lifted_le {x : Latent} (hx : ranges.latent x) : Glaze.sq (lifted (x.g.take 256)).toList ≤ (2 ^ 107) ^ 2 := by
  obtain ⟨hl, -, -, hs⟩ := hx
  have e : Glaze.sq (lifted (x.g.take 256)).toList = Glaze.sq (x.g.take 256) * 2 ^ 32 := by
    rw [Glaze.sq, Glaze.sq, ← List.sum_map_mul_right]
    refine congrArg List.sum <| List.ext_getElem (by rw [List.length_map, List.length_map, Vector.length_toList, List.length_take, hl]; rfl)
      fun i h1 h2 => ?_
    have hi : i < (x.g.take 256).length := by rwa [List.length_map] at h2
    have h256 : i < 256 := by rwa [List.length_map, Vector.length_toList] at h1
    have e : (lifted (x.g.take 256))[i] = (x.g.take 256)[i]! * (2 : ℤ) ^ 16 := Vector.getElem_ofFn h256
    rw [List.getElem_map, List.getElem_map, Vector.getElem_toList, e, getElem!_pos _ i hi]; ring
  have : Glaze.sq (x.g.take 256) ≤ Glaze.sq x.g := by
    conv_rhs => rw [← List.take_append_drop 256 x.g, Glaze.sq, List.map_append, List.sum_append]
    exact le_add_of_nonneg_right (List.sum_nonneg fun v hv => by
      obtain ⟨w, -, e⟩ := List.mem_map.1 hv
      exact e ▸ sq_nonneg w)
  rw [e]; nlinarith
variable {g : List ℤ}
theorem head_le (h : KeyIn l k t) (hg : Glaze.sq (lifted g).toList ≤ (2 ^ 107) ^ 2) (i : ℕ) (hi : i < 256) :
    t.scale * wideMass t.inverse (lifted g) i ≤ 2 ^ 118 + 2 ^ 30 := by
  have hs := h.scale
  have h1 : t.scale * mass t.inverse (lifted g) i ≤ 2 ^ 107 * 2 ^ 107 := mass_le i hi (by norm_num) (by
    rw [← mul_assoc, mul_pow]; exact mul_le_mul h.inverse hg (sq_nonneg' _) (by positivity))
  have := mul_le_mul_of_nonneg_left (wideMass_le t.inverse (lifted g) i) (by omega : 0 ≤ t.scale)
  nlinarith
theorem tail_le (h : KeyIn l k t) (hn : Drawn l k t n) (i : ℕ) (hi : i < 256) :
    t.scale * wideMass t.phi (weighed l k t n) i ≤ 9 * 2 ^ 122 + 2 ^ 30 := by
  have hs := h.scale
  have h0 := sq_le_of (a := weighed l k t n) (s := 1) (by norm_num) fun i hi => by rw [one_mul]; exact weighed_le h hn i hi
  have h1 : t.scale * mass t.phi (weighed l k t n) i ≤ 9 * 2 ^ 113 * 2 ^ 105 := mass_le i hi (by norm_num) (by
    rw [← mul_assoc, mul_pow]; exact mul_le_mul h.phi (by linarith) (sq_nonneg' _) (by positivity))
  have := mul_le_mul_of_nonneg_left (wideMass_le t.phi (weighed l k t n) i) (by omega : 0 ≤ t.scale)
  nlinarith
theorem scaled_le {s x M : ℤ} (hs : 1 ≤ s) (hx : 0 ≤ x) (h : s * x ≤ M) : x ≤ M := by nlinarith
theorem wideMass_nonneg (a b : R) (k : ℕ) : 0 ≤ wideMass a b k := sum_nonneg fun _ _ => abs_nonneg _
theorem diff_le (h : KeyIn l k t) (hn : Drawn l k t n) (hg : Glaze.sq (lifted g).toList ≤ (2 ^ 107) ^ 2) (i : ℕ) (hi : i < 256) :
    t.scale * |(wide t.inverse (lifted g))[i]! - (wide t.phi (weighed l k t n))[i]!| ≤ 9 * 2 ^ 122 + 2 ^ 118 + 2 ^ 31 := by
  have hs := h.scale
  have := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (wide_le t.inverse (lifted g) i hi)
    (wide_le t.phi (weighed l k t n) i hi))) (by omega : 0 ≤ t.scale)
  have := head_le h hg i hi
  have := tail_le h hn i hi
  linarith
theorem shift_get (i : ℕ) (hi : i < 256) : (shift l k t g n)[i]! =
    roundedUp ((wide t.inverse (lifted g))[i]! - (wide t.phi (weighed l k t n))[i]!) 16 := by
  rw [shift, ofFn_get _ i hi, get_fin, get_fin]; rfl
theorem up_le (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : 2 ^ s * |roundedUp x s| ≤ |x| + 2 ^ (s - 1) := by
  have := roundedUp_near x s hs
  have := abs_sub_abs_le_abs_sub (2 ^ s * roundedUp x s) x
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ s)] at this
  linarith
theorem moved_le (h : KeyIn l k t) (hn : Drawn l k t n) (hg : Glaze.sq (lifted g).toList ≤ (2 ^ 107) ^ 2) {j : ℕ} (hj : j < l + k)
    (i : ℕ) (hi : i < 256) : mass t.x[j]! (shift l k t g n) i ≤ 5 * 2 ^ 122 := by
  have hs := h.scale
  have h0 := sq_le_of (a := shift l k t g n) (s := t.scale) (M := 5 * 2 ^ 107) (by omega) fun i hi => by
    rw [shift_get i hi]
    have := diff_le h hn hg i hi
    have := mul_le_mul_of_nonneg_left
      (up_le ((wide t.inverse (lifted g))[i]! - (wide t.phi (weighed l k t n))[i]!) 16 (by norm_num)) (by omega : 0 ≤ t.scale)
    norm_num at *; nlinarith
  have := mass_le (a := t.x[j]!) (b := shift l k t g n) (s := 1) (C := 5 * 2 ^ 122) i hi (by norm_num) (by
    have := mul_le_mul_of_nonneg_right (h.rest j hj).2 (sq_nonneg' (shift l k t g n))
    nlinarith)
  linarith
theorem centres_get {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) : ((centres l k t g n)[j]!)[i]! =
    (n[j]!)[i]! * 2 ^ 64 + roundedUp (intProduct (shift l k t g n) t.x[j]!)[i]! 16 := by
  rw [centres, getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, ofFn_get _ i hi, get_fin, get_fin]
theorem centres_le (h : KeyIn l k t) (hn : Drawn l k t n) (hg : Glaze.sq (lifted g).toList ≤ (2 ^ 107) ^ 2) {j : ℕ}
    (hj : j < l + k) (i : ℕ) (hi : i < 256) : |((centres l k t g n)[j]!)[i]!| ≤ 6 * 2 ^ 106 := by
  rw [centres_get hj i hi]
  have h1 := (product_le _ _ i hi).trans (moved_le h hn hg hj i hi)
  have h2 := up_le (intProduct (shift l k t g n) t.x[j]!)[i]! 16 (by norm_num)
  have h3 := (hn.get hj i hi).trans_lt (h.var j).2.2.2.2.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  norm_num at *; linarith

end Refine.Glaze.Nonce

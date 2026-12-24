import Ml87.Glaze.Centred.JointTest.Proof.Share.Sized
import Ml87.Glaze.Centred.JointTest.Proof.Share.Compare
import Ml87.Glaze.Centred.JointTest.Proof.Share.Counts
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Moments` at the constants of ML-DSA-87.
/-! # Moments of the values of a challenge at five roots -/
noncomputable section
namespace JointTest.Share
open Common Finset Classical Polynomial Ser Glaze Glaze.Proof
open scoped ComplexConjugate
attribute [local irreducible] tuples Ball
namespace Mom

/-! ## From independent coefficients to the weight 60 -/
theorem Λ_pattern (j : ℕ) : ∀ i, i + j ≤ 256 → Λ (X ^ i * (1 - X) ^ j) =
    (Nat.descFactorial 60 i : ℝ) * Nat.descFactorial 196 j / Nat.descFactorial 256 (i + j) := by
  induction j with
  | zero => intro i _; simpa [hit, X_pow_eq_monomial] using Λ_monomial i 1
  | succ j ih =>
    intro i h
    have p : (0 : ℝ) < Nat.descFactorial 256 (i + j) := by exact_mod_cast Nat.descFactorial_pos.2 (by omega)
    have q : (0 : ℝ) < (256 - (i + j) : ℕ) := by exact_mod_cast (by omega : 0 < 256 - (i + j))
    have e : Nat.descFactorial 60 i * Nat.descFactorial 196 j * (256 - (i + j)) =
        Nat.descFactorial 60 i * Nat.descFactorial 196 j * ((60 - i) + (196 - j)) := by
      by_cases a : 60 < i
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 a, zero_mul, zero_mul, zero_mul]
      by_cases b : 196 < j
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 b, mul_zero, zero_mul, zero_mul]
      congr 1; omega
    have e' := congrArg (Nat.cast : ℕ → ℝ) e
    rw [show (X : ℝ[X]) ^ i * (1 - X) ^ (j + 1) = X ^ i * (1 - X) ^ j - X ^ (i + 1) * (1 - X) ^ j by ring, map_sub, ih i (by omega),
      ih (i + 1) (by omega), show i + 1 + j = i + j + 1 by ring, ← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, Nat.cast_add] at e' ⊢
    field_simp
    linarith
def one (x : ℤ) : ℝ[X] := if x = 0 then 1 - X else C 2⁻¹ * X
theorem Λ_weight (c : Chal) : Λ (∏ p, one (c p)) = if #{p | c p ≠ 0} = 60 then (#Ball : ℝ)⁻¹ else 0 := by
  have s : #{p | c p = 0} + #{p | c p ≠ 0} = 256 := (card_filter_add_card_filter_not _).trans (by simp)
  simp only [one]
  rw [prod_ite, prod_const, prod_const, mul_pow, ← C_pow, mul_left_comm, ← smul_eq_C_mul, map_smul, mul_comm, Λ_pattern _ _ (by simp only [ne_eq] at s; omega)]
  simp only [ne_eq] at *
  generalize #{p | ¬ c p = 0} = w at *
  generalize #{p | c p = 0} = v at *
  split_ifs with h
  · obtain rfl : v = 196 := by omega
    subst h
    rw [card_Ball, Nat.cast_mul, Nat.cast_choose ℝ (by norm_num), Nat.descFactorial_self, Nat.descFactorial_self, Nat.descFactorial_self]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    norm_num
  · rcases Nat.lt_or_gt_of_ne h with a | a
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (show 196 < v by omega)]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 a]; simp

/-! ## Cumulants of one coefficient -/
def mom (n : ℕ) : List ℤ := if n = 0 then [1] else if n % 2 = 0 then [0, 1] else []
def cum' (n : ℕ) : List ℤ := if n = 2 then [0, 256] else cum n
theorem cum_check : ∀ n : ℕ, n ≤ 20 → pzero (padd (pscale (256 * n) (mom n)) (pscale (-1) ((List.range (n + 1)).foldr
    (fun (j : ℕ) s => padd (pscale (n.choose j * j) (pmul (cum' j) (mom (n - j)))) s) []))) = true := by decide +kernel
abbrev up : ℝ[X] →+* ℂ[X] := mapRingHom (algebraMap ℝ ℂ)
def m (n : ℕ) : ℂ[X] := up (poly (mom n))
def κ (n : ℕ) : ℂ[X] := up (C 256⁻¹ * poly (cum' n))
theorem cumulants (n : ℕ) (h : n ≤ 20) : n * m n = ∑ j ∈ range (n + 1), n.choose j * (j * κ j * m (n - j)) := by
  have e := poly_eq (cum_check n h)
  rw [poly_foldr, poly_pscale] at e
  have e' : (n : ℝ[X]) * poly (mom n) =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ[X]) * ((j : ℝ[X]) * (C 256⁻¹ * poly (cum' j)) * poly (mom (n - j))) := by
    calc _ = C 256⁻¹ * (C ((256 * n : ℤ) : ℝ) * poly (mom n)) := by
          rw [← mul_assoc, ← C_mul, ← C_eq_natCast]; congr 2; push_cast; ring
      _ = C 256⁻¹ * ∑ j ∈ range (n + 1), poly (pscale (n.choose j * j) (pmul (cum' j) (mom (n - j)))) := congrArg _ e
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [poly_pscale, poly_pmul]; push_cast; rw [C_mul, C_eq_natCast, C_eq_natCast]; ring
  have u := congrArg up e'
  simp only [map_mul up (_ : ℝ[X]) (poly (mom _)), map_mul up (Nat.cast _), map_sum, map_natCast] at u
  exact u
theorem mix (u : Fin 5 → ℂ[X] × ℂ[X]) : ∑ x ∈ ({-1, 0, 1} : Finset ℤ), up (one x) • ex ((x : ℂ[X]) • u) = sized m u := funext fun α => by
  simp only [Ser.sum_apply, Ser.smul_apply, ex, sized, mono_smul, Pi.one_apply, one_mul, smul_comm (up _), ← smul_sum, smul_eq_mul, ← mul_assoc, ← sum_mul]
  congr 2
  rw [sum_insert (by decide), sum_pair (by decide)]
  have half : (C (2 : ℂ)⁻¹ : ℂ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; simp
  simp only [one, m, mom]
  rcases Nat.eq_zero_or_pos (size α) with h | h
  · simp [h, poly_one]; linear_combination X * half
  · rcases (size α).even_or_odd with e | e
    · simp [h.ne', Nat.even_iff.1 e, e.neg_one_pow, poly_cons]; linear_combination X * half
    · simp [h.ne', Nat.odd_iff.1 e, e.neg_one_pow]

/-! ## Phases -/
variable (l : Fin 5 → Fin 256)
def turn (p : Fin 256) : Fin 5 → ℂ[X] × ℂ[X] := fun i => (C (root (l i) ^ p.val), C (conj (root (l i) ^ p.val)))
theorem prim : IsPrimitiveRoot (root 0) 512 := by
  convert Complex.isPrimitiveRoot_exp 512 (by norm_num) using 1
  rw [root]; congr 1; push_cast; simp only [Fin.val_zero, Nat.cast_zero]; ring
theorem root_base (i : Fin 256) : root i = root 0 ^ (2 * i.val + 1) := by
  rw [root, root, ← Complex.exp_nat_mul]; congr 1; push_cast; simp only [Fin.val_zero, Nat.cast_zero]; ring
theorem mono_phase (p : Fin 256) (β : Deg) : mono (turn l p) β = C ((root 0 ^ ∑ i, skew β i * (2 * (l i).val + 1)) ^ p.val) := by
  have z : root 0 ≠ 0 := prim.ne_zero (by norm_num)
  have sum (s : Finset (Fin 5)) (f : Fin 5 → ℤ) : root 0 ^ ∑ i ∈ s, f i = ∏ i ∈ s, root 0 ^ f i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => rw [sum_cons, prod_cons, zpow_add₀ z, ih]
  simp only [mono, turn, ← C_pow, ← C_mul, ← map_prod]
  rw [sum, ← prod_pow]
  refine congrArg C (prod_congr rfl fun i _ => ?_)
  rw [eq_inv_of_mul_eq_one_left (conj_root_pow (l i) p), root_base (l i), skew]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ z]
  congr 1
  push_cast; ring
theorem sum_phase {β : Deg} (h : Even (size β)) : ∑ p, mono (turn l p) β = if Res l β then 256 else 0 := by
  simp only [mono_phase, ← map_sum]
  set e := ∑ i, skew β i * (2 * (l i).val + 1) with he
  have ev : Even e := by
    have : e = size β + 2 * ∑ i, (skew β i * (l i).val - (β i).2) := by
      rw [he, size, mul_sum, Nat.cast_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [skew]; push_cast; ring
    rw [this]; exact ((Int.even_coe_nat _).2 h).add (even_two_mul _)
  rw [Fin.sum_univ_eq_sum_range (fun p => (root 0 ^ e) ^ p) 256]
  split_ifs with r
  · rw [(prim.zpow_eq_one_iff_dvd e).2 r]; simp [C_ofNat]
  · obtain ⟨d, hd⟩ := ev
    rw [geom_sum_eq (mt (prim.zpow_eq_one_iff_dvd e).1 r), ← zpow_natCast, ← zpow_mul, (prim.zpow_eq_one_iff_dvd _).2 ⟨d, by rw [hd]; push_cast; ring⟩]
    simp
def pair : Ser ℂ[X] := fun β => if Level β ∧ size β = 2 then -60 else 0
theorem blocks (hl : l ∈ tuples) : Agree (∑ p, sized κ (turn l p) + pair)
    fun β => up (block (Res l) β) := fun β le => by
  have q (x : ℝ[X]) : up ((fact β : ℝ)⁻¹ • x) = (fact β : ℚ)⁻¹ • up x := by
    rw [show (fact β : ℝ)⁻¹ • x = (fact β : ℚ)⁻¹ • x by rw [← Rat.cast_smul_eq_qsmul ℝ]; simp, map_rat_smul]
  have c : (C 256⁻¹ : ℝ[X]) * 256 = 1 := by rw [← C_ofNat, ← C_mul]; simp
  simp only [Ser.add_apply, Ser.sum_apply, pair, sized, ← smul_sum, ← mul_sum, block, κ, cum']
  rcases (size β).even_or_odd with e | ⟨j, e⟩
  · rw [sum_phase l e]
    by_cases two : size β = 2
    · by_cases v : Level β
      · have f : fact β = 1 := prod_eq_one fun i _ => by
          have := single_le_sum (f := fun i => (β i).1 + (β i).2) (fun _ _ => zero_le) (mem_univ i)
          have := v i
          rw [Nat.factorial_eq_one.2 (by unfold size at two; omega), Nat.factorial_eq_one.2 (by unfold size at two; omega), mul_one]
        simp only [two, v, v.res l, if_true, and_self, f, Nat.cast_one, inv_one, one_smul, cum, poly_cons, poly_nil]
        rw [show (256 : ℂ[X]) = up 256 from (map_ofNat ..).symm, show (-60 : ℂ[X]) = up (-60) by simp, ← map_mul, ← map_add]
        congr 1
        simp only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat, C_0, C_neg, C_ofNat]
        linear_combination (256 * X) * c
      · have r : ¬ Res l β := fun r => by have := counts.2.1 l hl β le v r; omega
        simp [v, r]
    · simp only [two, and_false, if_false, add_zero]
      split_ifs
      · rw [q, show (256 : ℂ[X]) = up 256 from (map_ofNat ..).symm, ← map_mul, mul_right_comm, c, one_mul]
      · simp
  · rw [if_neg (show size β ≠ 2 by omega), if_neg fun h => by omega, e, (odd_zero j (by omega)).1]
    simp

/-! ## One challenge -/
theorem at_challenge (c : Chal) (a : Fin 5 → ℕ) : (ex (∑ p, (c p : ℂ[X]) • Mom.turn l p) * gauss (-60) : Ser ℂ[X]) (diag a) =
    up (C ((fact (diag a) : ℝ)⁻¹ * ∏ i, herm (a i) (energy c (l i)))) := by
  have f (i) : (∑ p, (c p : ℂ[X]) • turn l p) i = (C (value (fun k => c k) (l i)), C (conj (value (fun k => c k) (l i)))) := by
    simp [turn, value, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [mul_comm, ex_eq, gauss, across_mul, across, fact, Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib, map_prod, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_Iic_pair, herm, mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun x hx => ?_
  have le := Nat.lt_succ_iff.1 (mem_range.1 hx)
  simp only [diag, ite_mul, zero_mul, sum_ite_eq, hx, if_true, f, Prod.fst_sub, Prod.snd_sub, smul_mul_smul_comm, ← mul_pow, ← C_mul]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show (-60 : ℂ[X]) = C (-60) by simp [C_ofNat], ← C_pow, ← C_pow, ← C_mul, smul_C, coe_mapRingHom, map_C, energy,
    Nat.cast_choose ℝ le]
  congr 1
  rw [Rat.smul_def]
  simp only [Complex.coe_algebraMap]
  push_cast
  have : ((a i).factorial : ℂ) ≠ 0 := by exact_mod_cast (a i).factorial_ne_zero
  field_simp
end Mom
open Mom

theorem moments : Moments := by
  intro l hl z hz a le
  have big := ((IsExp.prod univ fun p _ => isExp_sized (by simp [m, mom, poly_one]) cumulants (Mom.turn l p)).mul (k' := pair) (isExp_gauss (-60))).congr (blocks l hl)
  have mapped : IsExp (fun β => up (block (Res l) β)) fun α => up (z α) :=
    ⟨by simp [hz.1], fun α h => by simpa only [conv, map_mul, map_sum, map_natCast] using congrArg up (hz.2 α h)⟩
  have e := mapped.unique big _ le
  simp only [← mix] at e
  rw [prod_univ_sum, sum_mul, Ser.sum_apply] at e
  simp only [prod_smul, ← ex_sum, smul_mul_assoc, Ser.smul_apply, at_challenge, smul_eq_mul, ← map_prod, ← map_mul, ← map_sum] at e
  have n : (#Ball : ℝ) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  have f : (fact (diag a) : ℝ) ≠ 0 := by exact_mod_cast (fact_pos _).ne'
  rw [map_injective _ (algebraMap ℝ ℂ).injective e, map_sum]
  simp only [mul_comm _ (C _), ← smul_eq_C_mul, map_smul, Λ_weight, smul_eq_mul, mul_ite, mul_zero, ← sum_filter, mul_sum]
  refine sum_congr (by unfold Ball; congr) fun c _ => ?_
  field_simp

end JointTest.Share

import MoulinTracked.Proof.Lines35.LibNamesDefs
import MoulinTracked.Proof.Lines35.LibNamesLcB

open Finset PowerSeries
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

structure Norm4 (G : PLines ι Pt 93) : Prop where
  low : G.low = 4
  sc : G.h * G.σt = √1604 * √6422
  sq : ∀ a, ∑ j : Fin 89, ((G.w a (Fin.natAdd 4 j) : ℝ)) ^ 2 = 5981

noncomputable def uO (G : PLines ι Pt 93) (a : ι) : Option (Fin 89) → ℝ
  | none => 21 / √6422
  | some j => G.w a (Fin.natAdd 4 j) / √6422

def TH (T : Finset (Fin 93)) : Finset (Option (Fin 89)) := (univ.filter fun j : Fin 89 => Fin.natAdd 4 j ∈ T).map Function.Embedding.some
def nL (T : Finset (Fin 93)) : ℕ := (univ.filter fun i : Fin 4 => Fin.castAdd 89 i ∈ T).card

lemma sum_uO {G : PLines ι Pt 93} (hG : Norm4 G) (a : ι) : ∑ x, uO G a x ^ 2 = 1 := by
  rw [Fintype.sum_option]
  simp only [uO, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 6422 by norm_num), ← sum_div, hG.sq]
  norm_num

def app (l : Fin 4 → Bool) (r : Fin 89 → Bool) : Fin 93 → Bool := Fin.append (m := 4) (n := 89) l r
lemma app_l (l : Fin 4 → Bool) (r : Fin 89 → Bool) (i : Fin 4) : app l r (Fin.castAdd 89 i) = l i :=
  Fin.append_left (m := 4) (n := 89) l r i
lemma app_r (l : Fin 4 → Bool) (r : Fin 89 → Bool) (j : Fin 89) : app l r (Fin.natAdd 4 j) = r j :=
  Fin.append_right (m := 4) (n := 89) l r j
lemma app_eta (σ : Fin 93 → Bool) : app (fun i => σ (Fin.castAdd 89 i)) (fun j => σ (Fin.natAdd 4 j)) = σ :=
  Fin.append_castAdd_natAdd (m := 4) (n := 89) (f := σ)

def splitL : (Fin 4 → Bool) × Bool × (Option (Fin 89) → Bool) ≃ LCoin 93 where
  toFun c := (app c.1 fun j => c.2.2 (some j), c.2.1, c.2.2 none)
  invFun ω := (fun i => ω.1 (Fin.castAdd 89 i), ω.2.1, fun o => o.elim ω.2.2 fun j => ω.1 (Fin.natAdd 4 j))
  left_inv c := by
    refine Prod.ext (funext fun i => app_l c.1 (fun j => c.2.2 (some j)) i) (Prod.ext rfl (funext fun o => ?_))
    cases o with
    | none => rfl
    | some j => exact app_r c.1 (fun j => c.2.2 (some j)) j
  right_inv ω := Prod.ext (app_eta ω.1) rfl

lemma ite_sg (b : Bool) (inst : Decidable (b = true)) : @ite ℝ (b = true) inst 1 (-1) = sg b := by
  cases b <;> simp [sg]

lemma tl_sg (G : PLines ι Pt 93) (a : ι) (ω : LCoin 93) : G.tl a ω =
    ((40 * sg ω.2.1 + ∑ x : Fin 93, if x.val < G.low then sg (ω.1 x) else 0) / G.h) *
      (21 * sg ω.2.2 + ∑ x : Fin 93, if x.val < G.low then 0 else (G.w a x : ℝ) * sg (ω.1 x)) := rfl

lemma tl_split {G : PLines ι Pt 93} (hG : Norm4 G) (a : ι) (l : Fin 4 → Bool) (e : Bool) (σ : Option (Fin 89) → Bool) :
    G.tl a (splitL (l, e, σ)) / G.σt = ∑ x, ((40 * sg e + ∑ i, sg (l i)) / √1604 * uO G a x) * sg (σ x) := by
  have h1 : ∀ f : Fin 93 → ℝ, ∑ x, f x = ∑ i : Fin 4, f (Fin.castAdd 89 i) + ∑ j : Fin 89, f (Fin.natAdd 4 j) :=
    fun f => Fin.sum_univ_add (a := 4) (b := 89) f
  have h2 : ∀ i : Fin 4, ((Fin.castAdd 89 i : Fin (4 + 89)) : ℕ) < 4 := fun i => i.2
  have h3 : ∀ j : Fin 89, ¬ ((Fin.natAdd 4 j : Fin (4 + 89)) : ℕ) < 4 := fun j => by simp
  rw [Fintype.sum_option, tl_sg, h1, h1, hG.low, div_mul_eq_mul_div, div_div, hG.sc]
  simp only [splitL, Equiv.coe_fn_mk, if_pos (h2 _), if_neg (h3 _), app_l, app_r, sum_const_zero,
    add_zero, zero_add, uO]
  rw [mul_add, add_div, mul_sum, sum_div]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

lemma chi_split (T : Finset (Fin 93)) (l : Fin 4 → Bool) (e : Bool) (σ : Option (Fin 89) → Bool) :
    chiT (splitL (l, e, σ)).1 T = (∏ i, if Fin.castAdd 89 i ∈ T then sg (l i) else 1) *
      ∏ x, if x ∈ TH T then sg (σ x) else 1 := by
  have h1 : ∀ f : Fin 93 → ℝ, ∏ x, f x = (∏ i : Fin 4, f (Fin.castAdd 89 i)) * ∏ j : Fin 89, f (Fin.natAdd 4 j) :=
    fun f => Fin.prod_univ_add (a := 4) (b := 89) f
  rw [chiT, ← univ_inter T, ← prod_ite_mem, h1, Fintype.prod_option]
  simp only [splitL, Equiv.coe_fn_mk, sgn, app_l, app_r, ite_sg]
  simp [TH]

def aI (i n l : ℕ) : ℤ :=
  ∑ m ∈ range 5, kr i m * ((44 - 2 * m : ℤ) ^ n * ((44 - 2 * m) ^ 2 - 1604) ^ l + (-36 - 2 * m : ℤ) ^ n * ((-36 - 2 * m) ^ 2 - 1604) ^ l)

lemma scale_coeff (A : ℝ) (Ψ : ℝ⟦X⟧) (k : ℕ) :
    coeff k (rescale (A / √1604) Ψ * GQ ((A / √1604) ^ 2 - 1)) = ∑ n ∈ range (k + 1), coeff n Ψ *
      (if Even (k - n) then A ^ n * (A ^ 2 - 1604) ^ ((k - n) / 2) / (2 ^ ((k - n) / 2) * ((k - n) / 2)!) else 0) / √1604 ^ k := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (rescale (A / √1604) Ψ) * coeff j (GQ ((A / √1604) ^ 2 - 1)))]
  refine sum_congr rfl fun n hn => ?_
  simp only [coeff_rescale, GQ, coeff_mk]
  split_ifs with h
  · obtain ⟨l, hl⟩ := h
    have s2 : √1604 ^ 2 = (1604 : ℝ) := Real.sq_sqrt (by norm_num)
    have s0 : √1604 ≠ (0 : ℝ) := by positivity
    have hk : k = n + 2 * l := by have := mem_range.1 hn; omega
    rw [hl, show (l + l) / 2 = l by omega, show (A / √1604) ^ 2 - 1 = (A ^ 2 - 1604) / √1604 ^ 2 by
      rw [div_pow, s2]; ring, hk, pow_add, pow_mul, div_pow, div_pow]
    field_simp
  · simp

theorem lc_formula {G : PLines ι Pt 93} (hG : Norm4 G) (ρ : ℝ) (a : ι) (T : Finset (Fin 93)) (k : ℕ) :
    lc G ρ a T k = ρ ^ k * √(k ! : ℝ) / √1604 ^ k * ∑ n ∈ range (k + 1), coeff n (Psi (TH T) (uO G a)) *
      (if Even (k - n) then (aI (nL T) n ((k - n) / 2) : ℝ) / (32 * 2 ^ ((k - n) / 2) * ((k - n) / 2)!) else 0) := by
  set Ψ := Psi (TH T) (uO G a)
  set Φ : ℝ → ℝ := fun A => coeff k (rescale (A / √1604) Ψ * GQ ((A / √1604) ^ 2 - 1)) with hΦ
  have hk : (0 : ℝ) < k ! := by positivity
  have h1 : ∀ A : ℝ, ∑ σ : Option (Fin 89) → Bool, (∏ x, if x ∈ TH T then sg (σ x) else 1) *
      h k (∑ x, (A / √1604 * uO G a x) * sg (σ x)) = √(k ! : ℝ) * (2 ^ 90 * Φ A) := by
    intro A
    have e1 : ∀ z, h k z = √(k ! : ℝ) * coeff k (HS 1 z) := fun z => by
      simp only [h, HS, coeff_mk, one_pow, one_mul]
      have := Real.sqrt_pos.2 hk
      nth_rewrite 3 [← Real.mul_self_sqrt hk.le]
      field_simp
    have e2 : ∑ x, (A / √1604 * uO G a x) ^ 2 = (A / √1604) ^ 2 := by
      simp only [mul_pow, ← mul_sum, sum_uO hG, mul_one]
    have e3 := congrArg (fun F => coeff k (F * GQ ((A / √1604) ^ 2 - 1))) (sum_coins (TH T) (uO G a) (A / √1604))
    simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Fintype.card_option, Fintype.card_fin] at e3
    simp only [e1, HS_sum, e2, hΦ]
    rw [← e3, mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  have h2 : ∑ ω : LCoin 93, chiT ω.1 T * h k (G.tl a ω / G.σt) =
      √(k ! : ℝ) * 2 ^ 90 * ∑ m ∈ range 5, (kr (nL T) m : ℝ) * (Φ (40 + (4 - 2 * m)) + Φ (-40 + (4 - 2 * m))) := by
    rw [← splitL.sum_comp, Fintype.sum_prod_type, nL, ← kraw _ fun s => Φ (40 + s) + Φ (-40 + s), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [tl_split hG, chi_split, mul_assoc _ (∏ x, if x ∈ TH T then _ else _), ← mul_sum, h1, Fintype.sum_bool]
    simp only [sg, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
    ring
  have hc : (Fintype.card (LCoin 93) : ℝ) = 2 ^ 90 * 32 := by simp [LCoin]; norm_num
  rw [lc, h2, hc]
  simp only [hΦ, scale_coeff, ← sum_add_distrib, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  split_ifs
  · simp only [aI, Int.cast_sum, sum_div, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    rw [show (40 : ℝ) + (4 - 2 * m) = 44 - 2 * m by ring, show (-40 : ℝ) + (4 - 2 * m) = -36 - 2 * m by ring]
    field_simp
  · simp

def SQ (E : ℕ → ℚ) (i j k : ℕ) : ℚ :=
  ∑ n ∈ range (k + 1), if j ≤ n ∧ (k - n) % 2 = 0 then
    E (n - j) * (|aI i n ((k - n) / 2)| / (32 * 2 ^ ((k - n) / 2) * ((k - n) / 2)!)) else 0

theorem lc_low {G : PLines ι Pt 93} (hG : Norm4 G) (ρ : ℝ) (a : ι) {T : Finset (Fin 93)} {k : ℕ} (h : k < (TH T).card) :
    lc G ρ a T k = 0 := by
  rw [lc_formula hG, sum_eq_zero fun n hn => by rw [Psi_low _ _ (by have := mem_range.1 hn; omega), zero_mul], mul_zero]

theorem lc_sq_le {G : PLines ι Pt 93} (hG : Norm4 G) (ρ : ℝ) (a : ι) (T : Finset (Fin 93)) {v : ℝ} {P : ℕ → ℝ}
    {E : ℕ → ℚ} {N k : ℕ} (hv : ∀ x ∈ TH T, uO G a x ^ 2 ≤ v ^ 2) (hP : ∀ r, Even r → r ≤ N → ∑ x, uO G a x ^ r ≤ P r)
    (hE : EOK (TH T).card P v (fun n => E n) N) (hk : k ≤ (TH T).card + N) :
    lc G ρ a T k ^ 2 ≤ (∏ x ∈ TH T, uO G a x ^ 2) * ((ρ ^ 2) ^ k * k ! * (SQ E (nL T) (TH T).card k : ℝ) ^ 2 / 1604 ^ k) := by
  have h1 : |∑ n ∈ range (k + 1), coeff n (Psi (TH T) (uO G a)) *
      (if Even (k - n) then (aI (nL T) n ((k - n) / 2) : ℝ) / (32 * 2 ^ ((k - n) / 2) * ((k - n) / 2)!) else 0)| ≤
      |∏ x ∈ TH T, uO G a x| * (SQ E (nL T) (TH T).card k : ℝ) := by
    rw [SQ, Rat.cast_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    have hn' := mem_range.1 hn
    by_cases h2 : (TH T).card ≤ n
    · by_cases h3 : Even (k - n)
      · rw [if_pos h3, if_pos ⟨h2, Nat.even_iff.1 h3⟩, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 32 * 2 ^ ((k - n) / 2) * ((k - n) / 2)!)]
        push_cast
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Psi_le _ _ hv hP hE h2 (by omega)) (by positivity)
      · rw [if_neg h3, if_neg (show ¬ ((TH T).card ≤ n ∧ (k - n) % 2 = 0) from fun h => h3 (Nat.even_iff.2 h.2))]; simp
    · rw [Psi_low _ _ (not_le.1 h2), if_neg (show ¬ ((TH T).card ≤ n ∧ (k - n) % 2 = 0) from fun h => h2 h.1)]; simp
  rw [lc_formula hG, mul_pow, ← sq_abs (∑ _ ∈ _, _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [mul_pow, sq_abs, prod_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm k 2,
    pow_mul, pow_mul, Real.sq_sqrt (by norm_num)]
  ring

end MoulinTracked.Proof.Signs35.Names

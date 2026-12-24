import Moulin.Proof.Renyi.HLaw
import Moulin.Proof.Renyi.HTabMDefs

open Finset

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab

namespace Hlaw

def Srow (i : Fin 4) : ℕ := ∑ k, (row i k).natAbs

lemma rows_ofFn : ∀ i : Fin 4, Htab.rows.getD i [] = List.ofFn (row i) := by decide +kernel

lemma Srow_le : ∀ i : Fin 4, Srow i ≤ T := by decide +kernel

lemma absSum_eq (i : Fin 4) : absSum (Htab.rows.getD i []) = Srow i := by
  rw [rows_ofFn, absSum, List.map_ofFn, List.sum_ofFn]; rfl

def ek (a : ℤ) (b : Bool) : ℕ := if b = decide (0 ≤ a) then 2 * a.natAbs else 0

lemma ek_eq (a : ℤ) (b : Bool) : (ek a b : ℤ) = |a| + a * sg b := by
  unfold ek sg
  rcases le_or_gt 0 a with h | h
  · have e : |a| = a := abs_of_nonneg h
    have e' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h
    cases b <;> simp [h, e, e'] <;> omega
  · have e : |a| = -a := abs_of_neg h
    have e' : (a.natAbs : ℤ) = -a := by rw [Int.ofNat_natAbs_of_nonpos h.le]
    have h' : ¬ (0 ≤ a) := by omega
    cases b <;> simp [h', e, e'] <;> omega

lemma ek_le (a : ℤ) (b : Bool) : ek a b ≤ 2 * a.natAbs := by unfold ek; split_ifs <;> omega

def eN (i : Fin 4) (η : Fin 14 → Bool) : ℕ := ∑ k, ek (row i k) (η k)

lemma eN_eq (i : Fin 4) (η : Fin 14 → Bool) : (eN i η : ℤ) = Srow i + dotR i η := by
  unfold eN Srow dotR
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => ek_eq _ _

lemma eN_le (i : Fin 4) (η : Fin 14 → Bool) : eN i η ≤ 2 * Srow i := by
  unfold eN Srow; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => ek_le _ _

def uN (ω : Om) : ℕ := eN (sel ω.2) ω.1 + (T - Srow (sel ω.2))

lemma uN_eq (ω : Om) : (uN ω : ℤ) = tv ω + T := by
  have h := Srow_le (sel ω.2)
  unfold uN
  rw [tv_eq]
  push_cast [h]
  rw [eN_eq]; ring

lemma uN_le (ω : Om) : uN ω ≤ 2 * T := by
  have h1 := eN_le (sel ω.2) ω.1
  have h2 := Srow_le (sel ω.2)
  unfold uN; omega

def cnt (s : ℕ) : ℕ := (univ.filter fun ω : Om => uN ω = s).card

lemma sum_uN {M : Type} [AddCommMonoid M] (G : ℕ → M) :
    ∑ ω : Om, G (uN ω) = ∑ s ∈ range (2 * T + 1), cnt s • G s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := uN) (t := range (2 * T + 1))
    (fun ω _ => mem_range.2 (Nat.lt_succ_of_le (uN_le ω)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => congrArg G (Finset.mem_filter.1 hω).2, Finset.sum_const]
  rfl

lemma tv_uN (ω : Om) : tv ω = (uN ω : ℤ) - T := by have := uN_eq ω; omega

lemma sum_F {M : Type} [AddCommMonoid M] (F : ℤ → M) :
    ∑ ω : Om, F (tv ω) = ∑ s ∈ range (2 * T + 1), cnt s • F ((s : ℤ) - T) := by
  simp only [tv_uN]
  exact sum_uN (fun s : ℕ => F ((s : ℤ) - T))

lemma cnt_le (s : ℕ) : cnt s ≤ 2 ^ 17 := by
  unfold cnt
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Fintype.card_prod]

lemma rowGen_eq (w : ℕ) (i : Fin 4) :
    rowGen w (Htab.rows.getD i []) = ∑ η : Fin 14 → Bool, 2 ^ (w * eN i η) := by
  rw [rows_ofFn, rowGen, List.map_ofFn, List.prod_ofFn]
  have h1 : ∀ k : Fin 14, ((fun a : ℤ => 1 + 2 ^ (w * (2 * a.natAbs))) ∘ row i) k =
      ∑ b : Bool, 2 ^ (w * ek (row i k) b) := by
    intro k
    simp only [Function.comp, Fintype.sum_bool, ek]
    rcases le_or_gt 0 (row i k) with h | h
    · simp [h]; ring
    · have h' : ¬ (0 ≤ row i k) := by omega
      simp [h']
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, eN, Finset.mul_sum]

lemma pmfP_eq (w : ℕ) : pmfP w = ∑ ω : Om, 2 ^ (w * uN ω) := by
  have hr : ∀ i : Fin 4, ∑ η : Fin 14 → Bool, 2 ^ (w * (eN i η + (T - Srow i))) =
      rowGen w (Htab.rows.getD i []) * 2 ^ (w * (T - absSum (Htab.rows.getD i []))) := by
    intro i
    rw [rowGen_eq, absSum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← pow_add, mul_add]
  have hs : ∑ ω : Om, 2 ^ (w * uN ω) =
      ∑ β : Fin 3 → Bool, (fun i : Fin 4 => ∑ η : Fin 14 → Bool, 2 ^ (w * (eN i η + (T - Srow i))))
        (sel β) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hs, sum_sel (fun i : Fin 4 => ∑ η : Fin 14 → Bool, 2 ^ (w * (eN i η + (T - Srow i))))]
  simp only [hr]
  rw [pmfP]
  simp [List.range_succ, mwL, smul_eq_mul]
  ring

lemma pmfP_cnt (w : ℕ) : pmfP w = ∑ s ∈ range (2 * T + 1), cnt s * 2 ^ (w * s) := by
  rw [pmfP_eq, sum_uN (fun s => 2 ^ (w * s))]
  simp only [smul_eq_mul]

lemma digit_sum (w : ℕ) (c : ℕ → ℕ) (hc : ∀ t, c t < 2 ^ w) : ∀ (n s : ℕ),
    ((∑ t ∈ range n, c t * 2 ^ (w * t)) >>> (w * s)) % 2 ^ w = if s < n then c s else 0 := by
  have lt : ∀ n, ∑ t ∈ range n, c t * 2 ^ (w * t) < 2 ^ (w * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_add, mul_one]
      have := hc n
      calc _ < 2 ^ (w * n) + c n * 2 ^ (w * n) := by omega
        _ = (c n + 1) * 2 ^ (w * n) := by ring
        _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have ih' := ih s
    rw [Nat.shiftRight_eq_div_pow] at ih' ⊢
    rw [Finset.sum_range_succ]
    rcases lt_trichotomy s n with h | h | h
    · have hm : c n * 2 ^ (w * n) = (2 ^ w * (c n * 2 ^ (w * (n - s - 1)))) * 2 ^ (w * s) := by
        have e : n = (n - s - 1) + s + 1 := by omega
        have e2 : w * n = w + w * (n - s - 1) + w * s := by
          calc w * n = w * ((n - s - 1) + s + 1) := by rw [← e]
            _ = _ := by ring
        rw [e2, pow_add, pow_add]; ring
      rw [hm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left, ih', if_pos h,
        if_pos (by omega)]
    · subst h
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (lt s), zero_add,
        Nat.mod_eq_of_lt (hc s), if_pos (by omega)]
    · have hlt : ∑ t ∈ range n, c t * 2 ^ (w * t) + c n * 2 ^ (w * n) < 2 ^ (w * s) := by
        have := lt (n + 1)
        rw [Finset.sum_range_succ] at this
        exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
      rw [Nat.div_eq_of_lt hlt, if_neg (by omega)]
      simp

end Hlaw

end Moulin.Proof.Renyi.H

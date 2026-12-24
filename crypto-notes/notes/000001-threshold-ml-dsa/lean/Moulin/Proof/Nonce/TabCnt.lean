import Moulin.Model.Nonce
import Moulin.Proof.Nonce.TabVec

open Finset

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Nonce
open Moulin.Proof.Nonce.Htab

namespace Hcnt

def pc (β : Fin 7 → Bool) : ℕ := ∑ k, if β k then 1 else 0

lemma lc_eq (ω : Om) : lc ω = (pc ω.2 : ℤ) := by
  unfold lc pc bt; push_cast; rfl

lemma pc_lt (β : Fin 7 → Bool) : pc β < 8 := by
  have : pc β ≤ ∑ _k : Fin 7, 1 := sum_le_sum fun k _ => by split_ifs <;> omega
  simp at this; omega

lemma card_pc : ∀ c < 8, (univ.filter fun β : Fin 7 → Bool => pc β = c).card = wts.getD c 0 := by
  decide +kernel

lemma rowsAbs_eq : ∀ c < 8, rowsAbs.getD c [] = List.ofFn (fun k : Fin 14 => (M k + (c : ℤ) * V k).natAbs) := by
  decide +kernel

def Ssum (c : ℕ) : ℕ := (rowsAbs.getD c []).sum

lemma Ssum_ok : ∀ c < 8, Ssum c % 2 = 0 ∧ Ssum c ≤ 2 * T := by decide +kernel

lemma Ssum_eq (c : ℕ) (hc : c < 8) : (Ssum c : ℤ) = ∑ k, |M k + (c : ℤ) * V k| := by
  unfold Ssum
  rw [rowsAbs_eq c hc, List.sum_ofFn]
  push_cast
  rfl

def ek (a : ℤ) (b : Bool) : ℕ := if b = decide (0 ≤ a) then a.natAbs else 0

lemma ek_eq (a : ℤ) (b : Bool) : 2 * (ek a b : ℤ) = |a| + a * sg b := by
  unfold ek sg
  rcases le_or_gt 0 a with h | h
  · have e : |a| = a := abs_of_nonneg h
    have e' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h
    cases b
    · simp [h, e]
    · simp [h, e, e']; ring
  · have e : |a| = -a := abs_of_neg h
    have e' : (a.natAbs : ℤ) = -a := by rw [Int.ofNat_natAbs_of_nonpos h.le]
    have h' : ¬ (0 ≤ a) := by omega
    cases b
    · simp [h', e, e']; ring
    · simp [h', e]

lemma ek_le (a : ℤ) (b : Bool) : ek a b ≤ a.natAbs := by unfold ek; split_ifs <;> omega

def eN (c : ℕ) (η : Fin 14 → Bool) : ℕ := ∑ k, ek (M k + (c : ℤ) * V k) (η k)

lemma two_eN (ω : Om) : 2 * (eN (pc ω.2) ω.1 : ℤ) = Ssum (pc ω.2) + 2 * tv ω := by
  have e1 : 2 * (eN (pc ω.2) ω.1 : ℤ) =
      ∑ k, (|M k + (pc ω.2 : ℤ) * V k| + (M k + (pc ω.2 : ℤ) * V k) * sg (ω.1 k)) := by
    unfold eN; push_cast; rw [mul_sum]; exact sum_congr rfl fun k _ => ek_eq _ _
  rw [e1, sum_add_distrib, Ssum_eq _ (pc_lt _), two_tv, lc_eq]
  congr 1
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma eN_le (c : ℕ) (hc : c < 8) (η : Fin 14 → Bool) : eN c η ≤ Ssum c := by
  have : (eN c η : ℤ) ≤ Ssum c := by
    rw [Ssum_eq c hc]; unfold eN; push_cast
    exact sum_le_sum fun k _ => by
      calc (ek (M k + (c : ℤ) * V k) (η k) : ℤ) ≤ ((M k + (c : ℤ) * V k).natAbs : ℤ) := by
            exact_mod_cast ek_le _ _
        _ = |M k + (c : ℤ) * V k| := Int.natCast_natAbs _
  exact_mod_cast this

def uN (ω : Om) : ℕ := eN (pc ω.2) ω.1 + (T - Ssum (pc ω.2) / 2)

lemma uN_eq (ω : Om) : (uN ω : ℤ) = tv ω + T := by
  have h := two_eN ω
  have hs := Ssum_ok _ (pc_lt ω.2)
  unfold uN
  have hle : Ssum (pc ω.2) / 2 ≤ T := by omega
  rw [Nat.cast_add, Nat.cast_sub hle]
  have : ((Ssum (pc ω.2) / 2 : ℕ) : ℤ) * 2 = Ssum (pc ω.2) := by
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hs.1); exact_mod_cast this
  linarith

lemma uN_le (ω : Om) : uN ω ≤ 2 * T := by
  have h1 := eN_le _ (pc_lt ω.2) ω.1
  have hs := Ssum_ok _ (pc_lt ω.2)
  unfold uN; omega

lemma tv_uN (ω : Om) : tv ω = (uN ω : ℤ) - T := by have := uN_eq ω; omega

def cnt (s : ℕ) : ℕ := (univ.filter fun ω : Om => uN ω = s).card

lemma sum_uN {A : Type} [AddCommMonoid A] (G : ℕ → A) :
    ∑ ω : Om, G (uN ω) = ∑ s ∈ range (2 * T + 1), cnt s • G s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := uN) (t := range (2 * T + 1))
    (fun ω _ => mem_range.2 (Nat.lt_succ_of_le (uN_le ω)))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun ω hω => congrArg G (mem_filter.1 hω).2, sum_const]
  rfl

lemma sum_F {A : Type} [AddCommMonoid A] (F : ℤ → A) :
    ∑ ω : Om, F (tv ω) = ∑ s ∈ range (2 * T + 1), cnt s • F ((s : ℤ) - T) := by
  simp only [tv_uN]
  exact sum_uN (fun s : ℕ => F ((s : ℤ) - T))

lemma card_om : Fintype.card Om = 2 ^ 21 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

lemma cnt_le (s : ℕ) : cnt s ≤ 2 ^ 21 := by
  unfold cnt
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, card_om]

lemma sum_cnt : ∑ s ∈ range (2 * T + 1), cnt s = 2 ^ 21 := by
  have h := sum_uN (fun _ => (1 : ℕ))
  have h2 : ∑ _ω : Om, (1 : ℕ) = 2 ^ 21 := by rw [sum_const, card_univ, card_om, smul_eq_mul, mul_one]
  rw [h2] at h
  rw [h]
  exact sum_congr rfl fun s _ => by rw [smul_eq_mul, mul_one]

lemma rowGen_eq (w : ℕ) : ∀ l : List ℕ, rowGen w l = (l.map fun r => 1 + 2 ^ (w * r)).prod
  | [] => rfl
  | r :: rs => by
    rw [rowGen, rowGen_eq w rs, List.map_cons, List.prod_cons, Nat.shiftLeft_eq]
    ring

lemma rowGen_sum (w c : ℕ) (hc : c < 8) :
    rowGen w (rowsAbs.getD c []) = ∑ η : Fin 14 → Bool, 2 ^ (w * eN c η) := by
  rw [rowGen_eq, rowsAbs_eq c hc, List.map_ofFn, List.prod_ofFn]
  have h1 : ∀ k : Fin 14, ((fun r : ℕ => 1 + 2 ^ (w * r)) ∘ fun k => (M k + (c : ℤ) * V k).natAbs) k =
      ∑ b : Bool, 2 ^ (w * ek (M k + (c : ℤ) * V k) b) := by
    intro k
    simp only [Function.comp, Fintype.sum_bool, ek]
    rcases le_or_gt 0 (M k + (c : ℤ) * V k) with h | h
    · simp [h]; ring
    · have h' : ¬ (0 ≤ M k + (c : ℤ) * V k) := by omega
      simp [h']
  rw [prod_congr rfl fun k _ => h1 k, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun η _ => ?_
  rw [prod_pow_eq_pow_sum, eN, mul_sum]

lemma sum_pc {A : Type} [AddCommMonoid A] (H : ℕ → A) :
    ∑ β : Fin 7 → Bool, H (pc β) = ∑ c ∈ range 8, wts.getD c 0 • H c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pc) (t := range 8) (fun β _ => mem_range.2 (pc_lt β))]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_congr rfl fun β hβ => congrArg H (mem_filter.1 hβ).2, sum_const, card_pc c (mem_range.1 hc)]

theorem pmfP_eq (w : ℕ) : pmfP w = ∑ ω : Om, 2 ^ (w * uN ω) := by
  have hs : ∑ ω : Om, 2 ^ (w * uN ω) = ∑ β : Fin 7 → Bool,
      (fun c => ∑ η : Fin 14 → Bool, 2 ^ (w * (eN c η + (T - Ssum c / 2)))) (pc β) := by
    rw [Fintype.sum_prod_type, sum_comm]; rfl
  rw [hs, sum_pc (fun c => ∑ η : Fin 14 → Bool, 2 ^ (w * (eN c η + (T - Ssum c / 2))))]
  unfold pmfP
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, sum_range_succ, sum_range_zero]
  have hr : ∀ c < 8, (wts.getD c 0 * rowGen w (rowsAbs.getD c [])) <<< (w * (T - (rowsAbs.getD c []).sum / 2)) =
      wts.getD c 0 • ∑ η : Fin 14 → Bool, 2 ^ (w * (eN c η + (T - Ssum c / 2))) := by
    intro c hc
    have hS : (rowsAbs.getD c []).sum = Ssum c := rfl
    rw [hS, Nat.shiftLeft_eq, rowGen_sum w c hc, smul_eq_mul, mul_assoc, sum_mul]
    refine congrArg (wts.getD c 0 * ·) (sum_congr rfl fun η _ => ?_)
    rw [← pow_add, mul_add]
  rw [hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num), hr 4 (by norm_num),
    hr 5 (by norm_num), hr 6 (by norm_num), hr 7 (by norm_num)]
  ring

theorem pmfP_vsum (w : ℕ) : pmfP w = vsum w (2 * T + 1) cnt := by
  rw [pmfP_eq, sum_uN (fun s => 2 ^ (w * s))]
  unfold vsum
  exact sum_congr rfl fun s _ => by rw [smul_eq_mul]

end Hcnt

end Moulin.Proof.Nonce

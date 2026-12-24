import MoulinHelped.Witness.PackedControls.GameCoverRareMoves
import MoulinHelped.Witness.PackedControls.GameCoverRareTold
open Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem sgn_neg (x : Fp) : sgn (-x) = -sgn x := by unfold sgn; rw [neg_mul_neg, neg_mul]

def ones : Finset Fp := univ.filter fun x => sgn x = 1

theorem card_ones : 2 * #ones ≤ Fintype.card Fp := by
  have hdis : Disjoint ones (ones.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    have h1 := (mem_filter.1 hx).2
    have h2 := (mem_filter.1 hy).2
    rw [sgn_neg, h2] at h1
    exact two_ne (by linear_combination (-1 : Fp) * h1)
  have hcard : #(ones.image Neg.neg) = #ones := card_image_of_injective _ neg_injective
  have hu := Finset.card_union_eq_card_add_card.2 hdis
  have hle := card_le_univ (ones ∪ ones.image Neg.neg)
  omega

def posK (k : Fin 8) : ℕ := tc.slots * (rest tc false + aOf tc (nK k)) + sOf tc (nK k)
theorem tc_k : tc.slots = 2 := rfl
theorem tc_tries : tc.attempts = 4 := rfl
theorem aOf_nK (k : Fin 8) : aOf tc (nK k) = 22 * polysPerVector tc + 764 * (k.val / 4) + (719 + 44 * (k.val % 2)) ∧
    sOf tc (nK k) = k.val / 2 % 2 := by
  have hk := k.isLt
  have e1 : ¬ nK k < 61952 * tc.attempts := by unfold nK; rw [tc_tries]; omega
  have hm : nK k - 61952 * tc.attempts = 764 * (k.val / 2) + (719 + 44 * (k.val % 2)) := by unfold nK; omega
  have hd : (764 * (k.val / 2) + (719 + 44 * (k.val % 2))) / 764 = k.val / 2 := by
    rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (show 719 + 44 * (k.val % 2) < 764 by omega), add_zero]
  have hmod : (764 * (k.val / 2) + (719 + 44 * (k.val % 2))) % 764 = 719 + 44 * (k.val % 2) := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  unfold aOf sOf
  rw [if_neg e1, if_neg e1, tc_k, hm, hd, hmod]
  constructor <;> omega
theorem posK_eq (k : Fin 8) : posK k = 2 * (rest tc false + (22 * polysPerVector tc + 764 * (k.val / 4) + (719 + 44 * (k.val % 2)))) +
    k.val / 2 % 2 := by
  unfold posK; rw [(aOf_nK k).1, (aOf_nK k).2, tc_k]
theorem posK_inj : Function.Injective posK := fun a b h => by
  have ha := posK_eq a; have hb := posK_eq b
  have := a.isLt; have := b.isLt
  exact Fin.ext (by omega)
theorem posK_low (k : Fin 8) : tc.slots * rest tc false ≤ posK k := by
  unfold posK; have := Nat.mul_le_mul_left tc.slots (Nat.le_add_right (rest tc false) (aOf tc (nK k))); omega
theorem posK_dealt (k : Fin 8) : posK k / tc.slots < (count tc false).1 := by
  obtain ⟨he, hs, -⟩ := (Prog.placed Gc tc tcPack (sizes Gc tc tcPack)).1 (nK k) (nK_lt k.isLt)
  have h1 := Find.start_le tc
  have h2 := Fit.count_false' tc
  unfold posK
  rw [Nat.mul_add_div (by rw [tc_k]; omega), Nat.div_eq_of_lt hs]
  omega
theorem aAt_pos (V : Dealt) (k : Fin 8) : aAt tc V (aOf tc (nK k)) (sOf tc (nK k)) = V false (posK k) := rfl

def dY (y : Fin 8 → Fp) : Bool → Vals := fun b n => if b then 0 else ∑ k, if n = posK k then ((y k, 0) : Twin) else 0
theorem dY_untied (y : Fin 8 → Fp) : Find.Untied tc (dY y) := by
  refine ⟨fun n hn => ?_, fun n _ => rfl⟩
  simp only [dY, Bool.false_eq_true, if_false]
  exact sum_eq_zero fun k _ => if_neg (by have := posK_low k; omega)
theorem dY_at (y : Fin 8 → Fp) (k : Fin 8) : (dY y false (posK k)).1 = y k := by
  simp only [dY, Bool.false_eq_true, if_false]
  rw [sum_eq_single k (fun k' _ h => if_neg fun e => h (posK_inj e).symm) (fun h => absurd (mem_univ k) h), if_pos rfl]

theorem sum_ones (a : Fp) : (∑ x : Fp, if sgn (a + x) = 1 then (1 : ℝ≥0∞) else 0) = #ones := by
  rw [show (∑ x : Fp, if sgn (a + x) = 1 then (1 : ℝ≥0∞) else 0) = ∑ x : Fp, if sgn x = 1 then (1 : ℝ≥0∞) else 0 from
    Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => rfl, Finset.sum_boole]
  rfl

theorem eight_le_of {a N : ℕ} (h : 2 * a ≤ N) : ((a : ℝ≥0∞) ^ 8) / (N : ℝ≥0∞) ^ 8 ≤ (2 ^ 8 : ℝ≥0∞)⁻¹ := by
  have hN : 2 ^ 8 * a ^ 8 ≤ N ^ 8 := by
    calc 2 ^ 8 * a ^ 8 = (2 * a) ^ 8 := by ring
      _ ≤ _ := Nat.pow_le_pow_left h 8
  have hN' : (2 : ℝ≥0∞) ^ 8 * (a : ℝ≥0∞) ^ 8 ≤ (N : ℝ≥0∞) ^ 8 := by
    have := (Nat.cast_le (α := ℝ≥0∞)).2 hN
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have h2 : (2 : ℝ≥0∞) ^ 8 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ 8 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine ENNReal.div_le_of_le_mul ?_
  calc (a : ℝ≥0∞) ^ 8 = (2 ^ 8)⁻¹ * (2 ^ 8 * (a : ℝ≥0∞) ^ 8) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul]
    _ ≤ (2 ^ 8)⁻¹ * (N : ℝ≥0∞) ^ 8 := by gcongr
theorem eight_le : ((#ones : ℝ≥0∞) ^ 8) / (Fintype.card Fp : ℝ≥0∞) ^ 8 ≤ (2 ^ 8 : ℝ≥0∞)⁻¹ := eight_le_of card_ones

theorem tellRare : TellRare := fun δ => by
  obtain ⟨shift, hm⟩ := movesC δ
  have hev : ∀ T, (if ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T then (1 : ℝ≥0∞) else 0) ≤
      (if ∀ k : Fin 8, sgn (Vc δ T false (posK k)) = 1 then (1 : ℝ≥0∞) else 0) := by
    intro T
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (fun k => by rw [← aAt_pos (Vc δ T) k]; exact allOne_of h1.1 h1.2 k.isLt) h2
    · exact zero_le
    · exact le_rfl
  refine (Tool.Hyb.avg_mono _ hev).trans ?_
  rw [Find.avg_unif_shifts _ fun y : Fin 8 → Fp => shift (dY y)]
  refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (Tool.Hyb.avg_const _ _).le
  have hmove : ∀ (y : Fin 8 → Fp) (k : Fin 8), Vc δ (T + shift (dY y)) false (posK k) = Vc δ T false (posK k) + y k :=
    fun y k => by rw [hm _ (dY_untied y) T false (posK k) (by simpa using posK_dealt k), dY_at]
  simp only [hmove]
  have hprod : ∀ y : Fin 8 → Fp, (if ∀ k : Fin 8, sgn (Vc δ T false (posK k) + y k) = 1 then (1 : ℝ≥0∞) else 0) =
      ∏ k : Fin 8, if sgn (Vc δ T false (posK k) + y k) = 1 then (1 : ℝ≥0∞) else 0 := fun y => by
    rw [Finset.prod_boole]; simp
  simp only [hprod]
  rw [← Fintype.prod_sum (fun k x => if sgn (Vc δ T false (posK k) + x) = 1 then (1 : ℝ≥0∞) else 0)]
  simp only [sum_ones, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
  exact eight_le
end MoulinHelped.Packed.Ablation.Game.Cover.Rare

import Common.Laws
import Graupel.Proof.StockRateMean
import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common Common.Stock
noncomputable section
namespace Graupel.Proof.Sign.Stock
open Classical Finset Function
open Graupel (chance)
open scoped ENNReal

abbrev Ix := Fin 11 × Fin 256
def flat : Ix ≃ Fin (5 * 256) ⊕ Fin (6 * 256) :=
  ((Equiv.prodCongr (finSumFinEquiv (m := 5) (n := 6)).symm (Equiv.refl (Fin 256))).trans (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)
def keyOf (ω : Draw Ix) : Pair :=
  (fun n => -4 + ((ω (flat.symm (.inl n)) : ℕ) : ℤ), fun n => -4 + ((ω (flat.symm (.inr n)) : ℕ) : ℤ))
theorem flat_one (j : Fin 5) (i : Fin 256) : flat.symm (.inl (finProdFinEquiv (j, i))) = (Fin.castAdd 6 j, i) := by
  simp [flat]; rfl
theorem flat_two (j : Fin 6) (i : Fin 256) : flat.symm (.inr (finProdFinEquiv (j, i))) = (Fin.natAdd 5 j, i) := by
  simp [flat]; rfl
def split : Draw Ix ≃ Vec 5 (Fin 9) × Vec 6 (Fin 9) :=
  (Equiv.arrowCongr flat (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem chance_stock (E : Pair → Prop) :
    chance key E = (#{ω : Draw Ix | E (keyOf ω)} : ℝ≥0∞) / Fintype.card (Draw Ix) := by
  let f := fun (n : ℕ) (v : Vec n (Fin 9)) (i : Fin (n * 256)) => (-4 : ℤ) + ((v i : ℕ) : ℤ)
  have h1 : key = (unif (Vec 5 (Fin 9))).bind fun u =>
      (unif (Vec 6 (Fin 9))).bind fun u' => PMF.pure (f 5 u, f 6 u') := by
    simp only [key, boxInt, PMF.monad_map_eq_map]
    show ((PMF.map _ _).bind fun a => (PMF.map _ _).bind fun b => PMF.pure (a, b)) = _
    simp only [PMF.bind_map]; rfl
  have hc : (#{ω : Draw Ix | E (keyOf ω)} : ℝ≥0∞) =
      ∑ u : Vec 5 (Fin 9), ∑ u' : Vec 6 (Fin 9), if E (f 5 u, f 6 u') then 1 else 0 := by
    rw [card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv split _ _ fun ω => by simp only [keyOf, split, f]; split_ifs <;> simp_all
  have hN : (Fintype.card (Draw Ix) : ℝ≥0∞) = Fintype.card (Vec 5 (Fin 9)) * Fintype.card (Vec 6 (Fin 9)) := by
    rw [Fintype.card_congr split, Fintype.card_prod]; push_cast; rfl
  rw [chance, h1, hc, hN]
  simp only [PMF.toOuterMeasure_bind_apply, tsum_fintype, PMF.toOuterMeasure_pure_apply, unif,
    PMF.uniformOfFintype_apply, Set.mem_ofPred_eq, ← mul_sum]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]

def heavy (a : Ix) : ℝ := if (a.1 : ℕ) < 5 then 1 else 36
def back (k : Fin 256) (a : Ix) : Ix := (a.1, k - a.2)
def side (k : Fin 256) (a : Ix) : ℝ := (if a.2 ≤ k then 1 else -1) * if a.2 = 0 then 1 else -1
theorem times_conj (y : Fin 256 → ℤ) (k : Fin 256) :
    polyMul y (polyConj y) k = ∑ i, ((if i ≤ k then 1 else -1) * if i = 0 then 1 else -1) * (y (k - i) * y (0 - i)) :=
  sum_congr rfl fun i _ => by
    rw [polyConj, zero_sub]
    by_cases z : i = 0
    · subst z; simp
    · simp only [if_neg z]; split_ifs <;> ring
theorem part_one (ω : Draw Ix) (j : Fin 5) (i : Fin 256) : ((part (keyOf ω).1 j i : ℤ) : ℝ) = co (Fin.castAdd 6 j, i) ω := by
  simp only [part, keyOf, flat_one, co]; push_cast; ring
theorem part_two (ω : Draw Ix) (j : Fin 6) (i : Fin 256) : ((part (keyOf ω).2 j i : ℤ) : ℝ) = co (Fin.natAdd 5 j, i) ω := by
  simp only [part, keyOf, flat_two, co]; push_cast; ring
theorem paired_eq (ω : Draw Ix) (k : Fin 256) :
    ((correlation 1 36 (keyOf ω) (keyOf ω) k : ℤ) : ℝ) =
      ∑ a : Ix, heavy a * side k a * (co (back k a) ω * co (back 0 a) ω) := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Fin.sum_univ_add (a := 5) (b := 6) _).symm
  simp only [correlation, times_conj, Int.cast_add, Int.cast_mul, Int.cast_sum, part_one, part_two]
  rw [mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> rw [mul_sum] <;> refine sum_congr rfl fun i _ => ?_ <;>
    simp only [heavy, side, back, Fin.val_castAdd, Fin.val_natAdd, j.isLt, if_true] <;> split_ifs <;> push_cast <;>
    first | omega | ring
end Graupel.Proof.Sign.Stock

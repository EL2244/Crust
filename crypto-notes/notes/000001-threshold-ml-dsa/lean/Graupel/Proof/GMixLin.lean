import Common.Laws
import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function
open Graupel (Site)
set_option synthInstance.maxSize 2048

theorem spread_add (t u : ArrayPair) : golayStage (t + u) = golayStage t + golayStage u := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
    simp only [golayStage, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib] <;>
    exact sum_congr rfl fun z _ => by ring
theorem fold_add (m n : ArrayPair) (k : Fin 9) : butterfly (m + n) k = butterfly m k + butterfly n k := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
    simp only [butterfly, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
theorem folds_add (l : List (Fin 9)) (m n : ArrayPair) : l.foldl butterfly (m + n) = l.foldl butterfly m + l.foldl butterfly n := by
  induction l generalizing m n with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons, fold_add, ih]
def half (t : ArrayPair) : ArrayPair := (List.finRange 9).foldl butterfly (golayStage t)
theorem half_add (t u : ArrayPair) : half (t + u) = half t + half u := by simp only [half, spread_add, folds_add]
theorem mixed_eq (t : Fin 4 → Spot → ℤ) : mix t = ![(half (t 0, t 1)).1 + (half (t 2, t 3)).1,
    (half (t 0, t 1)).2 + (half (t 2, t 3)).2, (half (t 0, t 1)).1 - (half (t 2, t 3)).1,
    (half (t 0, t 1)).2 - (half (t 2, t 3)).2] := rfl
theorem mixed_add (t u : Fin 4 → Spot → ℤ) : mix (t + u) = mix t + mix u := by
  have a := half_add (t 0, t 1) (u 0, u 1)
  have b := half_add (t 2, t 3) (u 2, u 3)
  simp only [Prod.mk_add_mk] at a b
  simp only [mixed_eq, Pi.add_apply, a, b, Prod.fst_add, Prod.snd_add]
  generalize half (t 0, t 1) = m, half (t 2, t 3) = m', half (u 0, u 1) = n, half (u 2, u 3) = n'
  funext w
  fin_cases w <;> simp <;> abel
def point (x : Fin 4 × Spot) : Fin 4 → Spot → ℤ := fun w s => if (w, s) = x then 1 else 0
theorem mixed_sum (t : Fin 4 → Spot → ℤ) (w : Fin 4) (s : Spot) : mix t w s = ∑ x, mix (point x) w s * t x.1 x.2 := by
  let f := AddMonoidHom.mk' mix mixed_add
  have e : t = ∑ x : Fin 4 × Spot, t x.1 x.2 • point x := by
    funext w s
    simp only [Finset.sum_apply, Pi.smul_apply, point, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  calc mix t w s = f (∑ x : Fin 4 × Spot, t x.1 x.2 • point x) w s := by rw [← e]; rfl
    _ = _ := by
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun x _ => mul_comm _ _

def inner (m n : ArrayPair) : ℤ := ∑ s, (m.1 s * n.1 s + m.2 s * n.2 s)
theorem turn_inj (k : Fin 9) : Injective (partner k) := by
  rintro ⟨q, a⟩ ⟨q', a'⟩ h
  have := q.2; have := q'.2; have := a.2; have := a'.2
  fin_cases k <;> simp [partner, rotate, Fin.ext_iff] at h ⊢ <;> omega
theorem inner_fold (m n : ArrayPair) (k : Fin 9) : inner (butterfly m k) (butterfly n k) = 2 * inner m n := by
  have e := (Finite.injective_iff_bijective.1 (turn_inj k)).sum_comp fun s => m.2 s * n.2 s
  rw [inner, inner, sum_add_distrib (f := fun s => m.1 s * n.1 s), ← e, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun s _ => by simp only [butterfly]; ring
theorem inner_folds (l : List (Fin 9)) (m n : ArrayPair) :
    inner (l.foldl butterfly m) (l.foldl butterfly n) = 2 ^ l.length * inner m n := by
  induction l generalizing m n with
  | nil => simp
  | cons k l ih => simp only [List.foldl_cons, ih, inner_fold, List.length_cons]; ring
theorem cycle_add (y z : Fin 10) (s : Spot) : shiftRow (y + z) s = shiftRow z (shiftRow y s) :=
  Prod.ext (Fin.ext (by simp only [shiftRow, Fin.val_add]; omega)) rfl
theorem cycle_zero (s : Spot) : shiftRow 0 s = s := Prod.ext (Fin.ext (by simp only [shiftRow, Fin.val_zero]; omega)) rfl
theorem cycle_bij (z : Fin 10) : Bijective (shiftRow z) := Finite.injective_iff_bijective.1 fun s s' h => by
  have := congrArg (shiftRow (-z)) h
  rwa [← cycle_add, ← cycle_add, add_neg_cancel, cycle_zero, cycle_zero] at this
theorem shifts (K : Fin 10 → Fin 10 → ℤ) (c : ℤ) (h : ∀ d, ∑ z, K z (z + d) = if d = 0 then c else 0) (u v : Spot → ℤ) :
    ∑ s, ∑ z, ∑ y, K z y * (u (shiftRow z s) * v (shiftRow y s)) = c * ∑ s, u s * v s := by
  calc _ = ∑ z, ∑ d, K z (z + d) * ∑ s, u s * v (shiftRow d s) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm, ← Equiv.sum_comp (Equiv.addLeft z)]
        refine sum_congr rfl fun d _ => ?_
        rw [← mul_sum, ← (cycle_bij z).sum_comp fun s => u s * v (shiftRow d s)]
        simp only [Equiv.coe_addLeft, cycle_add]
    _ = _ := by
        rw [sum_comm]
        simp only [← sum_mul, h, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, cycle_zero]
theorem inner_spread (t u : ArrayPair) : inner (golayStage t) (golayStage u) = 20 * inner t u := by
  have a := shifts (fun z y => golay0 z * golay0 y + golay1 (-z) * golay1 (-y)) 20 (by decide +kernel) t.1 u.1
  have b := shifts (fun z y => golay0 z * golay1 y - golay1 (-z) * golay0 (-y)) 0 (by decide +kernel) t.1 u.2
  have c := shifts (fun z y => golay1 z * golay0 y - golay0 (-z) * golay1 (-y)) 0 (by decide +kernel) t.2 u.1
  have d := shifts (fun z y => golay1 z * golay1 y + golay0 (-z) * golay0 (-y)) 20 (by decide +kernel) t.2 u.2
  rw [zero_mul] at b c
  rw [inner, inner, sum_add_distrib (f := fun s => t.1 s * u.1 s), mul_add, ← a, ← d, ← add_zero (_ + _), ← b,
    ← add_zero (_ + _ + _), ← c]
  simp only [← sum_add_distrib, golayStage, sum_mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
theorem inner_half (t u : ArrayPair) : inner (half t) (half u) = 10240 * inner t u := by
  simp only [half, inner_folds, inner_spread, List.length_finRange]; ring
theorem inner_mixed (t u : Fin 4 → Spot → ℤ) :
    ∑ x : Fin 4 × Spot, mix t x.1 x.2 * mix u x.1 x.2 = 20480 * ∑ x : Fin 4 × Spot, t x.1 x.2 * u x.1 x.2 := by
  have a := inner_half (t 0, t 1) (u 0, u 1)
  have b := inner_half (t 2, t 3) (u 2, u 3)
  simp only [mixed_eq]
  generalize half (t 0, t 1) = m, half (t 2, t 3) = m', half (u 0, u 1) = n, half (u 2, u 3) = n' at a b ⊢
  simp only [inner, sum_add_distrib] at a b
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.sub_apply, add_mul, mul_add,
    sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith
end Graupel.Proof.Plan

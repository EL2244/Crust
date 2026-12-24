import Moulin.Model.Window.Claims

open scoped ENNReal BigOperators Classical

namespace Moulin.Proof.Window
open Shared.Mldsa.WhiteoutG (unif)
open Shared.Mldsa.Rime (piP)

theorem piP_map_unif {X α : Type} [Fintype X] [Nonempty X] {n : ℕ} (g : Fin n → X → α) :
    piP (fun i => (unif X).map (g i)) = (unif (Fin n → X)).map (fun u i => g i (u i)) := by
  ext x
  change ∏ i, ((unif X).map (g i)) (x i) = _
  simp only [PMF.map_apply, unif, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Fintype.prod_sum (fun i u => if x i = g i u then (Fintype.card X : ℝ≥0∞)⁻¹ else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_ite_zero]
  by_cases h : ∀ i, x i = g i (u i)
  · have h' : x = fun i => g i (u i) := funext h
    simp only [Finset.mem_univ, implies_true, if_true, h']
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
  · have h' : x ≠ fun i => g i (u i) := fun e => h fun i => congrFun e i
    simp only [Finset.mem_univ, forall_true_left, h, if_false, h']

theorem unif_bind_map {A B α : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → α) :
    (unif A).bind (fun a => (unif B).map (f a)) = (unif (A × B)).map (fun p => f p.1 p.2) := by
  ext x
  simp only [PMF.bind_apply, PMF.map_apply, unif, PMF.uniformOfFintype_apply, tsum_fintype,
    Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hA : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  split_ifs
  · rw [ENNReal.mul_inv (Or.inl hA) (Or.inl (ENNReal.natCast_ne_top _))]
  · simp

abbrev Coins := (Fin 11 → Fin (2 ^ 46)) × (Fin (2 ^ 46) × (Fin 4 → Fin (2 ^ 31)))

variable {τ : Ty} (P : Par τ)

def Par.digOf (u : Fin 11 → Fin (2 ^ 46)) (i : Fin 11) : ℤ := if (u i).val < P.cdig i then 1 else 0
def Par.topOf (v : Fin (2 ^ 46)) : ℤ :=
  (if v.val < P.ctop.1 then 1 else 0) + (if v.val < P.ctop.2 then 1 else 0)
def nOf (w : Fin 4 → Fin (2 ^ 31)) : ℤ := ∑ a, ((w a).val : ℤ)
def Par.eOf (u : Fin 11 → Fin (2 ^ 46)) (v : Fin (2 ^ 46)) : ℤ :=
  ∑ i, (2 : ℤ) ^ i.val * P.digOf u i + 2 ^ 11 * P.topOf v
def Par.y0Of (ω : Coins) : ℤ := 2 ^ 31 * P.eOf ω.1 ω.2.1 + nOf ω.2.2

theorem y0law_eq : P.y0law = (unif Coins).map P.y0Of := by
  have h1 := piP_map_unif (X := Fin (2 ^ 46)) (n := 11) (α := ℤ)
    (fun i u => if u.val < P.cdig i then (1 : ℤ) else 0)
  have h2 := piP_map_unif (X := Fin (2 ^ 31)) (n := 4) (α := ℤ) (fun _ n => (n.val : ℤ))
  unfold Par.y0law bit46
  rw [h1, h2, PMF.bind_map]
  simp only [Function.comp_def, PMF.bind_map, PMF.map_comp]
  rw [show (fun a : Fin 11 → Fin (2 ^ 46) => (unif (Fin (2 ^ 46))).bind fun a_1 =>
      (unif (Fin 4 → Fin (2 ^ 31))).map _) = _ from funext fun a => unif_bind_map _]
  rw [unif_bind_map]
  rfl

theorem gate_eq (l : ZMod τ.Pm) (Y : ℤ) :
    P.gate l Y = ((Finset.univ.filter fun ω : Coins =>
      P.Adm l ((Y + P.y0Of ω : ℤ) : ZMod τ.Pm)).card : ℝ) / Fintype.card Coins := by
  unfold Par.gate
  rw [y0law_eq, PMF.toOuterMeasure_map_apply, unif, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [Fintype.card_subtype]
  simp only [Set.mem_preimage, Set.mem_setOf_eq]

end Moulin.Proof.Window

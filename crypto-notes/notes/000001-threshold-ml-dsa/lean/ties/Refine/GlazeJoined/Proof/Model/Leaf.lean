import Refine.GlazeJoined.Proof.Model.Values
/-! # The values in a leaf are the model's -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset Matrix
open _root_.Glaze.Game.Joined (Kind lineOf pointAt Values)
open Glaze (F)
open Glaze.Argument (eval lagrange part)

theorem flat_three {m n k : ℕ} (x : Fin m → Fin n → Fin k → F) :
    (List.ofFn fun i => flat (x i)).flatten = flat fun (a : Fin (m * n)) => x a.divNat a.modNat := by
  rw [flat, List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [Function.comp, flat]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  have := j.isLt
  congr 2 <;> refine Fin.ext ?_
  · simp only [Fin.coe_divNat]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]
  · simp only [Fin.coe_modNat]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem combined_eq {κ : Kind} {v} {V : Values κ} (h : Columns κ v V.1) (x : F) (i : Fin 5) (k : Fin κ.layers) :
    combined (sizes κ) v (List.ofFn fun i => flat (V.2 i)).flatten x i k = (lineOf k (V.1 i) (V.2 i k)).eval x := by
  have f := sized κ
  have hk := k.isLt
  rw [lineOf, through_eval, Fin.sum_univ_eq_sum_range (fun t => (if t < κ.width then V.1 i (Fin.ofNat _ (κ.width * k + t))
    else V.2 i k (Fin.ofNat _ (t - κ.width))) * lagrange κ.span t x) κ.span, sum_range_add, combined, f.across, f.span, f.positions, f.layers]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) (sum_congr rfl fun t ht => ?_)
  · have := mem_range.1 hc
    have e : (Fin.ofNat κ.cols (κ.width * k + c)).val = k * κ.width + c := by
      rw [mul_comm]; exact Nat.mod_eq_of_lt (show _ < κ.layers * κ.width by nlinarith)
    rw [if_pos this, h, e]
    split_ifs <;> ring
  · have := mem_range.1 ht
    have b : i.val * κ.layers + k.val < 5 * κ.layers := by have := i.isLt; nlinarith
    rw [if_neg (by omega), Nat.add_sub_cancel_left, flat_three, mul_comm,
      show (i.val * κ.layers + k.val) * 21 + t = (⟨_, b⟩ : Fin (5 * κ.layers)).val * 21 + (⟨t, this⟩ : Fin 21).val from rfl, flat_getD]
    have e1 : (⟨_, b⟩ : Fin (5 * κ.layers)).divNat = i := Fin.ext (by
      simp only [Fin.coe_divNat]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add])
    have e2 : (⟨_, b⟩ : Fin (5 * κ.layers)).modNat = k := Fin.ext (by
      simp only [Fin.coe_modNat]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk])
    rw [e1, e2, show Fin.ofNat 21 t = ⟨t, this⟩ from Fin.ext (Nat.mod_eq_of_lt this)]
def solveAt (n : ℕ) (e : List F) (b : ℕ → F) : List F :=
  let powers : Matrix (Fin n) (Fin n) F := fun i j => e.getD i 0 ^ (17 + j.val)
  List.ofFn (powers⁻¹.mulVec fun i => b i)
theorem solve_eq (E : Fin 5 → F) (b : ℕ → F) :
    solveAt 5 (List.ofFn E) b = List.ofFn ((Matrix.of fun i (j : Fin 5) => E i ^ (17 + j.val))⁻¹ *ᵥ fun i => b i) := by
  simp only [solveAt, ofFn_getD]; rfl

theorem leaves' : Leaves := by
  intro κ γ t e v V p top h y
  refine ⟨rfl, ?_⟩
  have f := sized κ
  have lines : ((List.range (sizes κ).layers).flatMap fun k => part (flat top) (17 * k) 17 ++ solveAt (sizes κ).points (List.ofFn e) fun i =>
        combined (sizes κ) v (List.ofFn fun i => flat (V.2 i)).flatten (point p) i k - eval (part (flat top) (17 * k) 17) ((List.ofFn e).getD i 0)) = flat y.1 := by
    rw [f.layers, f.points, flat.eq_1 y.1, List.flatMap_def, ← List.map_coe_finRange_eq_range, List.map_map,
      List.ofFn_eq_map (f := fun i => List.ofFn (y.1 i))]
    refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
    rw [Function.comp, mul_comm, flat_part, solve_eq]
    simp only [combined_eq h, ofFn_getD, eval_ofFn, mul_comm (top k _)]
    refine List.ext_getElem (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]) fun r h1 h2 => ?_
    rw [List.length_ofFn] at h2
    rw [List.getElem_ofFn, List.getElem_append]
    simp only [List.length_ofFn, List.getElem_ofFn, y, Glaze.Game.Joined.leafValues]
    split_ifs with c
    · rfl
    · exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt (show r - 17 < 5 by omega)).symm)
  unfold solveAt at lines
  unfold leafValues
  simp only [] at lines ⊢
  rw [lines]
  rw [f.tests, f.span, f.lines, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map (f := y.2)]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  rw [Function.comp, flat_part, ← poly_eval, ofFn_getD, sum_range, flat_eq, flat_eq]
  simp only [ofFn_getD]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have d (a : Fin κ.layers) (b : Fin 22) : (finProdFinEquiv (a, b)).divNat = a ∧ (finProdFinEquiv (a, b)).modNat = b :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [d]
  rfl

end Refine.GlazeJoined.Model

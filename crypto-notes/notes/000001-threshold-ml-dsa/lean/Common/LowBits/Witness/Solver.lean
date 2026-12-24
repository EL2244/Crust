import Common.LowBits.Statement
/-! # The demand on a solver has content

Two rows with the challenge 1 pin any integer point, so each solver must return it, and no constant function is a solver. -/
noncomputable section
namespace Common.LowBits.Witness
open Classical Finset

/-- The rows `|x + B - y| ≤ B` and `|x - B - y| ≤ B`. -/
def pinch (x : Vec 6 ℤ) : List Row := [⟨Pi.single 0 1, fun k => x k + 261691⟩, ⟨Pi.single 0 1, fun k => x k - 261691⟩]
def Demands : Prop := ∀ (S : Solver) x, S.solve (pinch x) = x

theorem scale_unit (y : Vec 6 ℝ) (k : Fin (6 * 256)) : scale (Pi.single 0 1 : Fin 256 → ℤ) y k = y k := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have h1 : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  have h2 : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
  simp only [scale, ringMul, h1, h2]
  rw [sum_eq_single j (fun e _ ne => by simp [Pi.single_eq_of_ne (sub_ne_zero.2 ne.symm)]) (by simp)]
  simp

theorem demands : Demands := fun S x => by
  refine S.finds _ x (fun r hr => ?_) fun y => ⟨fun h => funext fun k => ?_, fun e r hr k => ?_⟩
  · have one : ∑ i : Fin 256, (Pi.single 0 1 : Fin 256 → ℤ) i ^ 2 ≤ 49 := by
      rw [sum_eq_single 0 (fun e _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
      simp
    simp only [pinch, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact one
  · have a := abs_le.1 (h _ (List.mem_cons_self ..) k)
    have b := abs_le.1 (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) k)
    simp only [scale_unit] at a b
    push_cast at a b
    linarith [a.2, b.1]
  · simp only [pinch, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [scale_unit, e]
end Common.LowBits.Witness

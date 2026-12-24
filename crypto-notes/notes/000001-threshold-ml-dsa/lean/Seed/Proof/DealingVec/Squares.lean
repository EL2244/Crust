import Seed.Proof.DealingVec.Extract
/-! # Moving the extracted sharings by a one-to-one map of the draws

For each l take weights c^l on the honest dealers whose Vandermonde sums are the unit vector at l. Adding the sum over l
of c^l_j u_l to dealer j's polynomial adds u_l to the l-th extracted sharing. If each u_l vanishes on W, the points at W
stay. For squares, A_i loses 2x λ_W and ζ_i gains A_i^2 - A_i'^2. -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

theorem share_le_of_map {α : Type} [Fintype α] (Φ : α → α) {P Q : α → Prop} (hΦ : Set.InjOn Φ {z | P z})
    (h : ∀ z, P z → Q (Φ z)) : share P ≤ share Q := by
  unfold share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card_of_injOn Φ (fun z hz => mem_coe.2 (mem_filter.2 ⟨mem_univ _, h z (mem_filter.1 hz).2⟩))
    fun z hz w hw e => hΦ (mem_filter.1 hz).2 (mem_filter.1 hw).2 e

variable {f : ℕ} {D cor W : Finset F} (hm : #D - f ≤ #(D \ cor))

/-- The honest dealers' weights whose Vandermonde sums are the unit vector at i. -/
def unitWeights (i : Fin (#D - f)) : D → F :=
  (honestSum_surjective (F := F) (D := D) (cor := cor) hm (Pi.single i 1)).choose

theorem unitWeights_spec (i l : Fin (#D - f)) :
    (∑ j : D, if (j : F) ∈ cor then 0 else (j : F) ^ l.val * unitWeights hm i j) = if l = i then 1 else 0 := by
  have := congrFun (honestSum_surjective (F := F) (D := D) (cor := cor) hm (Pi.single i 1)).choose_spec l
  simp only [honestSum, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact this.trans (by rw [Pi.single_apply])

/-- Dealer j's part of the gains u. -/
def spread (u : Fin (#D - f) → F[X]) (j : D) : F[X] := ∑ i, C (unitWeights hm i j) * u i

theorem spread_natDegree {u : Fin (#D - f) → F[X]} {d : ℕ} (h : ∀ l, (u l).natDegree ≤ d) (j : D) :
    (spread hm u j).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans (h l)

theorem spread_eval {u : Fin (#D - f) → F[X]} {w : F} (h : ∀ l, (u l).eval w = 0) (j : D) :
    (spread hm u j).eval w = 0 := by
  simp [spread, eval_finsetSum, h]

theorem sum_spread (u : Fin (#D - f) → F[X]) (P Q : D → F[X]) (l : Fin (#D - f)) :
    (∑ j : D, C ((j : F) ^ l.val) * if (j : F) ∈ cor then P j else Q j + spread hm u j) =
      (∑ j : D, C ((j : F) ^ l.val) * if (j : F) ∈ cor then P j else Q j) + u l := by
  have h : ∀ i, (∑ j : D, if (j : F) ∈ cor then 0 else C ((j : F) ^ l.val) * (C (unitWeights hm i j) * u i)) =
      if l = i then u i else 0 := fun i => by
    calc _ = C (∑ j : D, if (j : F) ∈ cor then 0 else (j : F) ^ l.val * unitWeights hm i j) * u i := by
          rw [map_sum, Finset.sum_mul]
          refine sum_congr rfl fun j _ => ?_
          split_ifs
          · simp
          · rw [map_mul, mul_assoc]
      _ = _ := by rw [unitWeights_spec]; split_ifs <;> simp
  have h2 : u l = ∑ j : D, if (j : F) ∈ cor then 0 else C ((j : F) ^ l.val) * spread hm u j := by
    calc u l = ∑ i, if l = i then u i else 0 := by simp
      _ = ∑ j : D, ∑ i, if (j : F) ∈ cor then 0 else C ((j : F) ^ l.val) * (C (unitWeights hm i j) * u i) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => (h i).symm
      _ = _ := sum_congr rfl fun j _ => by
          split_ifs
          · simp
          · rw [spread, Finset.mul_sum]
  rw [h2, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

/-- The map of the draws that adds the gains uA and uZ to the extracted sharings. -/
def move (uA uZ : Fin (#D - f) → F[X]) (z : SqDraws F f D) : SqDraws F f D := fun j =>
  (((z j).1.1 + (spread hm uA j).eval 0, (z j).1.2 + tailCoeffs f (spread hm uA j)),
    (z j).2 + tailCoeffs (2 * f) (spread hm uZ j))

theorem poly_add {d : ℕ} (c c' : F) (r r' : Fin d → F) : poly (c + c') (r + r') = poly c r + poly c' r' := by
  simp only [poly, map_add, Pi.add_apply, add_mul, sum_add_distrib]; ring

variable {uA uZ : Fin (#D - f) → F[X]}
theorem move_A (hA : ∀ l, (uA l).natDegree ≤ f) (z : SqDraws F f D) (j : D) :
    poly (move hm uA uZ z j).1.1 (move hm uA uZ z j).1.2 = poly (z j).1.1 (z j).1.2 + spread hm uA j := by
  rw [move, poly_add, poly_tail (spread_natDegree hm hA j)]

theorem move_Z (hZ : ∀ l, (uZ l).natDegree ≤ 2 * f) (hZ0 : ∀ l, (uZ l).eval 0 = 0) (z : SqDraws F f D) (j : D) :
    poly 0 (move hm uA uZ z j).2 = poly 0 (z j).2 + spread hm uZ j := by
  have := poly_tail (spread_natDegree hm hZ j)
  rw [spread_eval hm hZ0] at this
  rw [move, ← this, ← poly_add, add_zero, tail_poly]

theorem move_all (hA : ∀ l, (uA l).natDegree ≤ f ∧ ∀ w ∈ W, (uA l).eval w = 0)
    (hZ : ∀ l, (uZ l).natDegree ≤ 2 * f ∧ (uZ l).eval 0 = 0 ∧ ∀ w ∈ W, (uZ l).eval w = 0) (Ac Zc : Rushing F D)
    (z : SqDraws F f D) : seen W (move hm uA uZ z) = seen W z ∧
      outA cor W Ac (move hm uA uZ z) = outA cor W Ac z + uA ∧ outZ cor W Zc (move hm uA uZ z) = outZ cor W Zc z + uZ := by
  have a := move_A hm (uZ := uZ) (fun l => (hA l).1) z
  have b := move_Z hm (uA := uA) (fun l => (hZ l).1) (fun l => (hZ l).2.1) z
  have s : seen W (move hm uA uZ z) = seen W z := by
    funext j w
    unfold seen
    split_ifs with hw
    · rw [a, b, eval_add, eval_add, spread_eval hm fun l => (hA l).2 w hw, spread_eval hm fun l => (hZ l).2.2 w hw,
        add_zero, add_zero]
    · rfl
  refine ⟨s, funext fun l => ?_, funext fun l => ?_⟩
  · simp only [outA, s, a, Pi.add_apply]
    exact sum_spread hm uA (fun j => Ac (seen W z) j) _ l
  · simp only [outZ, s, b, Pi.add_apply]
    exact sum_spread hm uZ (fun j => Zc (seen W z) j) _ l

theorem move_injective : Function.Injective (move hm uA uZ) := fun z w h => funext fun j => by
  have e := congrFun h j
  simp only [move, Prod.mk.injEq, add_left_inj] at e
  exact Prod.ext (Prod.ext e.1.1 e.1.2) e.2

theorem extractedUniform : ExtractedUniform (F := F) := by
  intro f D cor W Ac Zc uA uZ hcor hcard hA hZ E
  have hm : #D - f ≤ #(D \ cor) := by rw [card_sdiff_of_subset hcor]; omega
  rw [← share_comp _ (move_injective hm (uA := uA) (uZ := uZ))
    fun z => E (seen W z) (outA cor W Ac z) (outZ cor W Zc z)]
  refine congrArg share (funext fun z => ?_)
  obtain ⟨h1, h2, h3⟩ := move_all hm hA hZ Ac Zc z
  rw [h1, h2, h3]

theorem outA_natDegree {Ac : Rushing F D} (hAc : ∀ t j, (Ac t j).natDegree ≤ f) (z : SqDraws F f D)
    (l : Fin (#D - f)) : (outA cor W Ac z l).natDegree ≤ f := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans ?_
  split_ifs
  · exact hAc _ _
  · exact poly_natDegree _ _

include hm in
/-- One direction of the claim on squares. -/
theorem squares_le (hW : #W ≤ f) (h0 : (0 : F) ∉ W) {Ac : Rushing F D} (Zc : Rushing F D)
    (hAc : ∀ t j, (Ac t j).natDegree ≤ f) (i : Fin (#D - f)) (x y : F) (hy : y = -x)
    (E : (D → F → F × F) → (Fin (#D - f) → F[X]) → (Fin (#D - f) → F[X]) → Prop) :
    share (fun z : SqDraws F f D => E (seen W z) (outA cor W Ac z ^ 2 + outZ cor W Zc z)
        (Function.update (outA cor W Ac z) i 0) ∧ (outA cor W Ac z i).eval 0 = x) ≤
      share (fun z : SqDraws F f D => E (seen W z) (outA cor W Ac z ^ 2 + outZ cor W Zc z)
        (Function.update (outA cor W Ac z) i 0) ∧ (outA cor W Ac z i).eval 0 = y) := by
  let g : F[X] := C (-2 * x) * lam W
  have hg : g.natDegree ≤ f := (natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW)
  let uA : Fin (#D - f) → F[X] := Pi.single i g
  let uZ (A : F[X]) : Fin (#D - f) → F[X] := Pi.single i (A ^ 2 - (A + g) ^ 2)
  have hA : ∀ l, (uA l).natDegree ≤ f ∧ ∀ w ∈ W, (uA l).eval w = 0 := fun l => by
    simp only [uA, Pi.single_apply]
    split_ifs
    · exact ⟨hg, fun w hw => by simp [g, lam_eval_mem h0 hw]⟩
    · simp
  have hZ : ∀ A : F[X], A.natDegree ≤ f → A.eval 0 = x →
      ∀ l, (uZ A l).natDegree ≤ 2 * f ∧ (uZ A l).eval 0 = 0 ∧ ∀ w ∈ W, (uZ A l).eval w = 0 := fun A hd h l => by
    simp only [uZ, Pi.single_apply]
    split_ifs
    · have h2 : (A + g).natDegree ≤ f := (natDegree_add_le _ _).trans (max_le hd hg)
      refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by omega))
        (natDegree_pow_le.trans (by omega))), ?_, fun w hw => by simp [g, lam_eval_mem h0 hw]⟩
      simp only [g, eval_sub, eval_pow, eval_add, eval_mul, eval_C, lam_eval_zero, h]; ring
    · simp
  have all := fun (z : SqDraws F f D) (h : (outA cor W Ac z i).eval 0 = x) =>
    move_all hm hA (hZ _ (outA_natDegree hAc z i) h) Ac Zc z
  refine share_le_of_map (fun z => move hm uA (uZ (outA cor W Ac z i)) z) (fun z hz w hw e => ?_) fun z hz => ?_
  · have e2 : outA cor W Ac z + uA = outA cor W Ac w + uA := by
      rw [← (all z hz.2).2.1, ← (all w hw.2).2.1]; exact congrArg _ e
    have e3 : move hm uA (uZ (outA cor W Ac z i)) z = move hm uA (uZ (outA cor W Ac w i)) w := e
    rw [add_right_cancel e2] at e3
    exact move_injective hm e3
  · obtain ⟨h1, h2, h3⟩ := all z hz.2
    have o : (outA cor W Ac z + uA) ^ 2 + (outZ cor W Zc z + uZ (outA cor W Ac z i)) =
        outA cor W Ac z ^ 2 + outZ cor W Zc z := funext fun l => by
      simp only [uA, uZ, Pi.add_apply, Pi.pow_apply, Pi.single_apply]
      split_ifs with hl
      · subst hl; ring
      · ring
    have r : Function.update (outA cor W Ac z + uA) i 0 = Function.update (outA cor W Ac z) i 0 := funext fun l => by
      by_cases hl : l = i
      · subst hl; simp
      · simp [uA, hl]
    rw [h1, h2, h3, o, r]
    refine ⟨hz.1, ?_⟩
    simp only [uA, g, Pi.add_apply, Pi.single_eq_same, eval_add, eval_mul, eval_C, lam_eval_zero, hz.2, hy]; ring

theorem squaresExtracted : SquaresExtracted (F := F) := by
  intro f D cor W Ac Zc i x hcor hcard hW h0 hAc E
  have hm : #D - f ≤ #(D \ cor) := by rw [card_sdiff_of_subset hcor]; omega
  exact le_antisymm (squares_le hm hW h0 Zc hAc i x (-x) rfl E) (squares_le hm hW h0 Zc hAc i (-x) x (neg_neg x).symm E)

theorem vecClaim : VecClaim (F := F) := ⟨extractionVec, extractedUniform, squaresExtracted⟩
end Seed.Dealing

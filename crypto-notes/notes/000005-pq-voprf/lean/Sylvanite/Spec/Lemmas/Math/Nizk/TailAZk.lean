import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkNullMore
import Sylvanite.Spec.Lemmas.Math.Nizk.TailBZkLemmas
/-!
Towards zero knowledge of `TailA`: the chance of challenges that are not `Good`, the law of the view under `Good`
ones, and bounds on guessing a leaf.
-/
open Polynomial Finset ENNReal
namespace Sylvanite.Nizk
open TailA ZkA TailBZk Privacy
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Fintype F] [Fintype K] [Fintype X] [Nonempty X] [Inhabited X] {m k l η e nz g : ℕ}
  {T : TailA F K St X m k l η e nz}

namespace ZkA

theorem rare (wf : T.Wf g) {δr : ℝ≥0∞} (hfail : Pr (U X) (fun x => T.decr x = none) ≤ δr)
    (st : St) : Pr (U (Fin (T.μ + 3) → X)) (fun xs => ¬ Good T st (List.ofFn xs)) ≤
      T.μ * (δr + 2 / Fintype.card K) + (2 * T.μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞) := by
  have one : Pr (U X) (fun x => ¬ ((T.decr x).getD 0 ≠ 0 ∧ (T.decr x).getD 0 ≠ 1))
      ≤ δr + 2 / Fintype.card K := by
    refine (Pr_mono' _ (F := fun x => T.decr x = none ∨ ∃ c, T.decr x = some c ∧ (c = 0 ∨ c = 1))
      fun x hx => ?_).trans ((Pr_or _ _ _).trans (add_le_add hfail
        ((wf.ur.pr_le _).trans ((Pr_or _ _ _).trans ?_))))
    · cases h : T.decr x with
      | none => exact .inl rfl
      | some c => exact .inr ⟨c, rfl, by rw [h, Option.getD_some] at hx; tauto⟩
    · rw [Pr_U_eq, Pr_U_eq, ← two_mul, div_eq_mul_inv]
  let R : (Fin (T.μ + 3) → X) → Prop := fun xs => ∀ r ∈ T.chalr (List.ofFn xs), r ≠ 0 ∧ r ≠ 1
  refine (Pr_mono' _ (F := fun xs => (∃ j ∈ (univ : Finset (Fin T.μ)),
      ¬ ((T.decr (xs ⟨3 + j, by omega⟩)).getD 0 ≠ 0 ∧ (T.decr (xs ⟨3 + j, by omega⟩)).getD 0 ≠ 1))
      ∨ (R xs ∧ ¬ Good T st (List.ofFn xs))) fun xs hx => ?_).trans
    ((Pr_or _ _ _).trans (add_le_add ?_ ?_))
  · by_cases h : R xs
    · exact .inr ⟨h, hx⟩
    · left
      simp only [R, not_forall] at h
      obtain ⟨r, hr, h⟩ := h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      refine ⟨⟨j, by simpa [chalr] using hj⟩, mem_univ _, ?_⟩
      simpa only [chalr, List.getElem_map, List.getElem_drop, List.getElem_ofFn] using h
  · refine (Pr_exists_mem_le_card _ _ _ fun j _ => ?_).trans (by simp; rfl)
    exact (Pr_U_coord _ fun x => ¬ ((T.decr x).getD 0 ≠ 0 ∧ (T.decr x).getD 0 ≠ 1)).trans_le one
  · refine Pr_U_pi_le ⟨2, by omega⟩ fun xs => ?_
    have e1 : ∀ x, T.chalr (List.ofFn (Function.update xs ⟨2, by omega⟩ x))
        = T.chalr (List.ofFn xs) := fun x => by
      refine List.ext_getElem (by simp [chalr]) fun j _ _ => ?_
      simp only [chalr, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
    have e2 : ∀ x, (List.ofFn (Function.update xs ⟨2, by omega⟩ x)).getD 1 default
        = xs ⟨1, by omega⟩ := fun x => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
        Function.update_of_ne (by simp [Fin.ext_iff])]
    have e3 : ∀ x, T.chalγ (List.ofFn (Function.update xs ⟨2, by omega⟩ x))
        = (T.decγ x).getD 0 := fun x => by
      rw [chalγ, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Function.update_self]
    simp only [R, Good, e1, e2, e3]
    by_cases hR : ∀ r ∈ T.chalr (List.ofFn xs), r ≠ 0 ∧ r ≠ 1
    swap
    · rw [Pr_eq_zero _ fun x h => hR h.1]; exact zero_le
    have hl : (T.chalr (List.ofFn xs)).length = T.μ := by simp [chalr]
    refine le_trans (Pr_mono' _ fun x hx => ?_) ((wf.uγ.pr_le _).trans
      (Pr_rank wf.mu_pos wf.cols hl hR fun r i c =>
        algebraMap F K (T.front.A st (xs ⟨1, by omega⟩) r i c)))
    have hx := not_not.1 fun h => hx.2 ⟨hR, h⟩
    cases h : T.decγ x with
    | some γ => exact ⟨γ, rfl, by rw [h] at hx; exact hx⟩
    | none =>
      rw [h, Option.getD_none, show T.formA st (xs ⟨1, by omega⟩) 0 = 0 by
        funext i c; simp [formA]] at hx
      exact absurd hx (det_mat_zero wf.mu_pos wf.cols hl hR)

theorem same (wf : T.Wf g) {st : St} {xs : List X} {S : List ℕ} (hl : xs.length = T.μ + 3)
    (hg : Good T st xs) (hS : T.iop.Opens l S) (W : Fin m → Fin k → F) :
    (U (Coins F K m k l η)).map (T.iop.view st W xs S) =
      (U (Coins F K m k l η)).map (gview T st (T.front.proj st (xs.getD 1 default) W) 0
        (T.formT st (xs.getD 1 default) (T.chalγ xs) (T.front.proj st (xs.getD 1 default) W))
        xs S) := by
  have hlt : ∀ i ∈ S.toFinset, i < 2 ^ T.logN := fun i hi => hS.2.2 i (by simpa using hi)
  have hρ := fun r : Fin m => pad (l := l) (k := k) S.toFinset T.pt
    (fun i hi j hj h => wf.pt_inj (by simpa using hlt i hi) (by simpa using hlt j hj) h)
    (fun i hi => wf.pt_ne i (hlt i hi)) ((List.toFinset_card_le _).trans hS.2.1) (ofFn k (W r))
  choose ρ hρ using hρ
  obtain ⟨c', -, hc⟩ := exists_null T wf hl hg hS W ρ
    (-T.formT st (xs.getD 1 default) (T.chalγ xs) (T.front.proj st (xs.getD 1 default) W))
    (fun r i hi => hρ r i (by simpa using hi)) (by
      simp only [formA, formT, Front.proj, add_sub_cancel_right, map_sum, map_mul, sum_mul,
        mul_sum, mul_assoc, ← sub_eq_add_neg, sub_eq_zero]
      rw [sum_comm (s := (univ : Finset (Fin nz)))]
      exact sum_congr rfl fun _ _ => sum_comm)
  refine (map_U_of_inj _ (addC_inj c') fun c => ?_).symm
  rw [view_eq, ← gview_add T hc hl _ 0 _ c, zero_add, add_neg_cancel]

theorem hidden (wf : T.Wf g) {st : St} {xs : List X} {S : List ℕ} (hl : xs.length = T.μ + 3)
    (hg : Good T st xs) (hS : T.iop.Opens l S) (W : Fin m → Fin k → F) {i : ℕ}
    (hi : i < 2 ^ T.logN) (hiS : i ∉ S) (v ℓ) :
    Pr (U (Coins F K m k l η)) (fun c => T.iop.view st W xs S c = v ∧ T.iop.leaf st W c i = ℓ)
      ≤ ((Fintype.card F : ℝ≥0∞) ^ m)⁻¹ *
        Pr (U (Coins F K m k l η)) (fun c => T.iop.view st W xs S c = v) := by
  have hZd : (Lagrange.nodal S.toFinset T.pt).natDegree ≤ l :=
    Lagrange.natDegree_nodal.le.trans ((List.toFinset_card_le _).trans hS.2.1)
  have hZ0 : ∀ j ∈ S, (Lagrange.nodal S.toFinset T.pt).eval (T.pt j) = 0 := fun j hj =>
    Lagrange.eval_nodal_at_node (by simpa using hj)
  have hZi : (Lagrange.nodal S.toFinset T.pt).eval (T.pt i) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j hj h => by
      have hj : j ∈ S := by simpa using hj
      have hj' : j < 2 ^ T.logN := hS.2.2 j hj
      exact hiS (wf.pt_inj (by simpa using hi) (by simpa using hj') h ▸ hj)
  generalize Lagrange.nodal S.toFinset T.pt = Z at hZd hZ0 hZi
  have hrow : ∀ (u : Fin m → F) r, rowW (k := k) (l := l) 0 (fun r => toFn _ (C (u r) * Z)) r =
      Polynomial.X ^ k * (C (u r) * Z) := fun u r => by
    rw [rowW, ofFn_toFn ((natDegree_C_mul_le _ _).trans hZd)]; simp
  have hc := fun u : Fin m → F => exists_null T wf hl hg hS 0 (fun r => toFn _ (C (u r) * Z)) 0
    (fun r j hj => by rw [hrow]; simp [hZ0 j hj])
    (by simp)
  choose c' hρ hc using hc
  have := Pr_le_of_copies (I := Fin m → F)
    (A := fun c => T.iop.view st W xs S c = v ∧ T.iop.leaf st W c i = ℓ)
    (B := fun c => T.iop.view st W xs S c = v) (fun u c => addC c (c' u))
    (fun u => addC_inj _) (fun u c h => ?_) fun u u' c d hc hd h => ?_
  · rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
  · have := gview_add T (hc u) hl (T.front.proj st (xs.getD 1 default) W) W 0 c
    rw [add_zero, add_zero] at this
    rw [view_eq, this, ← view_eq, h.1]
  · have h1 := gleaf_add T W 0 0 0 c (c' u) i
    have h2 := gleaf_add T W 0 0 0 d (c' u') i
    rw [leaf_eq] at hc hd
    rw [h, h2, hc.2, hd.2, _root_.add_right_inj] at h1
    funext r
    have := congrFun (congrArg Prod.fst h1) (.inl (.inl r))
    simp only [gleaf, leafAt, grows, hρ, hrow] at this
    symm; simpa [hZi, wf.pt_ne i hi] using this

omit [Fintype X] [Nonempty X] in
theorem fresh (st : St) (W : Fin m → Fin k → F) (i : ℕ) (ℓ) :
    Pr (U (Coins F K m k l η)) (fun c => T.iop.leaf st W c i = ℓ)
      ≤ ((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ := by
  let c' : (Fin η → F) → Coins F K m k l η := fun u => ⟨0, 0, 0, fun j => toFn _ (C (u j))⟩
  have := Pr_le_of_copies (I := Fin η → F) (A := fun c => T.iop.leaf st W c i = ℓ)
    (B := fun _ => True) (fun u c => addC c (c' u)) (fun u => addC_inj _) (fun _ _ _ => trivial)
    fun u u' c d hc hd h => ?_
  · rwa [Pr_true, mul_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
  · have h1 := gleaf_add T W 0 0 0 c (c' u) i
    have h2 := gleaf_add T W 0 0 0 d (c' u') i
    rw [leaf_eq] at hc hd
    rw [h, h2, hc, hd, _root_.add_right_inj] at h1
    funext j
    have := congrFun (congrArg Prod.snd h1) j
    have e : ∀ a : F, ofFn (k + l + 1) (toFn (k + l + 1) (C a)) = C a :=
      fun a => ofFn_toFn (by simp)
    simpa [gleaf, leafAt, c', e, eq_comm] using this

end ZkA

end Sylvanite.Nizk

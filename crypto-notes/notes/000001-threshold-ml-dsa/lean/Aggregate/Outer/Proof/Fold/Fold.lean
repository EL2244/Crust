import Aggregate.Outer.Proof.Fold.Far

open Polynomial

namespace Aggregate.Iop

namespace FoldProof

variable {E : Type} [Field E] {N T nz : ℕ}

theorem dual_C_mul (U : Module.Dual E E[X]) (k : E) (p : E[X]) : U (C k * p) = k * U p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem ncard_solutions_le [Fintype E] (p k : E[X]) (hp : p ≠ 0) (hpd : p.natDegree ≤ 2)
    (hkd : k.natDegree ≤ 1) :
    Set.ncard {d : E × E | p.eval d.1 + d.2 * k.eval d.1 = 0} ≤ 2 * Fintype.card E := by
  classical
  by_cases hk : k = 0
  · have hsub : {d : E × E | p.eval d.1 + d.2 * k.eval d.1 = 0} ⊆
        ((p.roots.toFinset ×ˢ (Finset.univ : Finset E) : Finset (E × E)) : Set (E × E)) := by
      intro d hd
      have hd' : p.eval d.1 = 0 := by simpa [hk] using hd
      simp [hp, hd']
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _
      ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpd))
  · have hsub : {d : E × E | p.eval d.1 + d.2 * k.eval d.1 = 0} ⊆
        (((Finset.univ.image fun r : E => (r, -p.eval r / k.eval r)) ∪
          (k.roots.toFinset ×ˢ (Finset.univ : Finset E)) : Finset (E × E)) : Set (E × E)) := by
      intro d hd
      have hd' : p.eval d.1 + d.2 * k.eval d.1 = 0 := hd
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases h0 : k.eval d.1 = 0
      · right
        simp [hk, h0]
      · left
        refine Finset.mem_image.mpr ⟨d.1, Finset.mem_univ _, Prod.ext rfl ?_⟩
        show -p.eval d.1 / k.eval d.1 = d.2
        rw [div_eq_iff h0]
        linear_combination -hd'
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Finset.univ.image fun r : E => (r, -p.eval r / k.eval r)).card ≤
        Fintype.card E := Finset.card_image_le.trans (by rw [Finset.card_univ])
    have h2 : (k.roots.toFinset ×ˢ (Finset.univ : Finset E)).card ≤ 1 * Fintype.card E := by
      rw [Finset.card_product, Finset.card_univ]
      exact Nat.mul_le_mul_right _
        ((Multiset.toFinset_card_le _).trans ((card_roots' k).trans hkd))
    omega

theorem column_value (U V : Module.Dual E E[X]) (G F : E[X]) (r β : E) :
    ((1 + r) • U + r • V) (C (1 + r) * G + (C r + C β * X) * F) =
      (1 + r) * (1 + r) * U G + (1 + r) * r * U F + (1 + r) * β * U (X * F) +
        r * (1 + r) * V G + r * r * V F + r * β * V (X * F) := by
  have h : ∀ Z : Module.Dual E E[X], Z (C (1 + r) * G + (C r + C β * X) * F) =
      (1 + r) * Z G + (r * Z F + β * Z (X * F)) := by
    intro Z
    rw [add_mul (C r), mul_assoc, Z.map_add, Z.map_add, dual_C_mul, dual_C_mul, dual_C_mul]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    h, h]
  ring

theorem exists_gap_polynomials [CharP E 2] (u : Fin (T + T) → Module.Dual E E[X])
    (W : Fin (T + T) → E[X]) (claim c0 c2 e0 e1 : E) :
    ∃ p k : E[X], p.natDegree ≤ 2 ∧ k.natDegree ≤ 1 ∧
      p.eval 0 + p.eval 1 = value u W + claim ∧
      ∀ r β : E, value (foldWeight r u) (foldTuple r β W) + newClaim claim c0 c2 e0 e1 r β =
        p.eval r + β * k.eval r := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hval : value u W = ∑ t, lo u t (lo W t) + ∑ t, hi u t (hi W t) := by
    unfold value lo hi
    exact Fin.sum_univ_add _
  have hfold : ∀ r β : E, value (foldWeight r u) (foldTuple r β W) =
      (1 + r) * (1 + r) * ∑ t, lo u t (lo W t) + (1 + r) * r * ∑ t, lo u t (hi W t) +
        (1 + r) * β * ∑ t, lo u t (X * hi W t) + r * (1 + r) * ∑ t, hi u t (lo W t) +
        r * r * ∑ t, hi u t (hi W t) + r * β * ∑ t, hi u t (X * hi W t) := by
    intro r β
    simp only [value, foldWeight, foldTuple, column_value, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hval]
  simp only [hfold]
  generalize ∑ t, lo u t (lo W t) = gU
  generalize ∑ t, lo u t (hi W t) = fU
  generalize ∑ t, lo u t (X * hi W t) = xU
  generalize ∑ t, hi u t (lo W t) = gV
  generalize ∑ t, hi u t (hi W t) = fV
  generalize ∑ t, hi u t (X * hi W t) = xV
  refine ⟨C (gU + fU + gV + fV + c2) * X ^ 2 + C (2 * gU + fU + gV + claim + c2) * X +
    C (gU + c0), C (xU + xV + e0 + e1) * X + C (xU + e0), natDegree_quadratic_le,
    natDegree_linear_le, ?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (2 * gU + fU + gV + c0 + c2) * h2
  · intro r β
    simp only [newClaim, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring

theorem ncard_claim_pairs_le [Fintype E] [CharP E 2] (u : Fin (T + T) → Module.Dual E E[X])
    (W : Fin (T + T) → E[X]) (claim c0 c2 e0 e1 : E) (hne : value u W ≠ claim) :
    Set.ncard {d : E × E | value (foldWeight d.1 u) (foldTuple d.1 d.2 W) =
      newClaim claim c0 c2 e0 e1 d.1 d.2} ≤ 2 * Fintype.card E := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨p, k, hpd, hkd, hsum, hgap⟩ := exists_gap_polynomials u W claim c0 c2 e0 e1
  have hp : p ≠ 0 := by
    rintro rfl
    simp only [eval_zero, add_zero] at hsum
    exact hne (by linear_combination -hsum - claim * h2)
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_solutions_le p k hp hpd hkd)
  intro d hd
  have hd' : value (foldWeight d.1 u) (foldTuple d.1 d.2 W) =
      newClaim claim c0 c2 e0 e1 d.1 d.2 := hd
  show p.eval d.1 + d.2 * k.eval d.1 = 0
  rw [← hgap, hd']
  exact CharTwo.add_self_eq_zero _

noncomputable def alphaOf (d : E × E) : E × E := (d.1 * (1 + d.1)⁻¹, d.2 * (1 + d.1)⁻¹)

theorem alphaOf_injOn [CharP E 2] : Set.InjOn (alphaOf (E := E)) {d | d.1 ≠ 1} := by
  intro d hd e he h
  have hd1 := one_add_ne_zero (r := d.1) hd
  have he1 := one_add_ne_zero (r := e.1) he
  have h1 : d.1 * (1 + d.1)⁻¹ = e.1 * (1 + e.1)⁻¹ := congrArg Prod.fst h
  have h2 : d.2 * (1 + d.1)⁻¹ = e.2 * (1 + e.1)⁻¹ := congrArg Prod.snd h
  have hr : d.1 = e.1 := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hd1 he1] at h1
    linear_combination h1
  rw [← hr] at h2
  exact Prod.ext hr (mul_right_cancel₀ (inv_ne_zero hd1) h2)

theorem one_add_mul_eval_lin {r β : E} (h : 1 + r ≠ 0) (z : E) :
    (1 + r) * (lin (alphaOf (r, β))).eval z = r + β * z := by
  simp only [lin, alphaOf, eval_add, eval_mul, eval_C, eval_X]
  field_simp

theorem scaled_mem_list {xs : Fin N → E} {D b : ℕ} {w : Fin (T + T) → Fin N → E} {r β : E}
    (h : 1 + r ≠ 0) {P : Fin T → E[X]} (hP : P ∈ listOf xs D b (foldWord xs r β w)) :
    (fun t => C (1 + r)⁻¹ * P t) ∈ listOf xs D b (mix xs (alphaOf (r, β)) w) := by
  refine ⟨fun t => (natDegree_C_mul_le _ _).trans (hP.1 t), hP.2.trans ?_⟩
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x hx t
  have hx' : (P t).eval (xs x) = foldWord xs r β w t x := hx t
  apply mul_left_cancel₀ h
  rw [eval_mul, eval_C, hx', ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  simp only [foldWord, mix]
  rw [mul_add, ← mul_assoc, one_add_mul_eval_lin h]

theorem scaled_consistent {pt : Fin nz → E × E} {b₁ b₂ : Fin nz → E} {r β : E}
    (h : 1 + r ≠ 0) {P : Fin T → E[X]} (hV : MeetsV pt b₁ b₂ r β P) :
    Consistent pt b₁ b₂ (alphaOf (r, β)) (fun t => C (1 + r)⁻¹ * P t) := by
  intro s
  apply mul_left_cancel₀ h
  have hs : (1 + r) * sumAt (pt s) (fun t => C (1 + r)⁻¹ * P t) = sumAt (pt s) P := by
    simp only [sumAt, eval_mul, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  rw [hs, hV s, mul_add, ← mul_assoc, one_add_mul_eval_lin h]

theorem eq_foldTuple {r β : E} (h : 1 + r ≠ 0) {P : Fin T → E[X]} {W : Fin (T + T) → E[X]}
    (hW : ∀ t, C (1 + r)⁻¹ * P t = lo W t + lin (alphaOf (r, β)) * hi W t) :
    P = foldTuple r β W := by
  funext t
  have hc : C (1 + r) * C (1 + r)⁻¹ = (1 : E[X]) := by
    rw [← C_mul, mul_inv_cancel₀ h, C_1]
  have hl : C (1 + r) * lin (alphaOf (r, β)) = C r + C β * X := by
    simp only [lin, alphaOf, C_mul]
    linear_combination (C r + C β * X) * hc
  calc P t = C (1 + r) * (C (1 + r)⁻¹ * P t) := by rw [← mul_assoc, hc, one_mul]
    _ = foldTuple r β W t := by
      rw [hW t, mul_add, ← mul_assoc, hl]
      rfl

theorem ncard_biUnion_le {ι κ : Type} (I : Set ι) (hI : I.Finite) (f : ι → Set κ) (m : ℕ)
    (hf : ∀ i ∈ I, (f i).ncard ≤ m) : (⋃ i ∈ I, f i).ncard ≤ I.ncard * m := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | @insert i I hi hI ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hi hI, Nat.succ_mul, add_comm]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact hf i (Set.mem_insert _ _)
    · exact ih fun j hj => hf j (Set.mem_insert_of_mem _ hj)

end FoldProof

open Aggregate.Iop.FoldProof in
theorem fold_fold_of_far (hfar : FoldFarStmt) : FoldFoldStmt := by
  intro E _ _ _ N T D a nz L astar xs w pt b₁ b₂ u claim c0 c2 e0 e1 hL hgood hdist hmiss
  have hfin : (listOf xs D a w).Finite := Set.finite_of_encard_le_coe hL
  have hcard : (listOf xs D a w).ncard ≤ L := by
    rw [← hfin.cast_ncard_eq] at hL
    exact_mod_cast hL
  let S₁ : Set (E × E) := {d | d.1 ≠ 1 ∧
    ∃ P, (alphaOf d, P) ∈ pretenders xs D a w ∧ Consistent pt b₁ b₂ (alphaOf d) P}
  let S₂ : Set (E × E) := ⋃ W ∈ {W | W ∈ listOf xs D a w ∧ ¬ Near pt b₁ b₂ W},
    {d : E × E | d.1 ≠ 1 ∧ MeetsV pt b₁ b₂ d.1 d.2 (foldTuple d.1 d.2 W)}
  let S₃ : Set (E × E) := ⋃ W ∈ {W | W ∈ listOf xs D a w ∧ Near pt b₁ b₂ W},
    {d : E × E | value (foldWeight d.1 u) (foldTuple d.1 d.2 W) =
      newClaim claim c0 c2 e0 e1 d.1 d.2}
  have h₁ : S₁.ncard ≤ astar := by
    have hfew : Set.ncard {α : E × E | ∃ P, (α, P) ∈ pretenders xs D a w ∧
        Consistent pt b₁ b₂ α P} < astar := lt_of_not_ge fun h => hgood.1 ⟨b₁, b₂, h⟩
    refine le_trans (Set.ncard_le_ncard_of_injOn alphaOf ?_ ?_ (Set.toFinite _)) hfew.le
    · exact fun d hd => hd.2
    · exact alphaOf_injOn.mono fun d hd => hd.1
  have h₂ : S₂.ncard ≤ L := by
    refine (ncard_biUnion_le _ (hfin.subset fun W hW => hW.1) _ 1 ?_).trans ?_
    · exact fun W hW => hfar E T nz pt b₁ b₂ W hdist hW.2
    · rw [mul_one]
      exact (Set.ncard_le_ncard (fun W hW => hW.1) hfin).trans hcard
  have h₃ : S₃.ncard ≤ 2 * Fintype.card E := by
    have hnear : {W | W ∈ listOf xs D a w ∧ Near pt b₁ b₂ W}.Finite :=
      hfin.subset fun W hW => hW.1
    refine (ncard_biUnion_le _ hnear _ (2 * Fintype.card E) ?_).trans ?_
    · exact fun W hW => ncard_claim_pairs_le u W claim c0 c2 e0 e1 (hmiss W hW.1 hW.2)
    · have hone : {W | W ∈ listOf xs D a w ∧ Near pt b₁ b₂ W}.ncard ≤ 1 := by
        rw [Set.ncard_le_one hnear]
        intro W₁ hW₁ W₂ hW₂
        by_contra hne
        exact hgood.2 ⟨b₁, b₂, W₁, hW₁.1, W₂, hW₂.1, hne, hW₁.2, hW₂.2⟩
      exact (Nat.mul_le_mul_right _ hone).trans (by rw [one_mul])
  refine (Set.ncard_le_ncard (t := S₃ ∪ S₁ ∪ S₂) ?_ (Set.toFinite _)).trans ?_
  · rintro ⟨r, β⟩ ⟨hr, P, hP, hval, hV⟩
    have h := one_add_ne_zero (r := r) hr
    by_cases hpre : (alphaOf (r, β), fun t => C (1 + r)⁻¹ * P t) ∈ pretenders xs D a w
    · exact Or.inl (Or.inr ⟨hr, _, hpre, scaled_consistent h hV⟩)
    · have hW : ∃ W ∈ listOf xs D a w,
          ∀ t, C (1 + r)⁻¹ * P t = lo W t + lin (alphaOf (r, β)) * hi W t := by
        by_contra hno
        exact hpre ⟨scaled_mem_list h hP, hno⟩
      obtain ⟨W, hWl, hW⟩ := hW
      obtain rfl := eq_foldTuple h hW
      by_cases hn : Near pt b₁ b₂ W
      · exact Or.inl (Or.inl (Set.mem_biUnion (x := W) ⟨hWl, hn⟩ hval))
      · exact Or.inr (Set.mem_biUnion (x := W) ⟨hWl, hn⟩ ⟨hr, hV⟩)
  · refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ h₂)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h₃ h₁)

theorem fold_fold : FoldFoldStmt := fold_fold_of_far fold_far

end Aggregate.Iop

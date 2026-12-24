import LowerBounds.Squares.Statement.Tower
import LowerBounds.Squares.Proof.Count

/-! # Proof of the count for towers -/

noncomputable section

namespace LowerBounds.Squares

open MvPolynomial Classical

variable {F Cell K : Type*} [Field F] [Field K] [Algebra F K]

/-- The values of the listed cells. -/
def onRoots (rs : List (Cell × ℕ)) (x : Cell → K) (c : Cell) : K := if c ∈ rs.map Prod.fst then x c else 0

lemma tower_cover {L : List (Shown F Cell)} {rs : List (Cell × ℕ)} (h : Tower L rs) :
    ∃ T : Finset (Cell → K), T.card ≤ (rs.map Prod.snd).prod ∧ ∀ x : Cell → K, Solves L x → onRoots rs x ∈ T := by
  induction h with
  | nil => exact ⟨{0}, by simp, fun x _ => by simp [funext_iff, onRoots]⟩
  | @cons rs a d coef v _ hd hc hL ih =>
    obtain ⟨T, hT, cover⟩ := ih
    let P : (Cell → K) → Polynomial K := fun r =>
      Polynomial.X ^ d + (∑ k : Fin d, Polynomial.C (aeval r (coef k)) * Polynomial.X ^ (k : ℕ) -
        Polynomial.C (algebraMap F K v))
    have deg : ∀ r, (∑ k : Fin d, Polynomial.C (aeval r (coef k)) * Polynomial.X ^ (k : ℕ) -
        Polynomial.C (algebraMap F K v)).degree < d := fun r =>
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_sum_fin_lt _)
        (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hd)))
    have mon : ∀ r, (P r).Monic := fun r => Polynomial.monic_X_pow_add (deg r)
    have nd : ∀ r, (P r).natDegree = d := fun r => by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact deg r),
        Polynomial.natDegree_X_pow]
    refine ⟨T.biUnion fun r => (P r).roots.toFinset.image (Function.update r a), ?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.prod_cons, mul_comm]
      refine (Finset.card_biUnion_le_card_mul _ _ d fun r _ => ?_).trans (Nat.mul_le_mul_right _ hT)
      exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (nd r).le))
    · refine Finset.mem_biUnion.mpr ⟨_, cover x hx, Finset.mem_image.mpr ⟨x a, ?_, ?_⟩⟩
      · have e : ∀ k, aeval (onRoots rs x) (coef k) = aeval x (coef k) := fun k => by
          simp only [aeval_eq_eval₂Hom]
          exact eval₂Hom_congr' rfl (fun c hc' _ => if_pos (hc k c hc')) rfl
        have h0 := hx _ hL
        simp only [map_add, map_pow, aeval_X, map_sum, map_mul] at h0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (mon _).ne_zero, Polynomial.IsRoot]
        simp only [P, e, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination h0
      · funext c
        by_cases hca : c = a
        · subst hca; simp [onRoots]
        · rw [Function.update_of_ne hca]
          simp only [onRoots, List.map_cons, List.mem_cons, hca, false_or]

theorem tower_holds : TowerClaim := by
  intro F K Cell _ _ _ _ rs L n y hL hT hfin
  obtain ⟨T, card, cover⟩ := tower_cover (K := K) hT
  let g : (Cell → K) → Fin n → K := fun r =>
    if h : ∃ x : Cell → K, Solves L x ∧ onRoots rs x = r then nonceAt y h.choose else 0
  have sub : nonces K L y ⊆ g '' T := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, cover x hx, ?_⟩
    have ex : ∃ x' : Cell → K, Solves L x' ∧ onRoots rs x' = onRoots rs x := ⟨x, hx, rfl⟩
    simp only [g, dif_pos ex]
    refine nonce_fixed_by_roots hL y hfin ex.choose_spec.1 hx fun a ha => ?_
    have := congrFun ex.choose_spec.2 a
    have ha' : a ∈ rs.map Prod.fst := ha
    rwa [onRoots, onRoots, if_pos ha', if_pos ha'] at this
  have hK : (nonces K L y).ncard ≤ (rs.map Prod.snd).prod :=
    (Set.ncard_le_ncard sub (T.finite_toSet.image _)).trans ((Set.ncard_image_le T.finite_toSet).trans
      (by rw [Set.ncard_coe_finset]; exact card))
  refine ⟨hK, finite_F L n y hfin, le_trans ?_ hK⟩
  refine Set.ncard_le_ncard_of_injOn (fun p => algebraMap F K ∘ p) ?_ ?_ hfin
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨algebraMap F K ∘ x, fun e he => ?_, ?_⟩
    · rw [aeval_algebraMap_apply, hx e he]
      rfl
    · funext i
      simp [nonceAt, aeval_algebraMap_apply]
  · intro p _ p' _ h
    funext i
    exact (algebraMap F K).injective (congrFun h i)

end LowerBounds.Squares

end

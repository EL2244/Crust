import Aggregate.Inner.Proof.ListBound.Defs

namespace Aggregate.Circuit.ListBound
open Polynomial

theorem natDegree_det_le_sum {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n]
    (M : Matrix n n A[X]) (e : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ e j) :
    M.det.natDegree ≤ ∑ j, e j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have h1 : (∏ i, M (σ i) i).natDegree ≤ ∑ j, e j :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact h1
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg]; exact h1

theorem natDegree_resultant_le {A : Type*} [CommRing A] (f g : A[X][X]) (m n : ℕ) :
    (resultant f g m n).natDegree ≤ n * degZ f + m * degZ g := by
  unfold resultant
  refine (natDegree_det_le_sum _
    (fun j => j.addCases (fun _ => degZ g) (fun _ => degZ f)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact natDegree_coeff_le_degZ _ _
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact natDegree_coeff_le_degZ _ _
      · simp
  · rw [Fin.sum_univ_add]
    simp [add_comm]

theorem elim {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (f g : A[X][X]) (hf : Irreducible f) (hd : 0 < f.natDegree) (hg : ¬ f ∣ g) :
    ∃ r : A[X], r ≠ 0 ∧ r.natDegree ≤ g.natDegree * degZ f + f.natDegree * degZ g ∧
      ∃ a c : A[X][X], a * f + c * g = C r := by
  refine ⟨resultant f g, ?_, natDegree_resultant_le f g _ _, ?_⟩
  · let K := FractionRing A[X]
    let φ := algebraMap A[X] K
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    have hprim : f.IsPrimitive := hf.isPrimitive hd.ne'
    have hirr : Irreducible (f.map φ) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hf
    have hnd : ¬ f.map φ ∣ g.map φ := fun h =>
      hg (hprim.dvd_of_fraction_map_dvd_fraction_map (K := K) h)
    have hcop : IsCoprime (f.map φ) (g.map φ) := hirr.coprime_iff_not_dvd.2 hnd
    have hne := resultant_ne_zero _ _ hcop
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
      resultant_map_map] at hne
    intro h0
    exact hne (by rw [h0, map_zero])
  · obtain ⟨p, q, -, -, e⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hd.ne')
    exact ⟨p, q, by rw [← e]; ring⟩

end Aggregate.Circuit.ListBound

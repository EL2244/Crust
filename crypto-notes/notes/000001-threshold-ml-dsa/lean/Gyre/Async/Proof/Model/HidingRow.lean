import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

theorem vandermonde_solve (I : Nodes K) {hs : List ℕ} (hnd : hs.Nodup) (hN : ∀ h ∈ hs, h ≤ I.N) (Δ : ℕ → V) :
    ∃ g : ℕ → V, (∀ x, x ∉ hs → g x = 0) ∧
      ∀ b < hs.length, (hs.map fun h : ℕ => ((h : K) ^ b) • g h).sum = Δ b := by
  classical
  let v : Fin hs.length → K := fun t => ((hs.get t : ℕ) : K)
  let M : Matrix (Fin hs.length) (Fin hs.length) K := (Matrix.vandermonde v).transpose
  have hdet : IsUnit M.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.1 hj
    have hne : hs.get j ≠ hs.get i := fun e => (ne_of_lt hij) ((List.Nodup.get_inj_iff hnd).mp e).symm
    have h1 := Alg.invDiff_spec I (hN _ (List.get_mem ..)) (hN _ (List.get_mem ..)) hne
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  let gt : Fin hs.length → V := fun t => ∑ b : Fin hs.length, M⁻¹ t b • Δ b
  let g : ℕ → V := fun x => ∑ t : Fin hs.length, if hs.get t = x then gt t else 0
  have hg : ∀ t0 : Fin hs.length, g (hs.get t0) = gt t0 := fun t0 => by
    show (∑ t : Fin hs.length, if hs.get t = hs.get t0 then gt t else 0) = gt t0
    rw [Finset.sum_eq_single t0]
    · simp
    · intro t _ ht
      exact if_neg fun e => ht ((List.Nodup.get_inj_iff hnd).mp e)
    · simp
  refine ⟨g, fun x hx => Finset.sum_eq_zero fun t _ => if_neg fun e => hx (by rw [← e]; exact List.get_mem ..), fun b hb => ?_⟩
  have hsum : (hs.map fun h : ℕ => ((h : K) ^ b) • g h).sum =
      ∑ t : Fin hs.length, ((hs.get t : ℕ) : K) ^ b • g (hs.get t) := by
    rw [← Fin.sum_univ_fun_getElem hs fun h : ℕ => ((h : K) ^ b) • g h]
    rfl
  rw [hsum]
  simp only [hg, gt, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hM : ∀ b' : Fin hs.length, (∑ t : Fin hs.length, ((hs.get t : ℕ) : K) ^ b * M⁻¹ t b') =
      (M * M⁻¹) ⟨b, hb⟩ b' := fun b' => by
    rw [Matrix.mul_apply]
    rfl
  simp only [hM, hMN, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨b, hb⟩]
  · simp
  · intro b' _ hb'
    rw [if_neg (Ne.symm hb'), zero_smul]
  · simp

theorem sum_support {hs ks : List ℕ} (hh : hs.Nodup) (hk : ks.Nodup) (hsub : ∀ x ∈ hs, x ∈ ks) (F : ℕ → V)
    (hF : ∀ x, x ∉ hs → F x = 0) : (ks.map F).sum = (hs.map F).sum := by
  classical
  rw [← List.sum_toFinset F hk, ← List.sum_toFinset F hh]
  refine (Finset.sum_subset (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))) fun x _ hx =>
    hF x fun h => hx (List.mem_toFinset.2 h)).symm

end Gyre.Async.Hiding

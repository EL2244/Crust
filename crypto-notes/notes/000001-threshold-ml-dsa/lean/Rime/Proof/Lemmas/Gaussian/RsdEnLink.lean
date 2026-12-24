import Rime.Proof.Lemmas.Gaussian.RsdEnKC

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr ONE conjZ rV sq_rmul SA_rmul_conj SA_add SA_smul SA_iff Q_add Q_smul Q_sum cast_rmul cast_conjZ SA capGetD_ofFn)

noncomputable def GrW (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) : Fin 256 → ℝ :=
  (P.a1 : ℝ) • ∑ l, rmul (rV (N1 l)) (conj (rV (N1 l))) + (P.a2 : ℝ) • ∑ l, rmul (rV (N2 l)) (conj (rV (N2 l)))

lemma SA_sumW {ι : Type} (s : Finset ι) (a : ι → Fin 256 → ℝ) (ha : ∀ i, SA (a i)) : SA (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (nega (∑ i ∈ (∅ : Finset ι), a i))ᵀ = nega (∑ i ∈ (∅ : Finset ι), a i)
    ext i j; simp [nega]
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact SA_add (ha i) ih

lemma SA_GrW (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) : SA (GrW P N1 N2) :=
  SA_add (SA_smul _ (SA_sumW _ _ fun _ => SA_rmul_conj _)) (SA_smul _ (SA_sumW _ _ fun _ => SA_rmul_conj _))

lemma Qint_eq (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) (c : Fin 256 → ℤ) :
    (Qint P N1 N2 c : ℝ) = Q (GrW P N1 N2) (cR c) := by
  unfold Qint GrW
  rw [Q_add, Q_smul, Q_smul, Q_sum, Q_sum]
  push_cast
  have h : ∀ n : Fin 256 → ℤ, (∑ k, ((rmul c n k : ℤ) : ℝ) ^ 2) = Q (rmul (rV n) (conj (rV n))) (cR c) := by
    intro n
    rw [← sq_rmul]
    simp only [dotProduct, cast_rmul, sq]
    rfl
  simp only [h]

lemma uR_gW (P : KP) (inv : ℤ) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) :
    uR inv (gW P N1 N2) = ((inv : ℝ) / 2 ^ 88) • GrW P N1 N2 := by
  have hG : ∀ j (hj : j < 128), ((gW P N1 N2).getD j 0 : ℝ) = GrW P N1 N2 ⟨j, by omega⟩ := by
    intro j hj
    simp only [gW, capGetD_ofFn _ hj, GrW, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun l _ => by rw [cast_rmul, cast_conjZ]
    · congr 1; exact Finset.sum_congr rfl fun l _ => by rw [cast_rmul, cast_conjZ]
  have hSA := (SA_iff _).1 (SA_GrW P N1 N2)
  funext m
  simp only [uR, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : m.1 ≤ 127
  · have hv : ((gW P N1 N2).getD m.1 0 : ℝ) = GrW P N1 N2 m := by rw [hG m.1 (by omega)]
    by_cases h0 : m.1 = 0
    · have hm0 : m = 0 := Fin.ext h0
      have hv0 : ((gW P N1 N2).getD 0 0 : ℝ) = GrW P N1 N2 m := by rw [← hv, h0]
      simp only [h0, if_true, hv0]; ring
    · simp only [h0, h1, if_false, if_true, hv]; ring
  · have h0 : m.1 ≠ 0 := by omega
    simp only [h0, h1, if_false]
    by_cases h2 : 129 ≤ m.1
    · simp only [h2, if_true]
      have hm : m ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have e : (-m : Fin 256) = ⟨256 - m.1, by omega⟩ := by
        ext; rw [Fin.val_neg]; simp [hm] <;> omega
      rw [hG (256 - m.1) (by omega), ← e, hSA m hm]
      ring
    · simp only [h2, if_false]
      have hm : m = 128 := Fin.ext (by simp; omega)
      have h128 : GrW P N1 N2 128 = 0 := by
        have := hSA 128 (by decide)
        have e : (-(128 : Fin 256)) = 128 := by decide
        rw [e] at this; linarith
      rw [hm, h128]; ring

lemma Qint_nonneg (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) (c : Fin 256 → ℤ)
    (h1 : 0 ≤ P.a1) (h2 : 0 ≤ P.a2) : 0 ≤ Qint P N1 N2 c := by
  unfold Qint; positivity

lemma X_gap (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) (c : Fin 256 → ℤ)
    (hnom : 0 < P.nom) (hnom' : P.nom ≤ 2 ^ 60) (h1 : 0 ≤ P.a1) (h2 : 0 ≤ P.a2) :
    (Qint P N1 N2 c : ℝ) / P.nom ≤ Q (uR (2 ^ 88 / P.nom) (gW P N1 N2)) (cR c) * (1 + 1 / 2 ^ 27) := by
  rw [uR_gW, Q_smul, ← Qint_eq]
  have hQ : (0 : ℝ) ≤ Qint P N1 N2 c := by exact_mod_cast Qint_nonneg P N1 N2 c h1 h2
  set inv := 2 ^ 88 / P.nom
  have e := Int.mul_ediv_add_emod (2 ^ 88) P.nom
  have r0 := Int.emod_nonneg (2 ^ 88 : ℤ) hnom.ne'
  have r1 := Int.emod_lt_of_pos (2 ^ 88 : ℤ) hnom
  have hlow : (2 ^ 88 : ℤ) - P.nom < inv * P.nom := by nlinarith
  have hlowR : (2 : ℝ) ^ 88 - P.nom < (inv : ℝ) * P.nom := by exact_mod_cast hlow
  have hnR : (0 : ℝ) < P.nom := by exact_mod_cast hnom
  have hnR' : (P.nom : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hnom'
  have hinv : (0 : ℝ) < inv := by
    by_contra h; push_neg at h
    have : (inv : ℝ) * P.nom ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hnR.le
    nlinarith
  rw [div_le_iff₀ hnR]
  have : (Qint P N1 N2 c : ℝ) ≤ (inv / 2 ^ 88 * Qint P N1 N2 c) * (1 + 1 / 2 ^ 27) * P.nom := by
    have key : (2 : ℝ) ^ 88 ≤ (inv * P.nom) * (1 + 1 / 2 ^ 27) := by nlinarith
    calc (Qint P N1 N2 c : ℝ) = Qint P N1 N2 c * 2 ^ 88 / 2 ^ 88 := by field_simp
      _ ≤ Qint P N1 N2 c * ((inv * P.nom) * (1 + 1 / 2 ^ 27)) / 2 ^ 88 := by gcongr
      _ = _ := by ring
  exact this

end Rime.Lemmas.Energy

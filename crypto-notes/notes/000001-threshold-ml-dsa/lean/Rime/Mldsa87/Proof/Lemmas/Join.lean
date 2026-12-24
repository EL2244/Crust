import Rime.Mldsa87.Proof.Lemmas.Spec
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind Ex_mono Ex_add Ex_const Ex_le_const Ex_mul_left Ex_sum)
open Rime.Lemmas.OneRound.Tok (unif)
variable {𝒜 Ω G ι : Type} [Fintype G] [Nonempty G]

theorem toReal_flip {t : ℝ≥0∞} (h : t ≤ 1) : (1 - t).toReal = 1 - t.toReal := by
  rw [ENNReal.toReal_sub_of_le h ENNReal.one_ne_top, ENNReal.toReal_one]

theorem joins : Joins := by
  intro 𝒜 Ω G ι _ _ ν P φ I w test h1
  set V := ∑ j ∈ I, |w j| with hV
  by_cases hV0 : V = 0
  · have hw : ∀ i ∈ I, w i = 0 := fun i hi => abs_eq_zero.1 (le_antisymm
      ((Finset.single_le_sum (fun j _ => abs_nonneg (w j)) hi).trans hV0.le) (abs_nonneg _))
    rw [hV0, zero_mul]
    exact Finset.sum_eq_zero fun i hi => by rw [hw i hi, zero_mul]
  have V0 : 0 < V := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => abs_nonneg _) (Ne.symm hV0)
  have mean : ∀ (Q : 𝒜 → PMF G), (Ex ν fun A => Ex (Q A) fun y => joined I w test A y).toReal =
      ∑ i ∈ I, |w i| / V * (if 0 ≤ w i then (Ex ν fun A => Ex (Q A) (test i A)).toReal
        else 1 - (Ex ν fun A => Ex (Q A) (test i A)).toReal) := fun Q => by
    have hfin : ∀ i, (Ex ν fun A => Ex (Q A) (test i A)) ≤ 1 := fun i =>
      Ex_le_const _ fun A => Ex_le_const _ fun y => h1 i A y
    simp only [joined, Ex_sum, Ex_mul_left]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      split_ifs
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_const _ fun A => Ex_le_const _ fun y => h1 i A y)
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top
          (Ex_le_const _ fun A => Ex_le_const _ fun y => tsub_le_self))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    split_ifs
    · rfl
    · have e : (Ex ν fun A => Ex (Q A) fun y => 1 - test i A y) = 1 - Ex ν fun A => Ex (Q A) (test i A) := by
        have s : ∀ A, Ex (Q A) (fun y => 1 - test i A y) = 1 - Ex (Q A) (test i A) := fun A => by
          have := Ex_add (Q A) (fun y => 1 - test i A y) (test i A)
          simp only [tsub_add_cancel_of_le (h1 i A _), Ex_const] at this
          exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
            (Ex_le_const _ fun y => h1 i A y)) this.symm)
        simp only [s]
        have := Ex_add ν (fun A => 1 - Ex (Q A) (test i A)) fun A => Ex (Q A) (test i A)
        simp only [tsub_add_cancel_of_le (Ex_le_const _ fun y => h1 i _ y), Ex_const] at this
        exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hfin i)) this.symm
      rw [e, toReal_flip (hfin i)]
  have real := mean fun A => P.map (φ A)
  have ideal := mean fun _ => unif G
  simp only [Binding.Ex_map] at real
  unfold gapOne
  rw [real, ideal, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hw
  · rw [abs_of_nonneg hw]; field_simp
  · rw [abs_of_neg (not_le.1 hw)]; field_simp; ring
end Rime.Lemmas.OneRound.Lat

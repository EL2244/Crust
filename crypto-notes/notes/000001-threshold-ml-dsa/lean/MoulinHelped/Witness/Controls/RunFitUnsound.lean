import MoulinHelped.Witness.Controls.RunFitCurve
import MoulinHelped.Witness.Controls.RunFitOff
import MoulinHelped.Witness.Controls.RunFitShift
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def honestT (T : Table G3) (j : Party G3) : PartyState G3 := ⟨fun i => (T j i, T i j), fun b d => P0.entry t3 d (ownT T d) b j, 0⟩
def bumpE : Vals := P0.outputs t3 true t3.dealers (fun d => if d = s0 then Pi.single 0 ((1, 0) : Twin) else 0)

theorem seats_all (b : Bool) (hb : b = true) (j : Party G3) : j ∈ t3.dealtTo b := by
  subst hb
  show j ∈ (if t3.receivers = ∅ then t3.parties else t3.receivers).sort (· ≤ ·)
  rw [if_pos (show t3.receivers = ∅ from rfl), Finset.mem_sort]; show j ∈ G3.members 0; rw [G3_on_zero]; exact mem_univ _

theorem honest_curve (T : Table G3) : ∃ c0 : ℕ → Vals, ∀ j, P0.points t3 j (honestT T j) true = curve 1 c0 (G3.point j) := by
  obtain ⟨c, hc⟩ := pointsP_curve P0 (o := honestT T) ok3 t3_ok rfl (fun i _ j _ => rfl)
    (fun b i _ j _ => congrFun (entry_keys i (ownT T i) (honestT T i) rfl b) j) true
  exact ⟨c, fun j => hc j (seats_all true rfl j)⟩

theorem dealers3 : t3.dealers = [s0, s1, s2] := by
  show ((G3.members 0).sort (· ≤ ·)).take (2 * t3.f + 1) = _
  rw [G3_on_zero, Fin.sort_univ]; rfl
theorem seats3 : t3.dealtTo true = [s0, s1, s2, s3] := by
  show (if t3.receivers = ∅ then t3.parties else t3.receivers).sort (· ≤ ·) = _
  rw [if_pos (show t3.receivers = ∅ from rfl)]
  show (G3.members 0).sort (· ≤ ·) = _
  rw [G3_on_zero, Fin.sort_univ]; rfl
theorem unseeded_03 : t3.Unseeded true s0 s3 := by
  unfold Task.Unseeded Task.seeded
  rw [seats3, dealers3]
  decide

theorem held_bump (T : Table G3) (j : Party G3) :
    P0.points t3 j (heldT T j) true = P0.points t3 j (honestT T j) true + bump bumpE j := by
  by_cases hj : j.val = 3
  · obtain rfl : j = s3 := Fin.ext hj
    simp only [bump, show s3.val = 3 from rfl, if_true]
    unfold Plan.points
    rw [if_pos (seats_all true rfl s3), if_pos (seats_all true rfl s3)]
    unfold bumpE
    show outputsP P0 t3 true t3.dealers _ = outputsP P0 t3 true t3.dealers _ + outputsP P0 t3 true t3.dealers _
    rw [← map_add]
    congr 1
    funext d
    by_cases hd3 : d = s3
    · subst hd3
      simp only [if_true, show s3 ≠ s0 by decide, if_false, Pi.add_apply, add_zero]
      rfl
    · by_cases hu : t3.Unseeded true d s3
      · have hM : moved3 s3 true d = if d = s0 then Pi.single 0 ((1, 0) : Twin) else 0 := by
          simp only [moved3, Fin.ext_iff, show s3.val = 3 from rfl, show s0.val = 0 from rfl, true_and, and_true]
        simp only [hd3, if_false, hu, if_true, Pi.add_apply, heldT, honestT, hM]
        abel
      · have hd0 : d ≠ s0 := fun h => hu (h ▸ unseeded_03)
        simp only [hd3, if_false, hu, hd0, Pi.add_apply, add_zero]
        rfl
  · have hm : heldT T j = honestT T j := by
      simp only [heldT, honestT, moved3, hj, and_false, if_false, add_zero]
    rw [hm]
    simp [bump, hj]

theorem bumpE_zero : (bumpE 0).1 = 1 := by
  unfold bumpE Plan.outputs
  rw [dealers3]
  simp [cut, P0, s0, s1, s2, Plan.count, t3]

theorem unsound_at (T : Table G3) (w : World G3) (d : Transcript G3) (ht : d.task = t3) (hh : ∀ j, w.holds d j = heldT T j) :
    ¬ w.Sound ρ0 d := by
  obtain ⟨c0, hc⟩ := honest_curve T
  refine unsound_of_bump w d ht c0 bumpE (by rw [bumpE_zero]; exact one_ne_zero) fun j => ?_
  show (ρ0 d.task).points d.task j (w.holds d j) true = _
  rw [hh j, ht]
  show P0.points t3 j (heldT T j) true = _
  rw [held_bump, hc j]
end MoulinHelped.Ablation.Game.Fit

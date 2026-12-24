import MoulinHelped.Witness.Controls.RunFitOk
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def bump (e : Vals) (j : Party G3) : Vals := if j.val = 3 then e else 0

theorem curve_one_zero (c : ℕ → Vals) (e : ℕ) : curve 1 c e 0 = c 0 0 + (e : Twin) * c 1 0 := by
  simp [curve, Finset.sum_range_succ]

theorem off_line (c0 : ℕ → Vals) (e : Vals) (he : (e 0).1 ≠ 0) :
    ¬ ∃ c : ℕ → Vals, ∀ j : Party G3, curve 1 c0 (G3.point j) + bump e j = curve 1 c (G3.point j) := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun v : Vals => (v 0).1) (hc ⟨0, by decide⟩)
  have h1 := congrArg (fun v : Vals => (v 0).1) (hc ⟨1, by decide⟩)
  have h3 := congrArg (fun v : Vals => (v 0).1) (hc ⟨3, by decide⟩)
  simp only [bump, Pi.add_apply, curve_one_zero, G3] at h0 h1 h3
  simp at h0 h1 h3
  exact he (by linear_combination h3 - 3 * h1 + 2 * h0)

theorem unsound_of_bump (w : World G3) (d : Transcript G3) (ht : d.task = t3) (c0 : ℕ → Vals) (e : Vals) (he : (e 0).1 ≠ 0)
    (hp : ∀ j, w.points ρ0 d true j = curve 1 c0 (G3.point j) + bump e j) : ¬ w.Sound ρ0 d := by
  intro hs
  obtain ⟨c, hc⟩ := (hs.1 (by rw [ht]; rfl) (by rw [ht]; rfl)).1 true
  refine off_line c0 e he ⟨c, fun j => ?_⟩
  rw [← hp j]
  have hj : j ∈ d.task.dealtTo true := by rw [ht]; simp [Task.dealtTo, t3, Task.receivers, Task.parties, G3_on_zero]
  have hf : d.task.f = 1 := by rw [ht]; rfl
  have hC : j ∉ G3.corrupt := Finset.notMem_empty j
  rw [hc j hj hC, hf]
end MoulinHelped.Ablation.Game.Fit

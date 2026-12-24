import Ml87.Glaze.Common.KeyOnly.Proof.Top
-- A copy of `Common.KeyOnly.Proof.Halves`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The first and the last step on their own: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
theorem halves : Halves := by
  intro F C χ A v N w hε light sends bounds n
  refine ⟨near_bare C A (p := fun b => if b then written F C A else game F C A) false (fun b g => ?_)
    (some_key.map (·, F.start, [])) (profile_relaying C (toRedraw F C).last) (steps_relaying C light.step _ fun a s =>
      (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε sends bounds, ?_⟩
  · cases b
    · exact played_false ..
    · exact played_true ..
  have h := Whole.lift (fun _ : Bytes => unif Out) (simulated F χ A) (forging F χ A) (clashing F χ A) (looping χ) 1 0 fun g => by
    rw [one_mul, add_zero, fixed_forging, fixed_clashing, fixed_looping, ← mean_add, ← mean_add]
    simp only [simulated, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true]
    exact mean_mono _ fun k _ => sim_le F A g k.pub
  simp only [← Ladder.law_eq_lazy, one_mul, add_zero] at h
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩, law_top _⟩) h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩) (law_top _), ENNReal.toReal_add (law_top _) (law_top _)] at h
  have clash := clash_le A χ (F.simStart, [], fun _ => none) (simHost F) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl
    (spends_simHost light.sim) sends bounds
  rw [← forging_eq]
  exact h.trans (add_le_add (add_le_add_right clash _) (looping_le (χ := χ)))
end Common.KeyOnly

import Freshet.Dealing.Proof.Naming
/-! # The second layer of the reduction, for each test at the end of the views game -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- A test at the end of the views game: it reads the verdict on the finalization, the last state and the block. -/
abbrev Test (G : Setting) := Prop → Views.State G.views → Bytes → Prop
/-- The chance of the test `W` on the steps `step`. -/
def tested (step : Rho × Mat → (m : VMove G) → Views.State G.views → Views.O G.views (m.Reply × Views.State G.views))
    (W : Test G) (𝔅 : Views.Adversary G.views) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (lawWith (under Naming.roV (step a)) (𝔅 a) (.empty, fun _ => none)) fun r =>
    mean (lawWith Naming.roV (Views.valid a r.2.1 r.1) r.2.2) fun o => ind (W o.1 r.2.1 r.1.M)
theorem tested_le_one (step) (W : Test G) (𝔅) : tested step W 𝔅 ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
theorem chance_eq_tested (few : Views.State G.views → Bytes → Prop) (𝔅 : Views.Adversary G.views) :
    Views.chance G.views few 𝔅 = (tested (Views.step G.views) (fun ok s M => ok ∧ few s M) 𝔅).toReal := by
  unfold Views.chance Views.game tested
  rw [Naming.lazy_true, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure]
theorem tested_not (step) (W : Test G) (𝔅) :
    tested step W 𝔅 + tested step (fun ok s M => ¬ W ok s M) 𝔅 = 1 := by
  unfold tested
  simp only [← mean_add, ind_add_ind_not, mean_const]

open Naming in
/-- **The second layer**, for each test. -/
theorem tested_naming (W : Test G) (𝔅 : Views.Adversary G.views) (n : ℕ) (hn : ∀ a, (𝔅 a).Calls drawsDigest n) :
    tested bareStep W 𝔅 ≤ tested (Views.step G.views) W (behind 𝔅) + n * (n * (1 / 2 ^ 512)) := by
  unfold tested
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  unfold behind
  rw [mean_lawWith_map, mean_lawWith_serve]
  have c := Coupled.run (Inv := Inv n) (c := fun x => (drawsDigest x).toNat) (κ := 1) (δ := n * (1 / 2 ^ 512)) le_rfl
    (fun x u u' m hx h => by rw [one_pow]; exact move_step (a := a) x u u' hx h) (Prog.Spent.of_calls (hn a)) inv_start
  rw [one_pow] at c
  have := c (fun r => mean (lawWith roV (Views.valid a r.2.1 r.1) r.2.2) fun o => ind (W o.1 r.2.1 r.1.M))
    (fun r => mean (lawWith roV (Views.valid a r.2.2.1 r.1) r.2.2.2) fun o => ind (W o.1 r.2.2.1 r.1.M))
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun r r' ⟨e1, m, i⟩ => by
    have q := run_quiet i.tabs (valid_quiet (a := a) (s := r.2.1) r.1)
      (fun o => ind (W o.1 r.2.1 r.1.M)) (fun o => ind (W o.1 r.2.1 r.1.M))
      (fun _ => ind_le_one _) fun o o' e => by rw [e.1]
    rw [one_mul, add_zero] at q
    rw [← e1, ← i.same]
    exact q
  rwa [one_mul] at this
end Freshet.Dealing

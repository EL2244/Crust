import MoulinUnaided.Carries.Proof.Honest.CtlRun
import MoulinUnaided.Carries.Proof.Honest.Decl
import MoulinUnaided.Proof.EngineWitness.CtlNeed
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (D : Scene G)

variable {X j D} {n : Test} (hR : RangedOf) (hOk : D.Ok j) (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new)
  (hlane : ∀ τ c cu gm, (X.s6C j { τ with x.cu := cu, x.gm := gm } c D).lane = (X.s6C j τ c D).lane) {A : Coins G → Prop}
  (hfine : ∀ τ c, τ.Ranged j → A c → τ.GoesC (X.s6C j τ c D) j (challenge c.2.2) → X.FineC j τ c D {n} ∧
    let kept := X.keptC j τ c D; let y := X.logC j τ D
    ∃ r ∈ y.2.2, D.Reads j y.1 y.2.1 r ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept)
include hR hl hj hfine in
theorem Plot.geC : mean (lawD false (taped j)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if A c then (if τ.GoesC (X.s6C j τ c D) j (challenge c.2.2) then 1 else 0) else 0) ≤
      unsound D j (copyC {n} D j) (X.hubC j) (X.start D) := by
  unfold unsound copyC
  rw [flows_logged, Moulin.Base.mean_map, liftM_eq, run_lift_bind, flows_quiet_bind _ (quiet_taped j), Moulin.Base.mean_bind]
  refine Moulin.Base.mean_mono _ fun τ hτ => ?_
  rw [liftM_eq, run_lift_bind, flows_quiet_bind _ (Quiet.unif _), Moulin.Base.mean_bind, lawD_unif, ← mean_diagonal]
  refine Moulin.Base.mean_mono _ fun c _ => ?_
  split_ifs with ha hc
  · obtain ⟨fine, ev⟩ := hfine τ (picked c) (hR G j τ hτ) ha hc
    obtain ⟨u, hu⟩ := X.playsC j τ D hl hj {n} c (hR G j τ hτ).pad fine
    rw [hu, Moulin.Base.mean_pure, if_pos ⟨_, rfl, _, rfl, ev⟩]
  all_goals exact zero_le
include hR hOk hl hj hlane hfine
theorem Plot.needsC (hA : ∀ c, A c) (hlong : long false D.s ≤ 1 / 8) :
    1 / 2 + long false D.s ≤ unsound D j (copyC {n} D j) (X.hubC j) (X.start D) := by
  refine (half_le (sum_one _ _ _) (declinesOnC j hOk.2.2.1 (sc := fun τ c => X.s6C j τ c D)
    (fun τ c => ⟨rfl, rfl, rfl, rfl, fun cu gm => hlane τ c cu gm⟩) (·.2.2)) hlong).trans ?_
  simpa only [hA, if_true] using Plot.geC hR hl hj hfine
theorem Plot.needs_plusC (hA : A = fun c => c.2.2.2 = fun _ => false) (hlong : long false D.s ≤ 1 / 2 ^ 40) :
    1 / 2 ^ 33 + long false D.s ≤ unsound D j (copyC {n} D j) (X.hubC j) (X.start D) := by
  subst hA
  refine (tiny_le (sum_one _ _ _) (declinesOnC j hOk.2.2.1 (sc := fun τ c => X.s6C j τ (plus c) D)
    (fun τ c => ⟨rfl, rfl, rfl, rfl, fun cu gm => hlane τ _ cu gm⟩) fun c => (plus c).2.2) hlong).trans
    (le_trans (le_of_eq ?_) (Plot.geC hR hl hj hfine))
  rw [← Moulin.Base.mean_mul]
  exact Moulin.Base.mean_congr _ fun τ _ => (mean_plus (fun _ => propDecidable _) fun c : Coins G =>
    if τ.GoesC (X.s6C j τ c D) j (challenge c.2.2) then 1 else 0).symm
end MoulinUnaided.Engine.Witness.Ctl

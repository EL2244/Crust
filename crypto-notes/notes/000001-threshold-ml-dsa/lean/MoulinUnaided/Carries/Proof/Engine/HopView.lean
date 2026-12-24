import Moulin.Proof.Engine.HopView
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {σ : Type}

structure ViewC (s : Crs G) (j : Party G) (V : Code G → ℝ≥0∞) : Prop where
  seat : ∀ own own', (∀ D, own D j = own' D j) → V own = V own'
  fail : V (fun _ _ _ => failure) = 0
  real : V coveredRealC = mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128)) fun v =>
    V (Scene.coveredC (coverReal s v))
  flat : V coveredFlatC = mean flatLaw fun u => V (Scene.coveredC (coverFlat u))
  staged : ∀ n, V (stagedC n) = stageMean n s j fun y => V (Scene.formedC y)

variable (h : Network G σ) (u : σ) (g : Kept G → σ → ℝ≥0∞) (D : Scene G) (j : Party G)
theorem worth_realC : worth true h (D.run j coveredRealC) u g =
    mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128)) fun v =>
      worth true h (D.run j (Scene.coveredC (coverReal D.s v))) u g := by
  simp only [worth_run, coveredRealC, liftM_eq, worth_quiet_bind _ _ _ (quiet_hards _), Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ (family _), law_family, law_hard]
  refine congrArg _ (funext fun v => congrArg _ (funext fun x => ?_))
  congr 2
attribute [local irreducible] flat
theorem worth_flatC : worth true h (D.run j coveredFlatC) u g =
    mean flatLaw fun v => worth true h (D.run j (Scene.coveredC (coverFlat v))) u g := by
  simp only [worth_run, coveredFlatC, liftM_eq, worth_quiet_bind _ _ _ Quiet.flat, Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ flat, law_flat]
  refine congrArg _ (funext fun v => congrArg _ (funext fun x => ?_))
  congr 2
theorem worth_stagedC (hj : j ∈ D.t.old) (n : ℕ) : worth true h (D.run j (stagedC n)) u g =
    stageMean n D.s j fun y => worth true h (D.run j (Scene.formedC y)) u g := by
  simp only [worth_run, stagedC, stageMean, liftM_eq, worth_quiet_bind _ _ _ (Quiet.secrets j _),
    worth_quiet_bind _ _ _ (quiet_hards _), worth_quiet_bind _ _ _ Quiet.flat, Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ (family _), lawD_eq _ flat, lawD_eq _ (secrets _ _), law_family, law_hard, law_flat]
  refine mean_secrets j _ _ fun w e hz => ?_
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  refine congrArg (fun y => worth true h.logged (Scene.formedC y D j _) _ _) ?_
  funext f
  rcases f with ((⟨i, c⟩ | g | _ | g | r | c) | k | r | r | g | p | l | p) <;> dsimp only [stage, Scene.plain]
  · by_cases hi : i = j
    · subst hi; simp only [if_true]
    · simp only [hi, if_false, hz i hi, mul_zero, sum_const_zero, add_zero, ite_self]
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by simp only [hz i hi, mul_zero, sum_const_zero]]
theorem view_worthC {s : Crs G} {π : Trapdoor G} (hD : D.Ok j) (hs : D.s = s.withTrapdoor π) :
    ViewC s j fun own => worth true h (D.run j own) u g := by
  obtain ⟨hj, hC⟩ := honest_of_ok hD
  refine ⟨fun own own' ho => ?_, ?_, ?_, worth_flatC h u g D j, fun n => ?_⟩
  · simp only [worth_scene_run, ho]
  · simp only [worth_scene_run, worth_quiet_bind _ _ _ (Quiet.drawn j), worth_failure, Base.mean_const]
  · rw [worth_realC, hs]; rfl
  · have hW : (s.withTrapdoor π).W j = s.W j := funext fun g => funext fun i => if_neg fun hc => hC hc.1
    rw [worth_stagedC h u g D j hj, hs]
    unfold stageMean stage
    simp only [hW]; rfl
end Moulin.Engine.Hop

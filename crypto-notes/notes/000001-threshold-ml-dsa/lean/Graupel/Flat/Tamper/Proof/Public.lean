import Common.Threshold.Main
import Graupel.Flat.Tamper.Statement.Claim
/-! # Flat Graupel after a choice and a change: the public counts come no later than the release -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Common Common.Threshold
theorem le_and {Q : Type} {R : Q → Type} {p q : Prog Q R Prop} (h : p.Le q) (a b : Prop) :
    ((fun w => a ∧ b ∧ w) <$> p).Le ((fun w => a ∧ b ∧ w) <$> q) := by
  by_cases e : a ∧ b
  · rw [show (fun w => a ∧ b ∧ w) = id from funext fun w => propext ⟨(·.2.2), fun x => ⟨e.1, e.2, x⟩⟩, id_map, id_map]
    exact h
  intro σ h s
  refine le_of_eq_of_le ?_ zero_le
  rw [Prog.map_eq, lawWith_bind, PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun x => mul_eq_zero_of_right _ ?_
  rw [lawWith, PMF.toOuterMeasure_pure_apply, if_neg fun u => e ⟨u.1, u.2.1⟩]
theorem public_counts : PublicCounts := fun _ F T N C win m => by
  have a f g : ((model F T N).unreleased 4 f g).Le (goal F T N f g) :=
    Prog.Le.bind fun v => Prog.Le.ret fun ⟨h, n⟩ => ⟨h, fun y _ => n y⟩
  have b f g : ((model F T N).unanswered 4 f g).Le ((model F T N).unreleased 4 f g) := (model F T N).forged_le
    (fun w f hp n => ⟨hp, fun y => Model.New.mono _ w (fun c r e => Log.Released.answered w e) n⟩) f g
  have c f g : ((model F T N).unapproved 4 f g).Le ((model F T N).unanswered 4 f g) := (model F T N).forged_le
    (fun w f hp n => ⟨hp, (Model.New.mono _ w (fun c r e => Log.Answered.approved w e) n).tighten⟩) f g
  have d f g : (unpadded F T N f g).Le (goal F T N f g) := Prog.Le.bind fun v => Prog.Le.ret fun ⟨h, n⟩ =>
    ⟨h, fun y _ => Model.New.mono _ _ (fun c r e => ⟨y, rfl, rfl, e⟩) (n y.lock y.response)⟩
  have le f g : (win f g).Le (goal F T N f g) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [d f g, a f g, (b f g).trans (a f g), (c f g).trans ((b f g).trans (a f g))]
  exact ⟨fun _ => Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => le_and (le _ _) _ _),
    fun _ _ => Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => le_and (le _ _) _ _)⟩
end Graupel.Flat.Tamper

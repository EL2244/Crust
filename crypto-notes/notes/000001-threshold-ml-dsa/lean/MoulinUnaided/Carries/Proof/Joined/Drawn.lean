import MoulinUnaided.Carries.Proof.EngineTops
import MoulinUnaided.Proof.Joined.Drawn
/-! # The engine's theorem for the functionality with an explicit sampler -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs

section
variable {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
  (e : ∀ x w, (h x w).Same (K.answer x w))
include e
theorem real_eqC (ρ A) : (Engine.After.realC { K with answer := h } ρ).chance A = (K.realC ρ).chance A := by
  have a (x w) : (Engine.After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, Engine.After.realC, Engine.After.underC, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem total_monoC {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : totalC Q n A x ≤ totalC Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toSchemeC (hG : Gives) (hT : Translates) : ToSchemeC := fun Q Z C R n A ok => by
  have e := drawn_same (Q := Q) (R := R) hG ok
  have := engine_realizes_drawnC _ _ _ (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  exact ((real_eqC (after Q Z C R) _ e ..).symm.trans_le this).trans
    (total_monoC ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)))
theorem toSignerC (hS : ToSchemeC) (hO : Online) : ToSignerC := fun Q Z C R n A ok hn =>
  (hS Q Z C R n A ok).trans (total_monoC (hO Q C (reduceC Q n A) hn))
end MoulinUnaided.Joined

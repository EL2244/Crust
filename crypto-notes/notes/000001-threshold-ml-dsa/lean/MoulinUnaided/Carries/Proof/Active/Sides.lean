import MoulinUnaided.Carries.Proof.Active.Top
import MoulinUnaided.Proof.Active.Sides
/-! # The side of a stream is that of its reader -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools keyFor seat)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)}

attribute [local irreducible] readGame in
theorem sides_fitC (hR : Readers) (hF : EngineWire.ForgetsC) : OwnSideC := fun Q Z C R T L n K₀ X κ σ A => by
  refine (Prog.Calls.or (read_fitsC hF (upwardC A) fun w => Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0))
    ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le ?_
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
  rintro (((z | y | ⟨i, x⟩) | y) | ⟨i, h, x⟩) m
  · cases m
  · cases m
  · exact Bool.or_eq_true_iff.2 (.inl (decide_eq_true fun c => of_decide_eq_true m (owns_early c.2)))
  · cases m
  · refine Bool.or_eq_true_iff.2 (.inr (decide_eq_true fun ⟨eh, _, c⟩ => of_decide_eq_true m fun k hk => ?_))
    obtain rfl : h = T.suite.handle x.2.1 x.2.2.1 x := eh
    obtain rfl | rfl : i = some x.2.1 ∨ i = some x.2.2.1 := c <;> refine owns_later ?_ hk
    · exact (le_total x.2.1 x.2.2.1).imp (min_eq_left · |>.symm) (max_eq_left · |>.symm)
    · exact (le_total x.2.2.1 x.2.1).imp (min_eq_right · |>.symm) (max_eq_right · |>.symm)
end MoulinUnaided.Active

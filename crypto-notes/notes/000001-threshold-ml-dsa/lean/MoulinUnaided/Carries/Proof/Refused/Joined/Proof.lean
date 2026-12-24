import MoulinUnaided.Carries.Proof.Joined.Counts
import MoulinUnaided.Carries.Proof.Refused.Engine.Transfer
import MoulinUnaided.Refused.Joined.Proof
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem total_monoBornC {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.totalC Q n A x ≤ Refused.totalC Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toSchemeBornC (hG : Gives) (hT : Refused.Translates) : Refused.ToSchemeC := fun Q Z C R n A ok => by
  have e := drawn_sameBorn (Q := Q) (R := R) hG ok
  have := engine_realizes_drawnC.ending _ (Refused.last Q Z C R) (draw Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (draw_right hG ok)
  exact ((real_eqC (Refused.after Q Z C R) _ e ..).symm.trans_le this).trans
    (total_monoBornC ((ideal_eq (Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)))
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
open Moulin.Engine (Rules Crs Face Mid Top Mode World advance inTop family below trapdoor crs hybridC)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] crs trapdoor Engine.answerC Engine.answer layout names
attribute [local irreducible] reduceC Law.Calls
theorem secureBornC (hS : Refused.ToSchemeC) (hC : MoulinUnaided.Refused.Secure) : Refused.SecureC := fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 => by
  have c := countedC Q Z C R n A k M h3 h4
  have s := hC Q C (reduceC Q n A) α k M ⟨h1, h2, c.1, c.2, h5⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_monoBornC s.1), (hS Q Z C R n A ok).trans (total_monoBornC s.2)⟩
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided
theorem joined_to_schemeBornC : Joined.Refused.ToSchemeC := Joined.toSchemeBornC engine_gives joined_translatesBorn
theorem joined_secureBornC : Joined.Refused.SecureC := Joined.secureBornC joined_to_schemeBornC (composesBorn Moulin.IdealSigner.secure_classical)
end MoulinUnaided
end

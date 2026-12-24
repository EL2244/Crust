import NistP.Small.Across.QuietMachine
import NistP.Small.Across.Main
/-! # The work area after a call on secrets, over the machine of the model -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge Text
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As entry stack call} {C : Curve} {D R} {X : Format C.p} {free symbol rest P a n control place Y}

def Clears.text (_ : Clears C D symbol free rest P a n) : Program := P

/-- STATUS: if the calls of symbol are runs of a machine that is proved and wipes, at places that do not depend on secrets, then the work area after the call, the machine's memory included,
depends on d, k and the digest only through the status. -/
theorem Clears.crossed (M : Assembly env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place)
    (h : Foreign env p entry stack As symbol (rest.toList.map .int) control place Y) (s : Clears C D symbol free rest P a n) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false := by
  obtain ⟨f, J, c, l, d⟩ := foreign_quiet M S bl h
  obtain ⟨r, s⟩ := s
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at r
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := r
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup symbol = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine forgets_from new r3 (fun x m v m' k e => ?_) (fun _ _ _ _ e => (strict_named e).own) r4 (s R X _ f J control (strict_obeys c l).1 (strict_obeys c l).2)
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := quiet_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  exact ⟨d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q, q.clean k⟩

/-- STATUS: witness: one place for all calls is blind. -/
theorem blind_const (z) : Blind D fun _ => z := fun _ _ _ _ _ _ _ _ _ => rfl

end NistP.Small.Across

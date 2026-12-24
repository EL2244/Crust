import NistP.Small.Across.Backward
import NistP.Small.Across.Machine
import NistP.Small.Across.Names
import NistP.Small.Across.Stands
/-! # The functions of fastp.h over the machine of the model -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge Text
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As entry stack call} {C : Curve} {D R} {X : Format C.p} {free symbol rest P a n control place Y}

theorem runs_of {a n} (h : n ≤ D.form.size) : ∀ e ∈ runsFor D a n, e.1 ∈ reach D ∧ e.2 = D.runOf e.1 := fun e he => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_filter.1 he).1
  refine ⟨reach_of ?_, rfl⟩
  simp only [used, Dump.numbers, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1] at hi ⊢
  omega

/-- The text of which a case speaks -/
def Stands.text (_ : Stands C D R X symbol free rest P a n) : Program := P
def Drops.text {but} (_ : Drops C D symbol free rest P a n but) : Program := P

/-- What both theorems below need: functions outside that obey, under which the stand-in does what the foreign call does. -/
theorem across (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol (rest.toList.map .int) control place Y) (r : ready D symbol P a n) :
    ∃ Z f J, Obeys Z C D R X f ∧ Leaves Z D J control ∧ P.funcs.lookup symbol = none ∧ P.funcs.all (avoids own ·.2.body) ∧ own (Text.entry D a n).name = false ∧ (∀ g x m r, Z g x m = some r → own g) ∧
      ∀ x m v m', Clean own m → Edge.Ran (P.with symbol (stand (runsFor D a (min n D.form.size)) free rest)) Z symbol x m v m' → Y symbol x m = some (v, m') ∧ Plain own v ∧ Clean own m' := by
  obtain ⟨f, J, c, l, d⟩ := foreign_does M h
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at r
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := r
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup symbol = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine ⟨strict D f J control, f, J, (strict_obeys c l).1, (strict_obeys c l).2, new, r3, r4, fun _ _ _ _ e => (strict_named e).own, fun x m v m' k e => ?_⟩
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  exact ⟨d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q, q.clean k⟩

/-- STATUS: a text that answers with the stand-in answers without it, if the calls of symbol are runs of a machine that is proved. -/
theorem Stands.crossed (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Stands C D R X symbol free rest P a n) : AnswersFrom Y C D X P a n :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across M h s.1
  answers_from new code same named nm (s.2 Z f J control o l)

/-- STATUS: and what it forgets with the stand-in, outside the words of but, it forgets without it. -/
theorem Drops.crossed {but} (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Drops C D symbol free rest P a n but) : ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across M h s.1
  forgets_from new code same named nm (s.2 R X Z f J control o l)

end NistP.Small.Across

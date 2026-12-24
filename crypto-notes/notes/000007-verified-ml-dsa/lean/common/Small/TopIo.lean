import Small.Ir
/-! Code that does not call the shell does not depend on io. -/
open MlDsa MlDsa.Processor
namespace Small.Ir
open Lang

theorem exec_io {E : Env} {io : Nat} (hP : ∀ f k, E.P f ≠ some (.out k)) (en : Fn → Nat → St → Out) (fp frame : Nat) (c : Code) :
    exec { E with io := io } en fp frame c = exec E en fp frame c := by
  induction c with
  | skip | exit | zero | ins => rfl
  | seq a b iha ihb | ite _ _ _ a b iha ihb => funext s; simp only [exec, iha, ihb]
  | loop i hi step body ih => funext s; simp only [exec, ih]
  | call f args dst =>
    funext s
    simp only [exec]
    cases e : E.P f with
    | none => rfl
    | some g =>
      cases g with
      | out k => exact absurd e (hP f k)
      | _ => rfl
theorem run_io {E : Env} {io : Nat} (hP : ∀ f k, E.P f ≠ some (.out k)) (d : Nat) : run { E with io := io } d = run E d := by
  induction d with
  | zero => rfl
  | succ d ih => funext q fp s; simp only [run, ih, exec_io hP]

end Small.Ir

import NistP.Small.Across.Stands
/-! # Two symbols, each with a stand-in for its own programs (statement of a step) -/
namespace NistP.Small.Across
open NistP.Edge Text

/-- As `spanning`, for the calls of fastp_run_open384 -/
def opening : Code → Code
  | .call f@(.fn "fastp_run_open384") (.arg p (.arg m@(.narrow x _) (.arg t (.arg a (.arg b (.arg o .nil)))))) => .call f (.arg p (.arg m (.arg t (.arg a (.arg b (.arg o (.arg (.span x) .nil)))))))
  | .cast s t a => .cast s t (opening a)
  | .seq a b => .seq (opening a) (opening b)
  | .ite c a b => .ite (opening c) (opening a) (opening b)
  | .loop a b => .loop (opening a) (opening b)
  | .scope x n k b => .scope x n k (opening b)
  | .set x a => .set x (opening a)
  | .ret a => .ret (opening a)
  | c => c
def opened (P : Program) : Program := { P with funcs := P.funcs.map fun f => (f.1, { f.2 with body := opening f.2.body }) }

/-- END 1 alone is not called: no word has the value that it asks of PACE. -/
@[reducible] def Paces.unwiped (Q : Paces) : Paces :=
  { Q with of r := if r.secret && r.prog == [256] then [2 ^ 64] else Q.of r, some r := by split; exacts [nofun, Q.some r], pieces D l := Q.pieces D l }

variable [Routines] [Paces]
/-- The stand-in for the runs of function a that open (o), or that do not -/
def standFor (D : Dump) (free : List ℕ) (rest : Option ℕ) (a n : ℕ) (o : Bool) : Func := stand ((runsFor D a (min n D.form.size)).filter (·.2.opens == o)) free rest
def readyTwo (D : Dump) (s s' : String) (free : List ℕ) (rest : Option ℕ) (P : Program) (a n : ℕ) : Bool :=
  let runs (o : Bool) := (runsFor D a (min n D.form.size)).filter (·.2.opens == o)
  fine (runs false) && fine (runs true) && unnamed (P.with s' (standFor D free rest a n true)) s (runs false) && unnamed (P.with s (standFor D free rest a n false)) s' (runs true) &&
    P.funcs.all (avoids own ·.2.body) && !own (entry D a n).name && P.data.all (·.2.all fun | .val _ (.fn f) => !own f | _ => true)

/-- P answers where s knows only the programs that do not open, and s' only those that do. -/
def StandsTwo (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (s s' : String) (free : List ℕ) (rest : Option ℕ) (P : Program) (a n : ℕ) : Prop :=
  readyTwo D s s' free rest P a n ∧ AnswersOver C D R X ((P.with s (standFor D free rest a n false)).with s' (standFor D free rest a n true)) a n

end NistP.Small.Across

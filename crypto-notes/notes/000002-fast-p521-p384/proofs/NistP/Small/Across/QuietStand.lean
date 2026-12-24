import NistP.Small.Across.Stands
/-! # The stand-in that keeps secrets from what a run leaves (statement of a step) -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open NistP.Edge Text

def zeros (k n : ℕ) : Code := .fill (at' 7 (8 * k)) (.num 0) (.num (8 * n))
/-- Before a program on secrets is asked what it leaves, its inputs, the cells that it reads and the old output become zeros. -/
def hide (i : ℕ) (r : Run) : Code := if r.secret && i < 100 then
  seqs (zeros 0 r.nArg :: zeros (r.nArg + 1 + memoryWords) (cellsOf r.out) :: (Text.spans r.memIn).map fun e => zeros (r.nArg + 1 + e.1) e.2) else .unset

def performQuiet (i : ℕ) (r : Run) (free : List ℕ) : Code := .seq (demands r free) <| within r <| seqs (
  [gathers r, .set 10 (calls s!"fastp_machine{i}" [.get 7, .get 8]), hide i r, calls s!"fastp_left{i}" [.get 7, .get 9]] ++
  (Text.spans (kept r free)).map (fun e => move 9 (8 * e.1) 1 (8 * e.1) (8 * e.2)) ++
  (placed (Text.spans r.memOut) (cellsOf r.out)).map (fun e => move 9 (8 * e.1) 8 (8 * e.2.1) (8 * e.2.2)) ++
  [move 1 0 9 0 (8 * memoryWords), unpack 5 8 r.out, .ret (.get 10)])

def quiet (runs : List (ℕ × Run)) (free : List ℕ) (rest : Option ℕ) : Func :=
  ⟨if rest.isSome then 7 else 6, 11, seqs (rest.toList.map (fun n => must (.bin .eq u64 (.get 6) (.num n))) ++
    ifProgram [256] (wipe (runs.headD default).1 (runs.headD default).2 free) :: runs.map (fun x => ifProgram x.2.prog (performQuiet x.1 x.2 free)) ++ [.stop])⟩

/-- With this stand-in P forgets d, k and the digest in all of the work area. -/
def Clears (C : Curve) (D : Dump) (symbol : String) (free : List ℕ) (rest : Option ℕ) (P : Program) (a n : ℕ) : Prop :=
  ready D symbol P a n ∧ ∀ R (X : Format C.p) Y f J control, Obeys Y C D R X f → Leaves Y D J control →
    Forgets (P.with symbol (quiet (runsFor D a (min n D.form.size)) free rest)) Y (entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false

end NistP.Small.Across

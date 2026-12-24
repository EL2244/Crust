import NistP.Edge.Sym.Check
/-!
# The check of a whole file
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

def atomB (t : Trie Nat) : Atom → Nat
  | .c v => v.toNat
  | .n i => (t.get i).getD top

def stmtB (call : Nat → Nat → Nat) (t : Trie Nat) : Stmt → Nat
  | .op .and a b _ => min (atomB t a) (atomB t b)
  | .op .mux _ a b => max (atomB t a) (atomB t b)
  | .op (.tern 202) _ a b => ones (max (atomB t a) (atomB t b))
  | .cat [⟨a, 0, _⟩] => atomB t a
  | .app f _ (k + 1) => call f k
  | _ => top

def bodyB (call : Nat → Nat → Nat) : List Stmt → Nat → Trie Nat → Trie Nat
  | [], _, t => t
  | s :: r, i, t => bodyB call r (i + s.width) (bif Nat.beq s.width 0 then t else t.set (i + s.width - 1) (stmtB call t s))

/-- A bound of result `j` of function `f`. -/
def fnB (T : Table) : Nat → Nat → Nat → Nat
  | 0, _, _ => top
  | n + 1, f, j =>
    match fnAt T f with
    | some g => bif wfBody g.nIn g.body then atomB (bodyB (fnB T n) g.body g.nIn .nil) (g.outs.getD j (.c 0)) else top
    | none => top

def small (T : Table) (u : Sum) : Bool := !u.ret || Nat.blt (fnB T 3 u.id (nOut u.objs u.params)) (2 ^ 31)

/-- All jobs pass, with the functions that the table leaves open filled in; the values of `pubs` are below `2 ^ 31`. -/
def checkAll (P : Program) (rules : List Rule) (code : Table) (jobs : List Job) (pubs : List Sum) : Bool :=
  let B : Base := { funcs := P.funcs, globs := globsOf P.data 0, rules, fuel := 100000 }
  let T := fillIn B code [] jobs
  wfTable 0 T && checkJobs B T [] jobs && pubs.all fun u => jobs.any (·.sum == u) && small T u

end NistP.Edge.Sym

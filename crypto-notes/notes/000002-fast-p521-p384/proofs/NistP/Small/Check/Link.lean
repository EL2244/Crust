import Isa.IR
/-! # One function after another (not trusted: Small/Link.lean) -/
namespace NistP.Small
open Isa

def moveAtom (ins : Array Atom) (off : Nat) : Atom → Atom
  | .c v => .c v
  | .n i => if i < ins.size then ins.getD i (.c 0) else .n (i - ins.size + off)

def moveStmt (t : Atom → Atom) : Stmt → Stmt
  | .op o a b c => .op o (t a) (t b) (t c)
  | .cat l => .cat (l.map fun s => { s with src := t s.src })
  | .sel x l => .sel (t x) (l.map t)
  | .app f l k => .app f (l.map t) k
  | .assert a => .assert (t a)

def size (f : Fn) : Nat := f.nIn + (f.body.map (·.width)).sum

/-- g on the results of f. -/
def link (f g : Fn) : Fn :=
  let t := moveAtom ((Array.range g.nIn).map (f.outs.toArray.getD · (.c 0))) (size f)
  ⟨f.nIn, f.body ++ g.body.map (moveStmt t), g.outs.map t⟩

def fine (f : Fn) : Bool := wfBody f.nIn f.body && f.outs.all (·.lt (size f))

/-- Arguments from the places l, then the function. -/
def wired (n : Nat) (l : List Atom) : Fn := ⟨n, [], l⟩

/-- f, with its first k inputs handed on behind its results. -/
def keeping (f : Fn) (k : Nat) : Fn := ⟨f.nIn, f.body, f.outs ++ (List.range k).map .n⟩

end NistP.Small

import NistP.Edge.Core
/-! # Several C files as one program -/
namespace PQ.Port
open NistP.Edge

/-- Overflow of a division stays undefined. -/
def wrapTy : Op → Ty → Ty
  | .div, t | .mod, t => t
  | _, t => { t with wraps := true }

/-- The code with functions renamed by `ρ`, constant objects numbered from `o` on, and signed arithmetic that wraps around, as under `-fwrapv`. -/
def move (ρ : String → String) (o : Nat) : Code → Code
  | .fn f => .fn (ρ f)
  | .glob g => .glob (o + g)
  | .bin x t a b => .bin x (wrapTy x t) (move ρ o a) (move ρ o b)
  | .set x a => .set x (move ρ o a)
  | .cast s t a => .cast s t (move ρ o a)
  | .load n a => .load n (move ρ o a)
  | .alloca a => .alloca (move ρ o a)
  | .ret a => .ret (move ρ o a)
  | .step n t a b => .step n t (move ρ o a) (move ρ o b)
  | .narrow a b => .narrow (move ρ o a) (move ρ o b)
  | .store n a b => .store n (move ρ o a) (move ρ o b)
  | .scope x a n b => .scope x (move ρ o a) n (move ρ o b)
  | .seq a b => .seq (move ρ o a) (move ρ o b)
  | .loop a b => .loop (move ρ o a) (move ρ o b)
  | .call a b => .call (move ρ o a) (move ρ o b)
  | .arg a b => .arg (move ρ o a) (move ρ o b)
  | .copy x a b c => .copy x (move ρ o a) (move ρ o b) (move ρ o c)
  | .fill a b c => .fill (move ρ o a) (move ρ o b) (move ρ o c)
  | .ite a b c => .ite (move ρ o a) (move ρ o b) (move ρ o c)
  | .apart a b c d => .apart (move ρ o a) (move ρ o b) (move ρ o c) (move ρ o d)
  | c => c

/-- Functions of the file whose names do not start with `fastpq_` are private to it. -/
def linkName (file : String) (P : Program) (f : String) : String :=
  if (P.funcs.lookup f).isNone || "fastpq_".toList.isPrefixOf f.toList then f else file ++ "." ++ f

/-- The file `x` added to `L`. Its constant data follow those of `L`. -/
def append (L : Program) (x : String × Program) : Program :=
  ⟨(x.2.funcs.map fun e => (linkName x.1 x.2 e.1, { e.2 with body := move (linkName x.1 x.2) L.data.length e.2.body })) ++ L.funcs, L.data ++ x.2.data⟩

def link (top : Program) (files : List (String × Program)) : Program := files.foldl append top

/-- Each function is defined once, and the constant data hold numbers only. -/
def Distinct (P : Program) : Prop := (P.funcs.map (·.1)).Nodup ∧ ∀ d ∈ P.data, ∀ n v, .val n v ∈ d.2 → v.nat.isSome

end PQ.Port

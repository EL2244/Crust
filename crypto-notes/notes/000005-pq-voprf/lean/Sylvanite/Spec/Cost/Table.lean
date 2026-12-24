import Sylvanite.Spec.Cost.Machine
/-! The operations that a reduction's handlers use. The table code of code/reduce answers them. -/
namespace Sylvanite.Cost
open Final

inductive TOp
  | tick (n : ℕ)
  | word
  /-- The simulated hash function, and a second one that the adversary never sees. -/
  | hash (b : Bytes)
  | priv (b : Bytes)
  /-- Sets the hash of `b`; `undo` keeps it. -/
  | put (b : Bytes) (v : Block)
  /-- Remembers the table and empties the private one; `undo` goes back to the table remembered. -/
  | mark
  | undo

abbrev TOp.Ans : TOp → Type
  | .word => Word
  | .hash _ => Block
  | .priv _ => Block
  | .tick _ => Unit
  | .put .. => Unit
  | .mark => Unit
  | .undo => Unit

/-- Programs over the table operations and the oracles `X`. -/
abbrev Upper (X : Type) (RX : X → Type) := Comp (TOp ⊕ X) (SumR TOp.Ans RX)

namespace Upper
variable {X τ α : Type} {RX : X → Type}

def op (q : TOp) : Upper X RX q.Ans := Comp.ask (Q := TOp ⊕ X) (R := SumR TOp.Ans RX) (.inl q)
def call (x : X) : Upper X RX (RX x) := Comp.ask (Q := TOp ⊕ X) (R := SumR TOp.Ans RX) (.inr x)

/-- Code whose hashes are answered by `g`. -/
def lift (g : Bytes → Upper X RX Block) (c : Ticking α) : Upper X RX α :=
  c.subst fun
    | .inl n => op (.tick n)
    | .inr b => g b

/-- The machine that answers the table operations with `tab`, from the state `s`. -/
def machine (tab : ∀ q : TOp, τ → Machine X RX (q.Ans × τ)) (s : τ) (U : Upper X RX α) :
    Machine X RX (α × τ) :=
  U.sim (fun
    | .inl q, s => tab q s
    | .inr x, s => (·, s) <$> Comp.ask (Q := Op ⊕ X) (R := SumR Op.Ans RX) (.inr x)) s

end Upper
end Sylvanite.Cost

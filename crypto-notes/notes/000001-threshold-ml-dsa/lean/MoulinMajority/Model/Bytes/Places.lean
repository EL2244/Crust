import Common.Prog
/-! # Places of a program

A layer cannot keep a program in its state, since programs lie one universe above states. It keeps a node instead: the path
of draws and replies from the root, which stands for the rest of the program. As written each step computes the rest from
the root again, which is quadratic in the messages, while a real program keeps the continuation. The layer meeting of
Proof/Combined/MetLayer keeps the coordinator in this way. -/
open Common
noncomputable section
namespace MoulinMajority.OnBytes
variable {Q β : Type} {R : Q → Type}

/-- The paths from the root of a program. -/
def Node : Prog Q R β → Type
  | .ret _ => Unit
  | .draw (β := γ) _ g => Option ((b : γ) × Node (g b))
  | .ask x g => Option ((y : R x) × Node (g y))
/-- The empty path. -/
def Node.root : (p : Prog Q R β) → Node p
  | .ret _ => () | .draw .. => none | .ask .. => none
/-- What is left of the program after a path. -/
def Node.rest : (p : Prog Q R β) → Node p → Prog Q R β
  | .ret a, _ => .ret a
  | .draw q g, none => .draw q g
  | .draw _ g, some t => Node.rest (g t.1) t.2
  | .ask x g, none => .ask x g
  | .ask _ g, some t => Node.rest (g t.1) t.2
/-- One path after another. -/
def Node.below : (p : Prog Q R β) → (t : Node p) → Node (Node.rest p t) → Node p
  | .ret _, _, u => u
  | .draw _ _, none, u => u
  | .draw _ g, some t, u => some ⟨t.1, Node.below (g t.1) t.2 u⟩
  | .ask _ _, none, u => u
  | .ask _ g, some t, u => some ⟨t.1, Node.below (g t.1) t.2 u⟩
theorem Node.rest_root (p : Prog Q R β) : Node.rest p (Node.root p) = p := by cases p <;> rfl
theorem Node.rest_below (p : Prog Q R β) (t : Node p) (u : Node (Node.rest p t)) :
    Node.rest p (Node.below p t u) = Node.rest (Node.rest p t) u := by
  induction p with
  | ret a => rfl
  | draw q g ih => rcases t with _ | t; rfl; exact ih t.1 t.2 u
  | ask x g ih => rcases t with _ | t; rfl; exact ih t.1 t.2 u
end MoulinMajority.OnBytes

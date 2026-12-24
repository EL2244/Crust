import Rep3.Spec.Simulator
/-!
# Theorem `thm:rep3`: the three-party protocol realises the box

The proof is in `Rep3/Protocol/Main.lean`. Any one party, or none, is corrupt. The environment chooses, through the identifier with which
each honest party joins, which of any family of valid listings and settings it runs. `Choice.Valid` also asks that each check be laid out
as steps V1 to V5 describe (`Plan.Valid`); `Plans.lean` shows that this can be met for every valid listing. `Completeness.lean` shows that
three honest parties with one identifier get their outputs, unless step V1 stops them, which is rare.

**Differences from the paper.**
* Every branch of a listing is finite. One bound `B` holds for the bits that any listing of the family reads from a stream. The error does not depend on it.
* The paper leaves open `g`, the bases of the fields, and the order of bits in a message or a stream. `Fields.lean` and `Party.lean` fix them.
* The simulator is not the printed one: it runs the honest parties on zero inputs. That it is efficient must be read from `Simulator.lean`.
* The environment is classical and unbounded.

**Stronger than the paper.** The box waits for all honest parties, and not only for those with an input. A private output may come at any
stage. If nobody is corrupt, only `σ₂` has to be uniform. The strings of the set-up are arbitrary, and the environment may know them.
-/
namespace Faest.Rep3.Three

def Secure : Prop := ∀ (P : Program) (choice : Bits → Choice) (B : Nat), (∀ ident, (choice ident).Valid P B) →
  Realises (protocol P.inputs choice) P (simulator P.inputs choice) B (170 / 2 ^ 128)

end Faest.Rep3.Three

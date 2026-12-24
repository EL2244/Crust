import Sylvanite.Spec.Math.Quantum.OpenDefs
import Sylvanite.Proof.Math.Quantum.Defs
/-!
Opening inputs lazily. Each input `c` has a group and, through its hash value, a point. A game
reveals points of groups, and asks, also in superposition, for the point of an input if it is
revealed. It cannot tell this from the game in which each reveal measures the database for an
input with that point, and only the inputs found so count as revealed.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The calls about revealed points. -/
inductive Gate (M : Reg Q) (G P : Type)
  | reveal (g : G) (a : P)
  | test (c : Q)
  | query (q : Query (fun _ : Q => Option P) M)

abbrev GateR {M : Reg Q} {G P : Type} : Gate M G P → Type
  | .reveal .. => Unit
  | .test _ => Option P
  | .query _ => Unit

/-- Games with these calls. They do not program the oracle. -/
abbrev GateGame (R : Q → Type) (M : Reg Q) (G P : Type) :=
  Comp ((Op R M ⊕ Q) ⊕ Gate M G P) (SumR (SumR OpR R) GateR)

variable {M : Reg Q} {G P α : Type}

/-- A query to a function of the hash value. -/
def Query.via {A : Type} (q : Query (fun _ : Q => A) M) (b : ∀ c, R c → A) : Query R M where
  at' := q.at'
  σ H := q.σ fun c => b c (H c)
  dom := q.dom
  reads H H' w h := q.reads _ _ w fun c hc => by rw [h c hc]
  keeps H w := q.keeps _ w

namespace Points
variable (X : Points R G P)

open Classical in
/-- The point of `c`, if it is revealed. -/
noncomputable def shown (rev : List (G × P)) (c : Q) (r : R c) : Option P :=
  if (X.grp c, X.pt c r) ∈ rev then some (X.pt c r) else none

def op (x : Op R M ⊕ AP R) : Game R M (SumR OpR APR x) :=
  Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) x

/-- The real game: the state lists the revealed points. -/
noncomputable def real : ∀ x : (Op R M ⊕ Q) ⊕ Gate M G P, List (G × P) →
    Game R M (SumR (SumR OpR R) GateR x × List (G × P))
  | .inl (.inl o), s => (·, s) <$> op (.inl o)
  | .inl (.inr q), s => (·, s) <$> op (.inr (.ask q))
  | .inr (.reveal g a), s => pure ((), (g, a) :: s)
  | .inr (.test c), s => (fun r : R c => (X.shown s c r, s)) <$> op (.inr (.ask c))
  | .inr (.query q), s => (·, s) <$> op (.inl (.query (q.via (X.shown s))))

def opX {β : Type} (x : (Op R M ⊕ AP R) ⊕ (Part R → β)) :
    GameX R M β (SumR (SumR OpR APR) (fun _ => β) x) :=
  Comp.ask (Q := (Op R M ⊕ AP R) ⊕ (Part R → β)) (R := SumR (SumR OpR APR) fun _ => β) x

/-- The ideal game: the state lists the open inputs with their points. -/
noncomputable def ideal : ∀ x : (Op R M ⊕ Q) ⊕ Gate M G P, List (Q × P) →
    GameX R M (Option Q) (SumR (SumR OpR R) GateR x × List (Q × P))
  | .inl (.inl o), s => (·, s) <$> opX (.inl (.inl o))
  | .inl (.inr q), s => (·, s) <$> opX (.inl (.inr (.ask q)))
  | .inr (.reveal g a), s =>
      (fun o : Option Q => ((), o.toList.map (·, a) ++ s)) <$> opX (.inr (X.find g a))
  | .inr (.test c), s => (fun _ : R c => (s.lookup c, s)) <$> opX (.inl (.inr (.ask c)))
  | .inr (.query q), s => (fun _ => ((), s)) <$>
      opX (.inl (.inl (.act (Instr.perm (q.σ fun c => s.lookup c)))))

/-- Counts the calls that touch the oracle. -/
def wT : (Op R M ⊕ Q) ⊕ Gate M G P → ℕ
  | .inl (.inl (.act _)) => 0
  | .inr (.reveal ..) => 0
  | _ => 1

def wN : (Op R M ⊕ Q) ⊕ Gate M G P → ℕ
  | .inr (.reveal ..) => 1
  | _ => 0

/-- The error of opening lazily, in amplitude. -/
noncomputable def openErr (T n : ℕ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  8 * T * rt (2 * n * ε) + 2 * T * rt (8 * (T + n) * ε)

noncomputable def realVal (c : GateGame R M G P α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  cval (c.sim X.real []) (fun o => g o.1) [] (start R M)

noncomputable def idealVal (c : GateGame R M G P α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  wp ((c.sim X.ideal []).sim coX []) (out fun o => g o.1.1) (start R M)

end Points
end Sylvanite.Quantum

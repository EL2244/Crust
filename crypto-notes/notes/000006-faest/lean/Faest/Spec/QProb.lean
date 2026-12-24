import Faest.Spec.Prob
/-!
# Quantum programs with a quantum-accessible random oracle

A quantum program has classical control, as a `Prog` has, and a quantum register with `d` basis states.
Amplitudes are rational: a complex amplitude is a pair of real ones, and rational contractions are dense
in the real contractions (`lem:rational` of the paper). A gate may shrink the state; the lost weight is an abort, which outputs nothing.
Computation is unbounded: programs are restricted only by query counts.
-/
namespace Faest

abbrev QState (d : Nat) := Fin d → Rat

/-- Squared length of a state. -/
def qnorm {d : Nat} (ψ : QState d) : Rat := Prog.sumFin d fun w => ψ w * ψ w

def applyGate {d : Nat} (U : Fin d → Fin d → Rat) (ψ : QState d) : QState d :=
  fun i => Prog.sumFin d fun w => U i w * ψ w

/-- The basis state `0`. -/
def qinit (d : Nat) : QState d := fun w => if w.val = 0 then 1 else 0

/-- `S` is the classical interface. `qquery x put` asks the random oracle in superposition: basis state
`w` holds the input `x w`, and the answer `y` moves it to `put y w`, as `|x, z⟩ ↦ |x, z ⊕ y⟩` does.
A general `put` costs up to two standard queries; the reductions keep the forger's `put`. -/
inductive QProg (S : Sig) (m d : Nat) (α : Type) : Type where
  | pure (a : α)
  | unif (n : Nat) (k : Fin (n + 1) → QProg S m d α)
  | query (q : S.Q) (k : S.R q → QProg S m d α)
  | gate (U : Fin d → Fin d → Rat) (short : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (k : QProg S m d α)
  | measure (b : Fin d → Bool) (k : Bool → QProg S m d α)
  | qquery (x : Fin d → Query) (put : BitVec m → Fin d → Fin d)
      (keeps : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (k : QProg S m d α)

namespace QProg
variable {S S' : Sig} {m d : Nat} {α β σ : Type}

def bind : QProg S m d α → (α → QProg S m d β) → QProg S m d β
  | pure a, f => f a
  | unif n k, f => unif n fun i => bind (k i) f
  | query q k, f => query q fun r => bind (k r) f
  | gate U h k, f => gate U h (bind k f)
  | measure b k, f => measure b fun r => bind (k r) f
  | qquery x put h k, f => qquery x put h (bind k f)

/-- A classical program, which leaves the register alone. -/
def ofProg : Prog S α → QProg S m d α
  | .pure a => pure a
  | .unif n k => unif n fun i => ofProg (k i)
  | .query q k => query q fun r => ofProg (k r)

/-- Answer classical queries by a stateful handler. Superposition queries go to the random oracle,
except that inputs `x` with `ov s x = some a` are answered by `a`. -/
def simulate (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov : σ → Query → Option (BitVec m)) :
    QProg S m d α → σ → QProg S' m d (α × σ)
  | pure a, s => pure (a, s)
  | unif n k, s => unif n fun i => simulate h ov (k i) s
  | query q k, s => (ofProg (h q s)).bind fun rs => simulate h ov (k rs.1) rs.2
  | gate U hU k, s => gate U hU (simulate h ov k s)
  | measure b k, s => measure b fun r => simulate h ov (k r) s
  | qquery x put hk k, s =>
    qquery x (fun y w => put ((ov s (x w)).getD y) w)
      (fun y w => ⟨(hk _ w).1, by simp only [(hk _ w).1, (hk _ w).2]⟩) (simulate h ov k s)

/-- Translate the classical queries into another interface. -/
def lift (g : (q : S.Q) → Prog S' (S.R q)) : QProg S m d α → QProg S' m d α
  | pure a => pure a
  | unif n k => unif n fun i => lift g (k i)
  | query q k => (ofProg (g q)).bind fun r => lift g (k r)
  | gate U hU k => gate U hU (lift g k)
  | measure b k => measure b fun r => lift g (k r)
  | qquery x put hk k => qquery x put hk (lift g k)

/-- On every path, at most `n` queries are counted: classical queries that satisfy `p`, and
superposition queries in which some basis state holds an input that satisfies `p'`. -/
def AtMost (p : S.Q → Bool) (p' : Query → Bool) : QProg S m d α → Nat → Prop
  | pure _, _ => True
  | unif _ k, n => ∀ i, AtMost p p' (k i) n
  | query q k, n => if p q then 1 ≤ n ∧ ∀ r, AtMost p p' (k r) (n - 1) else ∀ r, AtMost p p' (k r) n
  | gate _ _ k, n => AtMost p p' k n
  | measure _ k, n => ∀ r, AtMost p p' (k r) n
  | qquery x _ _ k, n =>
    if (List.finRange d).any fun w => p' (x w) then 1 ≤ n ∧ AtMost p p' k (n - 1) else AtMost p p' k n

/-- The weight with which the program outputs `true` from the (unnormalised) state `ψ`, computed by a
classical program that reads the oracle at every input in superposition and follows both outcomes of
every measurement. -/
def weight : QProg (RO m) m d Bool → QState d → Prog (RO m) Rat
  | pure b, ψ => .pure (if b then qnorm ψ else 0)
  | unif n k, ψ => .unif n fun i => weight (k i) ψ
  | query q k, ψ => .query q fun r => weight (k r) ψ
  | gate U _ k, ψ => weight k (applyGate U ψ)
  | measure b k, ψ =>
    (weight (k true) fun w => if b w then ψ w else 0).bind fun r₁ =>
    (weight (k false) fun w => if b w then 0 else ψ w).bind fun r₀ => .pure (r₁ + r₀)
  | qquery x put _ k, ψ =>
    (Prog.mapList (fun w => Prog.ask (S := RO m) (x w)) (List.finRange d)).bind fun ys =>
      weight k fun w => ψ (put (ys.getD w.val 0) w)

end QProg

/-- Probability that a quantum program with access to a random oracle outputs `true`. -/
def probQROM {m d : Nat} (p : QProg (RO m) m d Bool) : Rat :=
  ((p.weight (qinit d)).simulate lazyRO []).expect (·.1)

end Faest

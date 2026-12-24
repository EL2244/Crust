import Graupel.Adaptive.Quantum.Statement.Solvers
import Graupel.KeySeed.StatementQuantum
/-! # Adaptive corruption with calls in superposition: a dealer that expands the key from a seed

The claim joins the dealer on seeds of Graupel/KeySeed, with the model and the limits that are named there, at the opening
and at the last message. The adversary also calls the two oracles of the expansion in superposition, and q, d and h count
all oracles together. The terms are read at the adversary for direct draws, which keeps these two oracles as private
random oracles, and SeededLifted names a quantum program for each of them, with four kinds of terms tied as one sum alone and with the limits of Solvers. With the figures of
Claim and 128 seeds the bound is 2 ^ (-130.8) at depth 2 ^ 40 and 2 ^ (-120.7) at depth 2 ^ 64, where Theorem 1 of proofs/adaptive-quantum-graupel.md with its
term for seeds gives 2 ^ (-122.6), by code/calc/security/adaptive-quantum-graupel.py. The bound here says nothing from d q = 2 ^ 248 on (computed, at the proved rate 3 /
4). A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). StrongMore joins seeds at a
release and in the strong forms, and AfterMore after tampering. SeededStandard takes this bound to MLWE, SelfTargetMSIS and
LWE. -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Common Common.Threshold Graupel.Falls KeySeed
open Common (Layer)
open Graupel.Proof.Solver (Lifts oracles)
/-- The game goes on from the dealer's keys by rest. With at most k seeds, the two bounds are raised as in the static claim. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N, let up (z : Oracle) := call (R := Query.Ans) (.inl z)
  ∃ rest, (scheme F T N).setup = keyGen.via up >>= rest ∧
    ∀ (B : Quantum.Attacker _ (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) _) ε q d h M k,
    1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
    (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) →
    let chance (m : Moment) := (ofModel (model F T N) Query.law up rest ∅ ((model F T N).forged 4 (Unsigned F T N m))).seeded k B.shadow
    chance .opened ≤ raised q d h k (limit F T N (unseeded B.shadow) false ε q d h M) ∧
    chance .answered ≤ raised q d h k (limit F T N (unseeded B.shadow) true ε q d h M)
set_option exponentiation.threshold 500 in
/-- Below the layer P that keeps the two oracles, the layers of Solvers give the terms of these bounds. Their oracles have a
code, and named quantum programs play them with the counts of oracle calls and of calls to the problems that Solver.Lifted
has. The forger's calls of the hash have no count of their own here. -/
def SeededLifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel
  (B : Quantum.Attacker (Falls.Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) (Forgery types)) (q d h M : ℕ),
  1 ≤ T → T ≤ N → N ≤ 128 → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
  (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) →
  let P := privately (Falls.Given E) (Forgery types) (Falls.Moves F T N); let A := unseeded B.shadow
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Falls.Given E) (Falls.Moves F T N) (Forgery types) I R β) (o : Bool) (k m : ℕ) : Prop :=
    KeySeed.Coded (Two R (P.comp L).V) (oracles fun _ => o) ∧ ∀ a, Lifts (P.comp L) (fun _ => o) B a k q d (Solver.own M + k * h) m
  (advCollision F T N A = collision F ((P.comp (Falls.toCollision F T N)).run B.shadow ()) ∧
    Signer.machinery rel (central F T N A) = advantage openingLwe ((P.comp (Solver.opening F T N rel)).run B.shadow ()) +
      advantage circular ((P.comp (Solver.circular F T N rel)).run B.shadow ()) +
      advantage generator ((P.comp (Solver.generator F T N rel)).run B.shadow ()) +
      ∑ m, advantage lockLwe ((P.comp (Solver.lock F T N rel m)).run B.shadow ()) ∧
    Signer.advForgery rel (central F T N A) = World.rom.nma65 true ((P.comp (Solver.forger F T N rel)).run B.shadow)) ∧
  Row (Falls.toCollision F T N) false 1 0 ∧ Row (Solver.opening F T N rel) false 2 1 ∧ Row (Solver.circular F T N rel) false 2 1 ∧
  Row (Solver.generator F T N rel) false 2 (2 ^ 64) ∧ (∀ m, Row (Solver.lock F T N rel m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Row (Solver.forger F T N rel) true 2 0
end Graupel.Adaptive.Steady

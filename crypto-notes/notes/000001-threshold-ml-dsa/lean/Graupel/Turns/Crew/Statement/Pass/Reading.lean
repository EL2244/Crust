import Graupel.Statement.Release.Reading
import Graupel.Turns.Crew.Statement.Pass.Game
/-! # Graupel by turns: what the record of passes reads

The game at a pass decides from two ciphertexts whether a last message had the true value and an accepting bit. The first
claim ties this test to the rejection test in the clear, for keys on which the evaluator is right. It says nothing of the
test on other keys, which have chance at most ε under the premise E.Correct ε, and Pass/Dealers prices them. The second
claim ties the entries of the record to the step that sends the last message. -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Opens padInputs written)
variable {E : Evaluator}

/-- The states that a party with the secrets p can reach from the start by its own steps, on any inputs and under any
answers to its calls. -/
inductive Reached (Z : Sizes) (p : Secrets) : State E → Prop
  | start : Reached Z p ⟨p, fun _ => .idle, fun _ => none⟩
  | step {s r x y} : Reached Z p s → (∀ P, Leaves P (step Z s r x) → P y) → Reached Z p y.2
/-- Let the parties hold the dealer's shares. For each attempt that waits for the last round at a member, the block passes,
the challenge is good, and some streams give the block. If the evaluator is right for the keys, then on all such streams
the test of the record holds exactly if v' is the value v of the rejection test and the bit at the range of v' accepts. -/
def Decrypts : Prop := ∀ (E : Evaluator) (Z : Sizes) (κ : Keys) (c : Fin Z.f → RQ) (p : Party → Secrets) (state : Party → State E),
  (∀ i, (p i).id = i ∧ (p i).T = Z.f + 1 ∧ (p i).table = κ.table ∧
    (p i).share = ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) → (∀ i, Reached Z (p i) (state i)) →
  ∀ i run t rid view live, (state i).run run = .told t rid view live → ∀ a, ∀ k ∈ live a,
    E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧
    ∀ α, E.Right κ → k.1.block = E.eval κ.table α →
    let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ
    ∀ v', Opens state t.signers (state i).secrets a k v' ↔ v' = r.1 ∧ r.2 (rangeOf v')
/-- Let a run wait for its last round, and let the values pass the tests of the step. The step then runs, for each live
attempt, the code that takes its pads and draws from padInputs on one view. For each test, the record gains these inputs, on
this view, for exactly the attempts that meet the test. No other move and no other reply adds an entry. -/
def Tied : Prop := ∀ (E : Evaluator) (F : Primitives E) Z keys (state : Party → State E),
  (∀ i r t rid view live v', let s := state i; let view' := F.hash (.values view v')
    s.run r = .told t rid view live → s.Alive rid → On (fun a => (live a).isSome) v' →
    (step Z s r (.other (.values v'))).via (primitives F keys) = ((fun y => (.other (.responseShares y), s.put r .idle)) <$>
      old (forEach (fun a => do pure (← live a, ← v' a)) fun a k => written F.toPrimitives s.secrets t.signers rid view' a k.1 k.2)).via
        (primitives F keys) ∧
    ∀ test y n z, z ∈ meeting F Z test state (.step i r (.inr (.values v'))) (some (.other (.responseShares y), n)) ↔ ∃ a k l,
      live a = some k ∧ v' a = some l ∧ test state t.signers s.secrets a k l ∧ z = (i, r, padInputs F.toPrimitives s.secrets view' a k l)) ∧
  ∀ test x reply, meeting F Z test state x reply ≠ [] → ∃ i r v' y n t rid view live, (state i).run r = .told t rid view live ∧
    (⟨x, reply⟩ : Σ x, Move.Reply x) = ⟨.step i r (.inr (.values v')), some (.other (.responseShares y), n)⟩
end Graupel.Turns.Crew.Pass

import Graupel.Turns.Whole.Statement.Pass.Game
/-! # Graupel with tokens: what the record of passes reads

The game at a pass decides from two ciphertexts whether a lock had the true value and an accepting bit. The first claim ties
this test to the rejection test in the clear, for keys on which the evaluator is right. It says nothing of the test on other
keys, which have chance at most ε under the premise E.Correct ε, and Pass/Clear prices them. The second claim ties the input
that the record notes to the step that sends the lock, on each view. That the record and the step use the same view,
attempt and kept values is read from the definitions, and is no claim. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common
variable {E : Evaluator}

/-- The states that a party with the secrets p can reach from the start by its own steps, on any inputs and under any
answers to its calls. -/
inductive Reached (Z : Sizes) (p : Secrets) : State E → Prop
  | start (s1) : Reached Z p ⟨p, s1, fun _ => .idle, fun _ => none⟩
  | step {s r x y} : Reached Z p s → (∀ P, Leaves P (step Z s r x) → P y) → Reached Z p y.2
/-- Let the parties hold the dealer's shares. For each attempt that waits for step R3 at a member, the block passes, the
challenge is good, and some streams give the block. If the evaluator is right for the keys, then on all such streams the
test of the record holds exactly if v' is the value v of the rejection test and the bit at the range of v' accepts. -/
def Decrypts : Prop := ∀ (E : Evaluator) (Z : Sizes) (κ : Keys) (c : Fin Z.f → RQ) (p : Party → Secrets) (state : Party → State E),
  (∀ i, (p i).id = i ∧ (p i).T = Z.f + 1 ∧ (p i).table = κ.table ∧
    (p i).share = ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) → (∀ i, Reached Z (p i) (state i)) →
  ∀ i run t rid view live, (state i).run run = .told t rid view live → ∀ a, ∀ k ∈ live a,
    E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧
    ∀ α, E.Right κ → k.1.block = E.eval κ.table α →
    let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ
    ∀ v', Opens state t.signers (state i).secrets a k v' ↔ v' = r.1 ∧ r.2 (rangeOf v')
/-- Step R3 for one attempt, with the context of its token, noise and pad taken from lockInput. -/
def written (F : Primitives E) (p : Secrets) (A : Finset Party) (rid view : Digest) (a : Attempt) (k : Kept E × Pick)
    (v' : Fin P4) : Code E (LockBits × Token #A) := do
  let x := lockInput F p view a k v'
  let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table k.1.block a.position k.2.2 v' j)
  let B ← old (each 5 fun j => oracle (.lockMatrix rid a k.2.1 (lockTag j v')))
  let tk ← new (.prf p.id (.token p.id k.1.string #A x))
  let u ← old (coins p k.1.string .lockNoise x); let v ← old (pad p A .lock x)
  pure (fun π => if π.val < lockLength #A then
    topBits (smudge E .lock (2 ^ 11) (lockValues p A B ct π) (u π) + (16 * ownPlaces A p.id tk π : ℕ) + v π) else 0, tk)
/-- On each view, step R3 uses the input that the record computes. -/
def Tied : Prop := ∀ (E : Evaluator) (F : Primitives E) keys p A rid view a k v',
  (shareLock p A rid view a (k, v')).via (primitives F keys) = (written F p A rid view a k v').via (primitives F keys)
end Graupel.Turns.Whole.Pass

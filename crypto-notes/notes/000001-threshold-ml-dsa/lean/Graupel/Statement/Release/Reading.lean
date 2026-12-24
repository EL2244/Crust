import Graupel.Statement.Release.Clear
/-! # Graupel: the record of releases reads the rejection test

The game at a true release decides from two ciphertexts whether a last message had the true value and an accepting bit.
The first claim ties this test to the rejection test in the clear, for keys on which the evaluator is right. It says
nothing of other keys, which have chance at most ε under the premise E.Correct ε. Release.Clear prices them. The second
claim ties the record's entries to the step that sends the last message. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common
variable {E : Evaluator}

/-- The states that a party with the secrets p can reach from the start by its own steps, on any inputs and under any
answers to its calls. -/
inductive Reached (p : Secrets) : State E → Prop
  | start : Reached p ⟨p, fun _ => .idle, fun _ => none⟩
  | step {s r x y} : Reached p s → (∀ P, Leaves P (step s r x) → P y) → Reached p y.2
/-- Let the parties hold the dealer's shares of keys for which the evaluator is right. For each attempt that waits for step
W3 at a party, the block passes, the challenge is good, and some streams give the block. On all such streams the test of
the record holds exactly if v' is the value v of the rejection test and the bit at the range of v' accepts. -/
def Decrypts : Prop := ∀ (E : Evaluator) (κ : Keys) (T : ℕ) (c : Fin (T - 1) → RQ) (p : Party → Secrets) (state : Party → State E),
  E.Right κ → 0 < T → (∀ i, (p i).id = i ∧ (p i).T = T ∧ (p i).table = κ.table ∧
    (p i).share = ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) → (∀ i, Reached (p i) (state i)) →
  ∀ i run t rid view live, (state i).run run = .told t rid view live → ∀ a, ∀ k ∈ live a,
    E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧ ∀ α, k.1.block = E.eval κ.table α →
    let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ
    ∀ v', Opens state t.signers (state i).secrets a k v' ↔ v' = r.1 ∧ r.2 (rangeOf v')
/-- Step W3 for one attempt, with the two contexts of its pads and draws taken from padInputs. -/
def written (F : Primitives E) (p : Secrets) (S : Finset Party) (rid view : Digest) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) :
    Code E (LockShare × ResponseShare) := do
  let z := padInputs F p view a k v'
  let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table k.1.block a.position k.2.2 v' j)
  let B ← each 5 fun j => oracle (.lockMatrix rid a k.2.1 (lockTag j v'))
  let uk ← coins p k.1.string .unlock z.1
  let u ← coins p k.1.string .lockNoise z.1; let u' ← coins p k.1.string .responseNoise z.2
  let mask ← oracle (.zMask rid a p.id uk)
  let v ← pad p S .lock z.1; let w ← pad p S .response z.2
  pure (fun π => if π.val < lockPlaces #S then
      smudge E .lock (2 ^ 11) (lockValues p S B ct π) (u π) + encodeString S p.id uk π + v π else 0,
    fun i => (2 ^ 8 * (k.1.y i).val : ℕ) +
      smudge E .flood (2 ^ 8 * q) (coefficients (phaseShare p S (p.table.ctResponse k.2.2)) (i.castLE (by decide))) (u' i) + mask i + w i)
/-- Step W3 takes its pads and draws from padInputs. It runs on the hash of the run's view and the values. The entries that
the record adds at this step, on ciphertexts or in the clear, are the pad inputs on the same hash, for the attempts that pass
the record's test. No other move and no other reply adds an entry. -/
def Tied : Prop := ∀ (E : Evaluator) (F : Primitives E) keys,
  (∀ p S rid view a k v',
    (shareResponse p S rid view a (k, v')).via (primitives F keys) = (written F p S rid view a k v').via (primitives F keys)) ∧
  (∀ (s : State E) r t rid view live v', s.run r = .told t rid view live → s.Alive rid → On (fun a => (live a).isSome) v' →
    (step s r (.values v')).via (primitives F keys) = ((fun y => (.responseShares y, s.put r .idle)) <$>
      forEach (fun a => do pure (← live a, ← v' a)) (shareResponse s.secrets t.signers rid (F.hash (.values view v')))).via (primitives F keys)) ∧
  (∀ T N (g : Threshold.Config (scheme F T N)) i r t rid view live v' y notes, let s : State E := g.state i
    let Noted (test : Attempt → Kept E × Pick → Fin P4 → Prop) (l : List Entry) := ∀ e, e ∈ l ↔ ∃ a k v,
      live a = some k ∧ v' a = some v ∧ test a k v ∧ e = (i, r, padInputs F s.secrets (F.hash (.values view v')) a k v)
    s.run r = .told t rid view live →
    Noted (Opens g.state t.signers s.secrets) (entries F T N g (.step i r (.inr (.values v'))) (some (.responseShares y, notes))) ∧
    ∀ κ, Noted (Clear κ) (clearEntries F T N κ g (.step i r (.inr (.values v'))) (some (.responseShares y, notes)))) ∧
  ∀ T N (g : Threshold.Config (scheme F T N)) x reply κ, entries F T N g x reply ≠ [] ∨ clearEntries F T N κ g x reply ≠ [] →
    ∃ i r v' y notes t rid view live, State.run (E := E) (g.state i) r = .told t rid view live ∧
      (⟨x, reply⟩ : Σ x, Threshold.Move.Reply x) = ⟨.step i r (.inr (.values v')), some (.responseShares y, notes)⟩
end Graupel.Release

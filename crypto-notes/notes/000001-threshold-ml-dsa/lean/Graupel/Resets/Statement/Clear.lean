import Graupel.Resets.Statement.Corollaries
/-! # Graupel under copies: the count at a true release, with v and b read in the clear

The model in section 1 of proofs/graupel.md reads the value v and the bit b of the rejection test in the clear. The game of Game reads them from
the parties' ciphertexts, which agree with the test on keys for which the evaluator is right. The game here starts from
the dealer's keys and reads the test itself. The step between the two games costs ε once more, so the bound holds at
2 ε, with the terms, premises and limits of Claim. The reductions are those of the count on ciphertexts.

The test in the clear is that of the static claims (Release.Clear). It asks all streams that give the block, where that model reads those of the oracle. On each
key, some streams give each block on which a process answers step W3
(Decrypts), so the test is never empty. By reading, the oracle's streams are among them, so this count is at least as late
as the count of that model. No claim states this, and none links the two tests on keys for which the evaluator is wrong. The test
is no efficient program, and no reduction runs it.

Not covered: this count at one ε, the forms with standard problems in the bound, and all that Claim leaves out. The
dealer on seeds is that of Graupel.KeySeed.Statement, with its two further random oracles and its limits. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common
open Graupel.Release (Clear Opens padInputs)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- Process.Released, with the test in the clear on the keys κ in place of the test on ciphertexts. -/
def Process.Cleared (p : Process E) (κ : Keys) (q : Request) (y : Shared) (r : ℕ) : Prop := p.Answered q y r ∧
  ∃ e ∈ p.past, e.run = r ∧ e.input = .values y.values ∧ ∃ t rid view live a k l,
    e.before = .told t rid view live ∧ live a = some k ∧ y.values a = some l ∧ Clear κ a k l ∧
    y.pads = padInputs F p.state.secrets (F.hash (.values view y.values)) a k l
/-- World.Signed at this count. -/
def World.Cleared (w : World E) (κ : Keys) (msg : Bytes) : Prop := ∃ (q : Request) (y : Shared), q.msg = msg ∧
  (q.signers \ C).Nonempty ∧ ∀ j ∈ q.signers \ C, ∃ p ∈ w.procs, p.start.party = j ∧ ∃ r, p.Cleared F κ q y r
/-- The game from the dealer's keys on. The state keeps the keys, which the verdict alone reads. -/
def inClear : KeySeed.Keyed Oracle.Ans Move.Reply (Given E) (Bytes × Sig) where
  σ := Keys × World E × Unit
  ν := Oracle.dist
  up := call
  start κ := (fun y => (y.1, κ, y.2)) <$> (fromKeys F T N C .released).start κ
  answer x g := (fun r => (r.1, g.1, r.2)) <$> (fromKeys F T N C .released).answer x g.2
  win f g := (fun ok => ok ∧ ¬ g.2.1.Cleared F C g.1 f.1 ∧ g.2.1.Within C) <$>
    accepts (fun x => call (Oracle.H x)) 55 g.2.1.table.pk f.1 f.2
/-- At the end of each run, take an attempt that waited for step W3 when a process took a step. Its block passes, its
challenge is good, and some streams give the block. If the evaluator is right for the keys and T ≥ 1, the two tests
agree on it. -/
def Decrypts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary E) κ,
  Leaves (fun r => let w : World E := r.2.2.1
    ∀ p ∈ w.procs, ∀ e ∈ p.past, ∀ t rid view live, e.before = .told t rid view live → ∀ a, ∀ k ∈ live a,
      E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧
      (E.Right κ → 0 < T → ∀ l, Clear κ a k l ↔ Opens w.dealt t.signers p.state.secrets a k l))
    ((inClear F T N C).start κ >>= fun y => (A y.1).serve (inClear F T N C).answer y.2)
/-- With the test in the clear, the chance moves by ε at most, for each adversary. The shares define a key for T ≥ 1. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary E) ε, 0 < T → 0 ≤ ε → E.Correct ε →
  |(inClear F T N C).chance A - forge F T N C .released A| ≤ ε
/-- The bound at this count, with direct draws. -/
def ClearBound : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary E)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded A qH M →
  (inClear F T N C).chance A ≤ limit F T N C A .released (2 * ε) qH M
/-- The same with at most D seeds, and qS calls of the two oracles that expand them. The bound is that of the adversary
for direct draws, plus the price of guessing a seed. -/
def ClearSeeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : KeySeed.Searcher _ _ _) (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  Bounded (KeySeed.unseeded A) qH M → (∀ i, Law.Calls Sum.isRight (A i) qS) →
  (inClear F T N C).seeded D A ≤ limit F T N C (KeySeed.unseeded A) .released (2 * ε) qH M + KeySeed.loss qS D
end Graupel.Resets

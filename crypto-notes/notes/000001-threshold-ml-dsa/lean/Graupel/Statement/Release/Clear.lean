import Graupel.Statement.Release.Claim
/-! # Graupel: the count at a true release, with v and b read in the clear

The model of proofs/graupel.md reads the value v and the bit b of the rejection test in the clear. The game of Release.Game reads them
from the parties' ciphertexts, which agree with the test on keys for which the evaluator is right. The game here reads
the test itself, on the dealer's keys. The step between the two games costs ε once more, so the bounds hold at 2 ε,
with the terms, premises and limits of Release.Claim. At ε = 2 ^ (-130.91), the figure of Evaluator.Circuit for alike
builds, the floor is near 2 ^ (-129.9) (computed by code/calc/graupel/lean_bounds.py). No claim gives this count at one ε.

The test here asks all streams that give the block, where proofs/graupel.md reads those of the oracle. On right keys some
streams give each block that a party holds (Decrypts), and no claim links the two readings on wrong keys. The test is no efficient
program, and no reduction runs it. FalseValue and Excuses in Witness/Release carry over by InClear. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- On all streams that give the block, v' is the value of the rejection test and its bit accepts. The streams that the
oracle gave are among them, so each entry of the record has the true value and an accepting bit. -/
def Clear (κ : Keys) (a : Attempt) (k : Kept E × Pick) (v' : Fin P4) : Prop := ∀ α, k.1.block = E.eval κ.table α →
  let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ
  v' = r.1 ∧ r.2 (rangeOf v')
/-- The entries of Release.Game, with this test. -/
def clearEntries (κ : Keys) (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := g.state i
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if Clear κ a k l then some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The game's answer to a move, with these entries. -/
def clearAnswer (κ : Keys) (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Entry) :=
  (fun r => (r.1, r.2, clearEntries F T N κ g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- The secrets that the dealer gives party i. -/
def dealt (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) (i : Party) : Secrets :=
  ⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩
/-- The game from the dealer's keys on, with the answers ans. -/
def fromKeys (ans : (x : Move (scheme F T N)) → Config (scheme F T N) × List Entry →
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Entry)) (C : Finset Party) (A : Adversary F T N) (κ : Keys) :
    Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  let r ← (A (κ.table, fun i => if i ∈ C then some (state i) else none)).serve ans (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  goal F T N r.2.2 r.1 r.2.1
/-- The chance of a forgery at this count. -/
def forgeClear (C : Finset Party) (A : Adversary F T N) : ℝ :=
  (Env.random Oracle.dist).Pr (keyGen >>= fun κ => fromKeys F T N (clearAnswer F T N κ) C A κ)
/-- With the answers of Release.Game this is that game. With the test in the clear, the chance moves by ε at most, for each
adversary, the shadow of a quantum one among them. The shares define a key for T ≥ 1. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N C A = (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N (answer F T N) C A) ∧
  ∀ ε, 0 < T → 0 ≤ ε → E.Correct ε → |forgeClear F T N C A - forge F T N C A| ≤ ε
/-- The two bounds at this count. -/
def ClearBounds : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ A qH, Bounded F T N A qH M → forgeClear F T N C A ≤ bound (calls qH M) (2 * ε) (advPrf F T N C A + advCollision F T N C A)
    (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A)) ∧
  ∀ (B : QuantumAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : Adversary F T N := B.shadow
    forgeClear F T N C A ≤ quantumBound (d * q + calls (q + h) M) (2 * ε) (advPrf F T N C A + advCollision F T N C A)
      (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A)
end Graupel.Release

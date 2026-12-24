import Graupel.Statement.Release.Clear
import Graupel.Statement.Release.Corollaries
import Graupel.Turns.Request.Statement.Claim
/-! # Graupel with the response on request: the count at a pass

A message counts as signed only once all honest signers of one request have sent their locks for one attempt on the same
inputs and pad inputs, with the true value and an accepting bit. This is the count of Graupel/Statement/Release, read at the
locks, so it falls whether or not a share of z is ever asked for. AtPass reads v and b from the parties' ciphertexts. The proof in proofs/graupel.md reads them
in the clear, and InClear counts at least as late as it does, at one more ε. No honest party learns
the bit, so no log of an application can follow this count.

The record, the terms, the premises and the limits are those of Release.Claim and Release.Clear, and those of Claim for the
relay. At 2 ^ 128 oracle calls, 2 ^ 64 messages, ε = 2 ^ (-130.91) and all advantages at zero, both classical bounds are under
2 ^ (-125.8) (computed by code/calc/graupel/lean_bounds.py). The relay keeps the counts of calls and messages (Transfers), so the costs and the named solvers of
Release.Costs and Release.Corollaries apply to it (Meets in Request/Carried/Statement). PassFromStandard puts standard
problems in the place of two terms. The strong and one-more forms have no claim at this count here. The controls are in Witness/PassSpec. -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The game's state, read as one of Graupel's game. -/
def seen (g : Config (scheme F T N)) : Config (Graupel.scheme F T N) := ⟨(rule F T N).log g.log, fun i => (g.state i).1, g.shared⟩
/-- The entries of Release.Game, where the locks stand for the last message. -/
def entries (g : Config (Graupel.scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Release.Entry
  | .step i run (.inr (.inl x)), r => Release.entries F T N g (.step i run (.inr x)) (r.map fun y => (read y.1, y.2))
  | _, _ => []
/-- The game's answer to a move, with a record to which ent adds entries. -/
def noting (ent : Config (Graupel.scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry) (x : Move (scheme F T N))
    (g : Config (scheme F T N) × List Release.Entry) : Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Release.Entry) :=
  (fun r => (r.1, r.2, ent (seen F T N g.1) x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- The chance of a forgery at this count. -/
def forgePass (C : Finset Party) (A : Player F T N (Forgery types)) : ℝ := (Env.random Oracle.dist).Pr do
  let (pub, state, shared) ← (scheme F T N).setup
  let r ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (noting F T N (entries F T N))
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
  Release.goal F T N r.2.2 r.1 (seen F T N r.2.1)
/-- The relay forges at Graupel's true release with the chance of A, and the two bounds follow. -/
def AtPass : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C A, forgePass F T N C A = Release.forge F T N C (relay F T N A)) ∧
  (ForClassical _ fun F T N C ε A qH M => let A' := relay F T N A
    forgePass F T N C A ≤ bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')) ∧
  ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N B).shadow
    forgePass F T N C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')

/-! ## The value and the bit in the clear -/
/-- The entries of Release.Clear, where the locks stand for the last message. -/
def clearEntries (κ : Keys) (g : Config (Graupel.scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Release.Entry
  | .step i run (.inr (.inl x)), r => Release.clearEntries F T N κ g (.step i run (.inr x)) (r.map fun y => (read y.1, y.2))
  | _, _ => []
/-- What the dealer hands out from the keys on: the adversary's input and the game's first state. -/
def dealing (C : Finset Party) (κ : Keys) :
    Prog Oracle Oracle.Ans ((Table × (Party → Option (State E × Store))) × Config (scheme F T N) × List Release.Entry) := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E × Store := (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, (rule F T N).empty)
  pure ((κ.table, fun i => if i ∈ C then some (state i) else none), ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
/-- The chance of a forgery, with a record whose entries may read the dealer's keys. -/
def forgeWith (ent : Keys → Config (Graupel.scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry)
    (C : Finset Party) (A : Player F T N (Forgery types)) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let y ← dealing F T N C κ
  let r ← (A y.1).serve (noting F T N (ent κ)) y.2
  Release.goal F T N r.2.2 r.1 (seen F T N r.2.1)
/-- The chance of a forgery at a pass, with v and b read in the clear. -/
def forgeClear := forgeWith F T N (clearEntries F T N)
/-- With the entries on ciphertexts this is the game of AtPass. In the clear, the relay forges with the chance of A in the
game of Release.Clear, the chance moves by ε at most, and the two bounds hold at 2 ε. -/
def InClear : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C A, forgePass F T N C A = forgeWith F T N (fun _ => entries F T N) C A ∧
    forgeClear F T N C A = Release.forgeClear F T N C (relay F T N A) ∧
    ∀ ε, 0 < T → 0 ≤ ε → E.Correct ε → |forgeClear F T N C A - forgePass F T N C A| ≤ ε) ∧
  (ForClassical _ fun F T N C ε A qH M => let A' := relay F T N A
    forgeClear F T N C A ≤ bound (calls qH M) (2 * ε) (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')) ∧
  ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N B).shadow
    forgeClear F T N C B.shadow ≤ quantumBound (d * q + calls (q + h) M) (2 * ε) (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
/-- The classical bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def PassWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ForClassical _ fun F T N C ε A qH M => let A' := relay F T N A
    let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.advOpening F T N C A' + Release.advCircular F T N C A' + x ((Release.Solver.generator F T N C).run A' ()) +
        Release.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run A'))
    forgePass F T N C A ≤ limit ε ∧ forgeClear F T N C A ≤ limit (2 * ε)
/-- The same for the quantum bounds. -/
def QuantumPassWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N B).shadow
    let limit (ε : ℝ) := quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.advOpening F T N C A' + Release.advCircular F T N C A' + x ((Release.Solver.generator F T N C).run A' ()) +
        Release.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run A'))
    forgePass F T N C B.shadow ≤ limit ε ∧ forgeClear F T N C B.shadow ≤ limit (2 * ε)
/-- The choices of Release.FromStandard, with its limits. -/
def PassFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, PassWith x y ∧ QuantumPassWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → PassWith x (advStock passes pre S)
/-- The converse. Each forger at Graupel's true release keeps its chance by asking for each share at once, within the counts
of Converse, on ciphertexts and in the clear. -/
def PassConverse : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C A,
  forgePass F T N C (atOnce F T N A) = Release.forge F T N C A ∧ forgeClear F T N C (atOnce F T N A) = Release.forgeClear F T N C A
end Graupel.OnRequest

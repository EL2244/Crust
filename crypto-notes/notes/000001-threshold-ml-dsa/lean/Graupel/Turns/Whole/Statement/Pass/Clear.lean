import Graupel.Statement.Release.Clear
import Graupel.Turns.Whole.Statement.Pass.Claim
import Graupel.Turns.Whole.Statement.Pass.Reading
/-! # Graupel with tokens: the count at a pass, with v and b read in the clear

The game of Pass/Game reads the value v and the bit b of the rejection test from
the members' ciphertexts, which agree with the test on keys for which the evaluator is right. The game here reads the test
itself, on the dealer's keys. The step between the two games costs ε once more, so the bounds hold at 2 ε, with the terms,
premises and limits of Pass/Claim. No claim gives this count at one ε, or writes out its forms with standard problems.

The test here asks all streams that give the block, and not those of the oracle alone. On each key, some
streams give each block that a member holds (Decrypts and Stays), so the test is never void. By reading, the oracle's
streams are among them, so this count is at least as late as a count on the oracle's streams. The test is no efficient program, and no
reduction runs it. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes)

/-- The answer of Pass/Game, with the test Graupel.Release.Clear on the keys κ: on all streams that give the block, v' is
the value of the rejection test and its bit accepts. -/
def clearAnswer (κ : Keys) (x : Move (scheme F Z)) (g : Config (scheme F Z) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F Z) × List Entry) :=
  (fun r => (r.1, r.2, meeting F Z (fun _ _ => Release.Clear κ) g.1 x r.1 ++ g.2)) <$> (model F Z).answer x g.1
/-- The state that the dealer gives party i. -/
def dealt (κ : Keys) (a : Fin Z.f → RQ) (K : Party × Party → Key) (b : Fin Z.f → Vec 5 Fq) (i : Party) : State E :=
  ⟨⟨i, Z.f + 1, Z.N, κ.table, F.hash (.inr (.key κ.table.toPublished Z)),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩,
    if Z.exact then modq κ.s.1 + ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0, fun _ => .idle, fun _ => none⟩
/-- The game from the dealer's keys on, with the answers ans. -/
def fromKeys (ans : (x : Move (scheme F Z)) → Config (scheme F Z) × List Entry →
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F Z) × List Entry)) (C : Finset Party) (A : Adversary F Z (Forgery types))
    (κ : Keys) : Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key)); let b ← sample (unif (Fin Z.f → Vec 5 Fq))
  let state := dealt F Z κ a K b
  let r ← (A (κ.table, fun i => if i ∈ C then some (state i) else none)).serve ans
    (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  goal F Z r.2.2 r.1 r.2.1
/-- The dealer's keys, drawn on the oracles of this game. -/
def keys : Prog Oracle Oracle.Ans Keys := keyGen.via fun z => call (Sum.inl z)
/-- The chance of a forgery at this count. -/
def forgeClear (C : Finset Party) (A : Adversary F Z (Forgery types)) : ℝ :=
  (Env.random Oracle.dist).Pr (keys >>= fun κ => fromKeys F Z (clearAnswer F Z κ) C A κ)
/-- With the answers of Pass/Game this is that game. With the test in the clear, the chance moves by ε at most, for each
adversary, the shadow of a quantum one among them. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C (A : Adversary F Z (Forgery types)),
  chance F Z (goal F Z) C A = (Env.random Oracle.dist).Pr (keys >>= fromKeys F Z (answer F Z) C A) ∧
  ∀ ε, 0 ≤ ε → E.Correct ε → |forgeClear F Z C A - chance F Z (goal F Z) C A| ≤ ε
/-- The dealer's states are among those of which Decrypts speaks, and each move of the game keeps all parties in such states. -/
def Stays : Prop := ∀ (E : Evaluator) (F : Primitives E) Z, (∀ κ a K b i, let s := dealt F Z κ a K b i; Reached Z s.secrets s) ∧
  ∀ (p : Party → Secrets) x (g : Config (scheme F Z)), (∀ i, Reached Z (p i) (g.state i)) →
    Leaves (fun r => ∀ i, Reached Z (p i) (r.2.state i)) ((model F Z).answer x g)
/-- The bounds at this count: Unforgeable, and for keys with no approvers both bounds of MembersAlone. -/
def ClearBounds : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (M : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  (∀ A qH, Bounded F Z A qH M →
    let bound (outer : ℝ) := tokensBound (calls qH M) (2 * ε) outer (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
    forgeClear F Z C A ≤
      bound (outer F Z C A + advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M) ∧
    (Z.approvers = false → forgeClear F Z C A ≤ bound (outer F Z C A))) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h, Z.approvers = false →
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : Adversary F Z (Forgery types) := B.shadow
    forgeClear F Z C A ≤ quantumTokensBound (d * q + calls (q + h) M) (2 * ε) (outer F Z C A) (machinery F Z C A)
      (2 ^ (1.21 : ℝ) * advForgery F Z C A)
end Graupel.Turns.Whole.Pass

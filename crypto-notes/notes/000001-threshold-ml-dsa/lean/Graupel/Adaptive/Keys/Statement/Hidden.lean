import Graupel.Adaptive.Keys.Statement.Claim
/-! # Graupel under adaptive corruption, after influenced keys: the form with hidden keys

The claim is a coarser form of Lemma 3 of proofs/adaptive-graupel.md, on the variant of its game that IdealKeygen.Game
describes. The game is that of Game, with two changes that the proof there makes after key generation. First, the key of
two parties that are honest at the change is hidden. Honest code reads the PRF under it from a private table. An oracle
call at this key reads the same table once one of the two parties has fallen, and the public oracle before that. The coin
key of a party is its key with itself. Picked keys read the public oracle. Second, a forgery counts only if no two
different inputs that honest steps hashed have the same hash. No party can test this.

No claim prices the hiding or the abort, and none leads to this game from the game of Claim or from the protocol of key
generation. So the bound is a step of a proof, and no statement on a scheme that parties run. It holds for each hash, and
under a constant hash it says nothing on a run that binds a batch.

The bound has no term for the hash and none for a search for the key of a pair. With n = 2 qH + 2^32 M + 2^68, the term
n / 2^257 that stays pays for a call of the gate's oracle at a hidden key. The other small terms lie in the term n / 2^255
inside the power, as in Claim. With all advantages at zero, ε = 2^(-130.91) and 2^64 moves, the bound is 2^(-125.5) at
2^128 oracle calls, where Lemma 3 has about 2^(-126.8) (both computed). The adversary is classical. The solvers,
the premise and the other limits are those of Claim, and two terms draw from the adversary's sampler. Lemma 3 has two of the five counts: the opening and the
count by Answered. The two counts at a release read the keys of the
source, and under adaptive corruption no claim gives such a count after the protocol of key generation. -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Threshold
open Graupel.Falls.Wide (pair)
open Graupel.Tamper.Release (Test Opens Clear Answered)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The private table, and the oracles of Adaptive.Game. -/
abbrev Cell := PrfInput ⊕ Query
abbrev Cell.Ans : Cell → Type := Two PrfInput.Ans Query.Ans
def shared (z : Query) : Prog Cell Cell.Ans z.Ans := call (Sum.inr z)
/-- The input y names a pair with no party in C. -/
def Private (C : Finset Party) (y : PrfInput) : Prop := (pair y).1 ∉ C ∧ (pair y).2 ∉ C
/-- The key k is that of the pair which y names, in the order in which honest code names it, and a party of the pair has fallen. -/
def Opened (g : Config (scheme F T N)) (k : Key) (y : PrfInput) : Prop := let p := pair y
  p.1 ≤ p.2 ∧ (g.log.Corrupt p.1 ∨ g.log.Corrupt p.2) ∧ (g.state p.1 : State E × List (State E)).1.secrets.keys p.2 = k
/-- Where a call is read during the move x, if the parties of C had fallen at the change. -/
def reads (C : Finset Party) (g : Config (scheme F T N)) (x : Move (scheme F T N)) : (z : Query) → Prog Cell Cell.Ans z.Ans
  | .inr (k, y) => if Private C y ∧ (x.isOracle → Opened F T N g k y) then call (Sum.inl y) else shared (.inr (k, y))
  | z => shared z
/-- The state of Game, the parties that had fallen at the change, and all that honest steps hashed. -/
structure Kept where (play : Play F T N) (fallen : Finset Party) (hashed : List (HashInput E))
/-- After the change, moves are answered on the private table and hashed inputs are listed. All else is as in Game. The
program hosting gives the answers of Adaptive.Game with this list beside them (hosting_fst in the proofs of Adaptive/Whole). -/
def answer (test : Test E) : (x : Call S F T N) → Kept F T N → Prog Cell Cell.Ans (Reply S F T N x × Kept F T N)
  | .inl (.inl x), ⟨⟨a, true, κ, g, l⟩, C, u⟩ => (fun r => (r.1, ⟨⟨a, true, κ, r.2.1, entries F T N test κ g x r.1 ++ l⟩, C, r.2.2⟩)) <$>
      (Falls.hosting F T N x (g, u)).via (reads F T N C g x)
  | x, s => (fun r => (r.1, ⟨r.2, if r.2.changed && !s.play.changed then univ.filter s.play.g.log.Corrupt else s.fallen, s.hashed⟩)) <$>
      (After.answer S F T N test x s.play).via shared
/-- The chance of a change that leaves all errors short, no collision among the hashed inputs, and a forgery that meets new. -/
def chance (test : Test E) (new : List Release.Entry → Log (scheme F T N) → Forgery types → Prop) (A : Adversary S F T N) : ℝ :=
  (Env.random (laws PrfInput.dist Query.law)).Pr do
    let y ← (opening F T N).via shared
    let r ← (A y.1).serve (answer S F T N test) ⟨⟨false, false, y.2.1, y.2.2, []⟩, ∅, []⟩
    (fun forged => r.2.play.changed ∧ Short r.2.play.κ ∧ (∀ a ∈ r.2.hashed, ∀ b ∈ r.2.hashed, F.hash a = F.hash b → a = b) ∧ forged) <$>
      ((model F T N).forged 4 (new r.2.play.record) r.1 r.2.play.g).via shared
/-- The counts of Game. -/
def forge (moment : Moment) := chance S F T N (fun _ _ _ _ _ => True) fun _ => Unsigned F T N moment
def forgeBy (test : Test E) := chance S F T N test fun l w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
variable {S} (A : Adversary S F T N) (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The bound of Claim with n / 2 ^ 257 in place of the terms on the hash and the PRF. -/
def limit (rel : Bool) (ε : ℝ) (qH M : ℕ) : ℝ := let B := central F T N A
  bound (calls qH M) ε (calls qH M / 2 ^ 257) (table rel B + advGenerator rel D B + advLock rel D B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)
/-- At the opening, at the last message, by answered attempts, at a release under the opening key, and in the clear. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) ε qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  forge S F T N .opened A ≤ limit F T N A D table false ε qH M ∧ forge S F T N .answered A ≤ limit F T N A D table true ε qH M ∧
  forgeBy S F T N Answered A ≤ limit F T N A D table true ε qH M ∧ forgeBy S F T N Opens A ≤ limit F T N A D table true ε qH M ∧
  forgeBy S F T N Clear A ≤ limit F T N A D table true (2 * ε) qH M
/-- The bounds after the ideal key generation. -/
def AfterIdeal : Prop := Bounds drawn Ideal.table IdealKeygen.Correct
end Graupel.Adaptive.After.Hidden

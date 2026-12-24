import Refine.Nunatak.Statement.JoinedLate
/-!
# The forged MAC of signing, by instances

Linked (Statement.JoinedBound) pays all its terms for each pair in J. Here the terms of the engine and of the MAC of signing are
paid once for each instance of party c + 1 among these pairs, as Nunatak.Whole.Late pays those of signing, and only the
terms of key generation count pairs. forgedLate k is forgedPair k over that file's forger for pair k. onInstance j is an adversary
of Statement.Whole. Its first stage is that of the model's atRun j, which plays all instances honestly until the instance of
party c + 1 in run j has its partner. It then goes on as onWhole does for that pair. Each runs the adversary once. SecureInstances
joins this bound with SecureLate, so no term but those of key generation counts pairs. The game, the premises and the limits are
those of Statement.JoinedBound. The PRF terms of LinkedLate are for F, and have content only as Statement.Joined says.

**Sizes**, by hand, as in Statement.JoinedLate. SecureInstances pays the terms of key generation and of the engine twice and the
binding three times. Its terms that are numbers sum to 2^-142, 2^-78 and 2^-14 at 2^64, 2^128 and 2^192 calls, and ML-KEM's failure
adds 2^-133.8. At 2^128 calls and the solvers' work of 2^157 bytes, by the heuristics of that file, the 62 n₁² PRF terms give 2^-53
and IND-CCA of ML-KEM 2^-54. Each of the n₁ terms for the MAC of signing is under up to b = 2^20 keys, in a game of the tie's own,
and at one term a key, which is by hand, they give 2^-59. The stock and MLWE terms pass 1 at their solvers' work, as
Statement.JoinedLate says. Statement.JoinedReads counts the queries of the PRF solvers. No witness plays a batch after the hand-over, so none
shows a win of this forger.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Finset
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open _root_.Nunatak.Whole (Raw BatchReply corrupt engineLoss played)
open _root_.Nunatak.Whole.Bytes (others ByteProg)
open _root_.Nunatak.Whole.Bound (pairs)
open _root_.Nunatak.Whole.Late (firsts)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Code (Output macWins)
open scoped BigOperators

variable {B : Keygen.Hashes} (D : Whole.Outside) (c : Party) (keys : Identity) (F : Prf B) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- The calls on the runs as the model's late forger for pair k answers them. -/
abbrev lateFront (k : ℕ) := Nunatak.Whole.Late.front (G := field) (κ := kem B) c (Keygen.Game.code g) (padName B) (linkMac B) F
  expandA (byFunction (Keygen.Bound.digest B keys)) k
/-- That forger, which names its run only if the pair has met. -/
abbrev latePair (k : ℕ) (A : Adversary B) := Nunatak.Whole.Late.onPair c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
  (byFunction (Keygen.Bound.digest B keys)) k (toBound c D.O.mac A)
/-- **The adversary of key generation for pair k.** It answers whether a MAC of signing was forged on that pair. -/
def forgedLate (k : ℕ) (A : Adversary B) : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen) :=
  letI := EarlyRule.specified
  let R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))
  (Prod.fst <$> (spotted (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) {0} (latePair D c keys F g k A)
    fun y key => Prod.fst <$> (staged D c A y.1.1 y.1.2 key).serve (fun
      | .inl x, s => (lateFront c keys F g k x s).via fun z => call (R := R) (.inl z)
      | .inr x, s => (·, s) <$> call (R := R) (.inr x)) y.2).serve
      (others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) [] : ByteProg field (kem B) padLen Prop)
/-- The model's forger for the instance of party c + 1 in run j. -/
abbrev lateRun (j : ℕ) (A : Adversary B) := letI := EarlyRule.specified
  Nunatak.Whole.Late.atRun c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys))
    H j (toBound c D.O.mac A)
/-- **The adversary of Statement.Whole for the instance of party c + 1 in run j.** It makes no call if A names another pair than
the one that this instance formed, or if an instance of the pair kept no share. -/
def onInstance (j : ℕ) (A : Adversary B) : Whole.Adversary Output where
  σ := (lateRun D c keys F g j A).σ
  first := (lateRun D c keys F g j A).first
  rest
    | none => pure ⟨.new U8, .new U8⟩
    | some ⟨k, key, ((_, (k', x), t), _), s⟩ =>
      if ∀ i ≠ c, (Nunatak.Engine.Keygen.idealShare c (s.2.1.2 0) i).isSome then
        (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.2.1 key true).serve (fun
          | .inl m, u => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
              ((((relay c (named c x.1) m u.1).via ((Pairs B c).guard (· = k'))).serve (lateFront c keys F g k) u.2.1).via
                ((Runs B).guard (· = 0))).serve (played c F expandA (X := Runs B)
                  (Nunatak.Whole.Bytes.front c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) key) u.2.2
          | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m) (x.2.2, t, s)
      else pure ⟨.new U8, .new U8⟩
/-- The bound with the MAC as a PRF: for each pair the terms of key generation, for each instance those of the engine, the MAC's
advantage and the guessed tags, and once the terms for the binding. -/
def lateCost (J : Set ℕ) (A : Adversary B) (loss : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen) → ℝ)
    (n₁ n m b o T : ℕ) : ℝ :=
  ∑ k ∈ pairs J n₁, loss (forgedLate D c keys F e e' h g k A) + ∑ j ∈ firsts J n₁, (engineLoss gfField (Whole.budget m b o) (2 * b) o +
    Code.prfAdvantage D.O.mac (Code.teller T (Whole.forger D (corrupt c) h (onInstance D c keys F g j A))) + T / 2 ^ 256) +
  binding c keys F g n (forged D c e e' h A)
/-- **A forged MAC of signing is a win of the forger on some instance**, up to the terms of key generation for each pair, of the
engine for each instance, and of the binding. The forger opens at most b keys and makes at most T tests. -/
def LinkedLate : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (J : Set ℕ) (A : Adversary B)
  (n₁ n d r m b o : ℕ), Keyed keys → A.Makes n₁ n d r m b o →
  let loss := terms F c g (d + 2) (r + 301 * d)
  model c keys F g (Counts c J) (forged D c e e' h A) ≤ ∑ k ∈ pairs J n₁, loss (forgedLate D c keys F e e' h g k A) +
    ∑ j ∈ firsts J n₁, (engineLoss gfField (Whole.budget m b o) (2 * b) o +
      macWins D.O.mac (Whole.forger D (corrupt c) h (onInstance D c keys F g j A))) + binding c keys F g n (forged D c e e' h A) ∧
  ∀ T, (∀ x key, Carries (A.rest x key true) T) →
    model c keys F g (Counts c J) (forged D c e e' h A) ≤ lateCost D c keys F e e' h g J A loss n₁ n m b o T ∧
    ∀ j, Wire.world.Pr ((fun S => b < S.keys.length ∨ T < S.tests) <$>
      Code.macGame D.O.mac (Whole.forger D (corrupt c) h (onInstance D c keys F g j A))) = 0
/-- **The bounds by instances**, with that bound as the last term, and its PRF terms of key generation under one key. -/
def SecureInstances : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes)
  (C : Keygen.Linked.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity)
  (J : Set ℕ) (A : Adversary B) (n₁ n d r m b o P T : ℕ), AtKmac B D e e' → Keyed keys → A.Short → A.Makes n₁ n d r m b o →
  (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  LateBounds C D c keys e e' h g J A n₁ n d r m b o P (lateCost D c keys (kmacJoint B) e e' h g J A (oneKey c g d r) n₁ n m b o T)

end Refine.Nunatak.Joined.Bound

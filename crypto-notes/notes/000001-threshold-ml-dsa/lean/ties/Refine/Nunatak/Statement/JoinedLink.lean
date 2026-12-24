import Refine.Nunatak.Statement.Joined
import Refine.Nunatak.Statement.WholeLink
/-!
# The forged MAC of signing, after real key generation

Statement.Joined leaves the chance that a MAC of signing passes between the two honest signers on bytes for which neither made
one, in a run with no slip, no forged body and no fault. Here it is bounded one run of key generation at a time. forgedRun j plays all that lies
outside run j, as an adversary of key generation's byte game, and answers whether such a MAC passed on that run. atRun j is an
adversary of Statement.Whole. It plays the other runs itself and run j by key generation's simulator on the key that it is
given, and passes the calls of batches and signing on. The bound has, for each run, the terms of key generation at forgedRun j,
the engine's statistical terms, and the win of Statement.WholeLink's forger on atRun j in the game of a MAC under many keys, or
the advantage of the distinguisher built on it and T guessed tags, if the adversary delivers at most T items of signing.

The MAC is any function here. KMAC meets Reads by a witness, under premises on its streams, on its keys at the name 0 and on
ML-KEM, none of which is proved. SecurePrf pays the terms of key generation and of the engine twice for each run. So a run has
four PRF terms for the streams under shared secrets and pair keys. They are for joint K kg and not for KMAC, and
Statement.JoinedKmac takes them to KMAC. At the counts of Statement.Joined and T = 2^30, the terms of SecurePrf that are numbers
sum to 2^-167.5, 2^-103.5 and 2^-39.5 for one run at 2^64, 2^128 and 2^192 calls, and n runs reach 1 near 2^231.5 / n calls. The
other limits are those of Statement.Joined and Statement.WholeLink. No witness signs after the hand-over, so none shows a win of
this forger.
-/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset
open _root_.Nunatak.Engine (B32 PairKey Field₂)
open _root_.Nunatak.Engine.Keygen (KRec Str64)
open _root_.Nunatak.Whole (Agree BothProg BatchReply Forger corrupt handed played engineLoss)
open _root_.Nunatak.Whole.Bytes (ByteProg others front bytesAt oneRun keygenLoss joint)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Code (Output macWins)
open scoped BigOperators

section Any
variable {F : Field₂} {M : EtaMac} {L : ℕ} {X : _root_.Nunatak.Whole.Runs L} {α : Type} [EarlyRule] (c : Party) (e : B32 ≃ F.E)
  (e' : B32 ≃ M.F) (Fw : PairKey → Nunatak.Engine.Sid → Nunatak.Engine.Wire.Record F M L) (H : Bytes → Out)
  (expand : Rho → Mat) (C : Nunatak.Engine.Wire.Code F M L) (φ : α → Prop)
/-- A second stage that may not open run k. -/
def closed {W : World} (k : ℕ) (p : BothProg X F M W α) : BothProg X F M W α := p.via fun
  | .inl y => (X.guard (· = k) y).via fun z => call (R := Two X.RO (BatchReply F M W)) (.inl z)
  | .inr y => call (R := Two X.RO (BatchReply F M W)) (.inr y)
/-- The hand-over on run k, and whether the result of p meets φ with no slip, no forged body and no fault. -/
def spot (k : ℕ) (p : Key → BothProg X F M (.plain H expand) α) : Prog X.O X.RO Prop := do
  let u ← X.share k (c + 1)
  let v ← X.share k (c + 2)
  match u, v with
  | some u, some v => if Agree c expand u v then
      (fun r => φ r.1.1 ∧ ¬ r.1.2.2 ∧ ¬ r.2) <$> handed c e e' Fw H expand C k u v (p u.key) else pure False
  | _, _ => pure False
/-- The first stage of B, and then that test on a run in J that it did not open. -/
def spotted (J : Set ℕ) (B : Forger X F M (.plain H expand)) (p : B.σ → Key → BothProg X F M (.plain H expand) α) :
    Prog X.O X.RO Prop :=
  B.one >>= fun r => if r.1.1 ∈ J ∧ r.1.1 ∉ r.2 then spot c e e' Fw H expand C φ r.1.1 fun pk => closed r.1.1 (p r.1.2 pk)
    else pure False
end Any

variable {B : Keygen.Hashes} (D : Whole.Outside) (F : Prf B) (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- **The adversary of key generation for run j.** It answers whether a MAC of signing was forged on that run. -/
def forgedRun (j : ℕ) (A : Adversary B) : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Nunatak.Whole.Raw padLen) :=
  letI := EarlyRule.specified
  (Prod.fst <$> (spotted (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) {j} (toJoined c D.O.mac A)
    fun x key => second c D.O.mac (A.rest x.1 key true) x.2 key true).serve
      (others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j) [] : ByteProg field (kem B) padLen Prop)
/-- **The adversary of Statement.Whole for run j.** It makes no call if A names another run or one that it opened, or if an
honest party kept no share. -/
def atRun (j : ℕ) (A : Adversary B) : Whole.Adversary Output where
  σ := (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H j (toJoined c D.O.mac A)).σ
  first := (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H j (toJoined c D.O.mac A)).first
  rest y :=
    let (key, ((k, x), opened), s) := y
    if k = j ∧ k ∉ opened ∧ ∀ i ≠ c, (Nunatak.Engine.Keygen.idealShare c (s.2.1.2 0) i).isSome then
      (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.1 key true).serve (fun
        | .inl m, u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((relay c m u.1).via ((Runs B).guard (· = k))).serve
            (played c F expandA (X := Runs B) (front c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j) key) u.2
        | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m) (x.2, s)
    else pure ⟨.new U8, .new U8⟩
/-- On each path the second stage delivers at most T items of signing. -/
def Carries {β : Type} : Second B β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ b, Carries (k b) T
  | .ask (.inl _) k, T => ∀ r, Carries (k r) T
  | .ask (.inr m) k, T => m.items ≤ T ∧ ∀ r, Carries (k r) (T - m.items)
/-- The terms of run j apart from the MAC's. -/
def runLoss (A : Adversary B) (loss : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Nunatak.Whole.Raw padLen) → ℝ)
    (m b o j : ℕ) : ℝ := loss (forgedRun D F c e e' h g j A) + engineLoss gfField (Whole.budget m b o) (2 * b) o
/-- The bound with the MAC as a PRF. -/
def linkCost (A : Adversary B) (loss : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Nunatak.Whole.Raw padLen) → ℝ)
    (n m b o T : ℕ) : ℝ := ∑ j ∈ range n, (runLoss D F c e e' h g A loss m b o j +
  Code.prfAdvantage D.O.mac (Code.teller T (Whole.forger D (corrupt c) h (atRun D F c g j A))) + T / 2 ^ 256)
/-- **A forged MAC of signing is a win of the forger on some run**, up to the terms of key generation and of the engine. The forger
opens at most b keys and makes at most T tests. -/
def Linked : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (A : Adversary B) (n d r m b o : ℕ), A.Makes n d r m b o →
  forgery D F c e e' h g A ≤ ∑ j ∈ range n, (runLoss D F c e e' h g A (terms F c g d r) m b o j +
    macWins D.O.mac (Whole.forger D (corrupt c) h (atRun D F c g j A))) ∧
  ∀ T, (∀ x key, Carries (A.rest x key true) T) → forgery D F c e e' h g A ≤ linkCost D F c e e' h g A (terms F c g d r) n m b o T ∧
    ∀ j, Wire.world.Pr ((fun S => b < S.keys.length ∨ T < S.tests) <$>
      Code.macGame D.O.mac (Whole.forger D (corrupt c) h (atRun D F c g j A))) = 0
/-- **The bounds from key generation on**, with that bound as the last term. -/
def SecurePrf : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Game.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) K kg (c : Party) (A : Adversary B) (n d r m b o P T : ℕ),
  Reads (B := B) D e e' K kg → A.Short → A.Makes n d r m b o → (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  let F := joint padLen K kg
  Bounds C D c F e e' h g A n m b o P (terms F c g d r) (linkCost D F c e e' h g A (terms F c g d r) n m b o T)

end Refine.Nunatak.Joined

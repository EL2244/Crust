import Selection.Spec.ThresholdReduction
import Selection.Spec.KeyCheck
import Selection.Spec.Callers
/-!
# Unforgeability of the protocol for fixed functions

All hash functions and ciphers (`F`) and the PRF (`f`) are arbitrary fixed functions. The proofs are in
`Selection/Proof/Threshold`.
-/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind

/-- For every scheme over a field, with distinct nonzero points, digests without coins and fewer than `t` corrupt holders. -/
def ForAll (P : Protocol → Prop) : Prop := ∀ G : Protocol, G.Valid → G.corrupt.length < G.t → P G

/-- The three advantages in part (a) of `thm:main`. -/
def advantages (G : Protocol) (F : G.S.Functions) (f : Prf G) (A : G.Forger) : Rat :=
  G.S.probWith F (G.S.preGame (G.reduction A)) + G.S.probWith F (G.crGame (G.collisionFinder A)) +
    G.advPrf F f (G.experiment A)

/-- Part (a) of `thm:main`. Only the requests of round 2 count. -/
def Unforgeable : Prop := ForAll fun G => ∀ F f (A : G.Forger) (q₂ : Nat), (∀ pk, (A pk).AtMost Call.isRound2 q₂) →
  G.S.probWith F (G.game f A) ≤ G.advantages F f A + (q₂ : Rat) / 2 ^ G.S.lam

def Box.Fits (B : Box) (G : Protocol) : Prop := B.degree % 2 = 1 ∧ G.S.r + 2 ≤ B.degree

/-- `prop:keycheck`: no test of the public key, the adversary's output and the state of the sessions tells the box from the
functionality with the simulator. Tests are closed under negation, so the bound holds in both directions. -/
def KeyCheckSound : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ F f (A : G.BoxForger B) (q : Nat),
  (∀ pk sh, (A pk sh).AtMost BoxCall.isCheck q) → ∀ test : G.Outcome → Prog G.S.All Bool,
  G.S.probWith F (G.withPrf f (G.boxPlay B A) >>= test) ≤
    G.S.probWith F (G.withPrf f (G.play (G.ofBox B A)) >>= test) + ((B.degree * q : Nat) : Rat) / 2 ^ G.S.lam

/-- The two together. -/
def UnforgeableOnBox : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ F f (A : G.BoxForger B) (q q₂ : Nat),
  (∀ pk sh, (A pk sh).AtMost BoxCall.isCheck q ∧ (A pk sh).AtMost (BoxCall.leadsTo Call.isRound2) q₂) →
  G.S.probWith F (G.boxGame B f A) ≤ G.advantages F f (G.ofBox B A) + ((B.degree * q + q₂ : Nat) : Rat) / 2 ^ G.S.lam

/-- Behind callers that follow one of the three rules in each session, single use never fails, so every forgery wins. -/
def RulesGiveSingleUse : Prop := ForAll fun G => ∀ rule F f (A : G.Forger),
  let run := G.withPrf f (G.play (G.behind rule A))
  G.S.probWith F (do pure (!G.singleUse (← run).2.2.votes)) = 0 ∧
  G.S.probWith F (run >>= G.forged) = G.S.probWith F (G.game f (G.behind rule A))

/-! ## The calls of the reductions -/

structure Budget where
  (fn sign presign round1 round2 : Nat)

/-- `q.fn` bounds the calls of the functions that `p` selects. -/
def Bounded {G : Protocol} (p : G.S.Query → Bool) (A : G.Forger) (q : Budget) : Prop := ∀ pk,
  (A pk).AtMost (Call.isFn p) q.fn ∧ (A pk).AtMost Call.isSign q.sign ∧ (A pk).AtMost Call.isPresign q.presign ∧
  (A pk).AtMost Call.isRound1 q.round1 ∧ (A pk).AtMost Call.isRound2 q.round2

structure Costs where
  (gen pre mu digest challenge enc check : Nat)

/-- The calls that `p` selects in one run of each algorithm. -/
structure Costs.Hold (c : Costs) (G : Protocol) (p : G.S.Query → Bool) : Prop where
  gen : (G.S.others G.S.gen).AtMost p c.gen
  pre : ∀ owner pk w, (G.S.others (G.S.preBy owner pk w)).AtMost p c.pre
  mu : ∀ msg, (G.S.others (G.mu msg)).AtMost p c.mu
  digest : ∀ pk msg, (G.S.others (G.digest pk msg)).AtMost p c.digest
  challenge : ∀ pub a μ, (G.S.challenge pub a μ).AtMost p c.challenge
  enc : ∀ pub a μ row z, (G.S.others (G.S.enc pub a μ row z)).AtMost p c.enc
  check : ∀ pk μ σ, (G.S.check pk μ σ).AtMost p c.check

/-- The calls of one run of the game, up to the forgery. -/
def Costs.run (c : Costs) (q : Budget) : Nat :=
  c.gen + q.fn + c.pre * q.presign + c.digest * (q.round1 + q.round2) + (c.mu + c.challenge) * q.round2 +
    (c.pre + c.mu + c.challenge + c.enc) * q.sign

def isFnOfPre {S : Scheme} (p : S.Query → Bool) : S.PreQ → Bool | .fn q => p q | _ => false
def PrfQ.isFn {G : Protocol} (p : G.S.Query → Bool) : PrfQ G → Bool | .fn q => p q | _ => false
def PrfQ.isCoins {G : Protocol} : PrfQ G → Bool | .coins .. => true | _ => false
def PrfQ.isMask {G : Protocol} : PrfQ G → Bool | .mask .. => true | _ => false
/-- A mask under a key other than that of a pair `i < j`. -/
def PrfQ.isOddMask {G : Protocol} : PrfQ G → Bool
  | .mask (.pair (i, j)) _ => !decide (i < j)
  | .mask .. => true
  | _ => false

/-- The forger in pre asks for one presignature and makes the calls of `Fin` once for each session and each signature of the
owner. The distinguisher names at most `n q_p + n (n - 1) / 2` keys. -/
def ReductionCalls : Prop := ∀ (G : Protocol) p (A : G.Forger) q (c : Costs), Bounded p A q → c.Hold G p →
  (∀ pk, (G.reduction A pk).AtMost Scheme.PreQ.isPre (q.presign + q.sign) ∧
    (G.reduction A pk).AtMost (isFnOfPre p)
      (q.fn + c.digest * (q.round1 + q.round2) + (c.mu + c.challenge) * (q.presign + q.sign) + c.enc * q.sign + c.mu)) ∧
  (G.collisionFinder A).AtMost p (c.run q + (c.mu + c.digest) * (q.round1 + q.round2 + q.sign + 1)) ∧
  (G.experiment A).AtMost (PrfQ.isFn p) (c.run q + c.mu + c.check) ∧
  (G.experiment A).AtMost PrfQ.isCoins (G.n * q.presign) ∧ (G.experiment A).AtMost PrfQ.isMask (G.n * q.round1) ∧
  (G.experiment A).AtMost PrfQ.isOddMask 0

/-- In calls of the last hash and the `g_j`, the reduction adds `d + c` for each session and each signature of the owner. -/
def ReductionHashCalls : Prop := ∀ (G : Protocol) (A : G.Forger) q, Bounded Scheme.Query.isHash A q → ∀ pk,
  (G.reduction A pk).AtMost Scheme.PreQ.isHash (q.fn + (G.S.d + G.S.c) * (q.presign + q.sign))

/-- With `votes` as a dictionary, the test of single use, which the distinguisher against the PRF runs, is one pass over
the complete requests. -/
def SingleUseInOnePass : Prop := ∀ (G : Protocol) (votes : List (Vote G)),
  G.singleUse votes = (conflict ((votes.filter (G.complete votes)).map fun v => (v.sid, v.digest)) []).isNone

/-- The simulator of the key check adds no call, and the callers add one digest for each request of round 1. -/
def WrapperCalls : Prop := ∀ G : Protocol,
  (∀ B (A : G.BoxForger B) p q, (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo p) q) → ∀ pk, (G.ofBox B A pk).AtMost p q) ∧
  ∀ rule p (A : G.Forger) q (c : Costs), Bounded p A q → c.Hold G p →
    Bounded p (G.behind rule A) { q with fn := q.fn + c.digest * q.round1 }

end Selection.Protocol

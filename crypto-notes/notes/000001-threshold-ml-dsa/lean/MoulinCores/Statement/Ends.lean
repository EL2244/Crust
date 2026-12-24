import MoulinCores.Statement.Engine.Deployed
import MoulinCores.Statement.Engine.First.Translator
import MoulinCores.Statement.Quantum
import Common.Ladder.Statement.Forgery
import Common.LowBits.Statement

/-! # Serac: from key-only forgery to the standard's own game and to its lattice problems

The bounds of the other files end at key-only forgery with all of `t` given. Here they go on to two *ends*. The first is EUF-CMA of the stock signer
with `t₁` alone public (Corollary 3 of proofs/key-only.md, at the prices of `Common/LowBits`: `2^38` signing queries, and linear programs whose time is not counted).
The second is the sum of ML-DSA-65's own instances of MLWE and SelfTargetMSIS. Both are games on ideal draws with a uniform matrix and `H` a classical random oracle.
`Ends` serves each bound that is stated by `joinedBound`, among them those on the engine as specified and on keys. The models and limits are those of the bounds that are read. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset SeedEngine SeedEngine.Setting

/-- The two ends. The stock signer makes at most `L` passes, probed messages begin with `pre`, and `S` is any correct solver of linear inequalities. -/
inductive End | stock (L : ℕ) (pre : Bytes) (S : LowBits.Solver) | lattices
/-- FIPS 204 asks for 814 passes or more. -/
def End.Ok : End → Prop | stock L .. => 814 ≤ L ∧ L ≤ 2 ^ 64 | lattices => True
/-- The forger against the stock signer. It asks for `2^38` signatures, solves for `t₀`, and runs `B` once. -/
def toStock (pre : Bytes) (S : LowBits.Solver) (B : Ladder.KeyOnly .rom) : LowBits.Forger .rom (Bytes × Sig) :=
  LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)
/-- The advantage at an end, for programs that run the key-only forger `B` once. The term of MLWE carries a sign. -/
def End.advantage (B : Ladder.KeyOnly .rom) : End → ℝ
  | stock L pre S => World.rom.euf65 false L (toStock pre S B)
  | lattices => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B)
/-- The bound at an end: the term `e` pays for messages, each test adds `2^-166`, the count `n` of calls pays for collisions, and the factor 1.315 is under 0.4 bit. -/
def endBound (N : Counts) (e : ℝ) (n : ℕ) (y : ℝ) : ℝ := 1.005 * (e + bits 198 + N.tests * bits 166) + 1.315 * (y + n ^ 2 * bits 511)

/-- **The joined bound at both ends,** with no cap on calls. -/
def Ends : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (e : ℝ) (E : End),
  p.Ok → N.tries ≤ 2 ^ 67 → 0 ≤ e → E.Ok →
  joinedBound p N 204 e (endTerm C N A h m) ≤ endBound N e (h + 64 * (m + 1)) (E.advantage (forger N C A))
/-- **The calls at both ends.** Around a forger with `n` calls of the hash, the forger against the stock signer asks for `2^38` signatures and calls the hash
`2^38` times more, and the two solvers call it at most four and three times more. -/
def EndCalls : Prop := ∀ (B : Ladder.KeyOnly .rom) (n : ℕ), (∀ k, Law.Calls (fun _ => true) (B k) n) →
  (∀ pre S k, Law.Calls Sum.isRight (toStock pre S B k) (2 ^ 38) ∧ Law.Calls Sum.isLeft (toStock pre S B k) (2 ^ 38 + n)) ∧
  ∀ a t, Law.Calls (fun _ => true) (Ladder.toMlwe .rom true 55 B a t) (n + 4) ∧ Law.Calls (fun _ => true) (Ladder.toStmsis .rom true B a t) (n + 3)
/-- **Quantum calls under a cap on the depth,** over the ideal steps. Let `W` bound the quantum calls and `D ≤ W` the layers and the classical calls of the hash. The oracle
terms are then at most `D W²/2^504`, which is `2^-96` at `D = 2^64` and `W = 2^172`, where the term of `QuantumNumbers` has passed 1. At this depth a generic search among the challenges makes the end term large from about `W = 2^161`. `QuantumHosts` says that the two
solvers are quantum programs around the adversary. No claim here says this of the forger against the stock signer. -/
def QuantumEnds : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m W D : ℕ) (E : End),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  q ≤ W → d ≤ D → h ≤ D → D ≤ W → (64 * (m + 1)) ^ 2 ≤ D * W → E.Ok →
  Pr (game C N (F.shadow ())) ≤ bits 198 + N.tests * bits 166 + 1.306 * (E.advantage (forger N C (F.shadow ())) + D * W ^ 2 * bits 504)

namespace Run
open Frame
/-- **From the messages of batches and of signing to both ends, second kind,** for one deployment. The model is that of `JoinedOnEngine`. -/
def EndsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (N : Counts) (d : Chains) (k : ℕ) (ε : ℝ) (E : End), D.Ok k → d.Serve p N →
  F.rings.Ok ε → 0 ≤ ε → E.Ok → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), #C ≤ p.f → C'.1 = widen p C →
  ∀ (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m b : ℕ), (∀ w, MailCalls (P w) h h' h'' m) → (∀ w, Names (P w) b) →
    let m' := F.perMove * m
    onMessagesShown d.draw N (D.rules C C') P ≤ F.error k h'' m b +
      endBound N ((h' + m') * ε) (h + 4 * m + 132 * m' + 64) (E.advantage (forger N C (joinedAdversary N (D.rules C C') P)))
/-- **The same for the first kind,** in the model of `First.JoinedOnEngine`. -/
def First.EndsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (D : F.Deployment) (N : Counts) (d : Chains) (k : ℕ) (ε : ℝ)
  (E : End), D.Ok k → F.tagged → (∀ c, panel c ⊆ F.preparers c) → d.Serve p N → Wire.First.Ok F.rings panel ε → 0 ≤ ε → E.Ok →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), #C ≤ p.f → C'.1 = widen p C →
  ∀ (P : Opened → MailPlayer F C C' (Bytes × Sig)) (h h' h'' m b : ℕ), (∀ w, MailCalls (P w) h h' h'' m) → (∀ w, Names (P w) b) →
    let m' := F.perMove * m; let X := D.rules C C'
    onMessages panel N d.draw X opened P ≤ F.error k h'' m b + endBound N ((h' + 4 * m') * ε) (h + 4 * m + 68 * m' + 64)
      (E.advantage (forger N C (Wire.First.translate panel C C'.1 N (Wire.First.moving roundings (feigning fun w => translate panel N X (through X (P w)))))))
/-- **The forger's calls in the first kind, by the kind of move,** as `HeardCounts` gives them in the second: twelve for each step after the message, one for each index of a batch
when a party takes a pass, and none for other moves. -/
def First.MoveCounts : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C')
  (N : Counts) (P : Opened → MailPlayer F C C' (Bytes × Sig)) (h l c : ℕ), (∀ w, (P w).Calls Sum.isLeft h ∧
    (P w).Calls (fun | .inr (.late ..) => true | _ => false) l ∧ (P w).Calls (fun | .inr (.collect ..) => true | _ => false) c) →
  ∀ key, Law.Calls (fun _ => true) (forger N C (Wire.First.translate panel C C'.1 N
    (Wire.First.moving roundings (feigning fun w => translate panel N X (through X (P w))))) key) (h + 12 * l + F.most * c)
/-- **The forgers make no draw under a condition.** The engine's simulator runs only programs of requests that it has read, and on these its step `spoils` does nothing. -/
def NeverSpoils : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (k : ℕ), Joined X k →
  ∀ x y, X.profile.parse x = some y → ∀ M t rid T, spoils M y.prog t rid T = pure T
end Run

end MoulinCores

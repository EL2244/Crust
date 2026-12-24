import MoulinMajority.Model.Bytes.ManyKeys
import Common.Hardness
/-! # From the folder's game on one KEM key to the usual IND-CCA game

`Kem.game` has two phases: it decapsulates each ciphertext until the caller asks for the challenge, and refuses the challenge from then
on. The usual game `Common.Kem.cca` gives the challenge at the start. The solver `toStandard` keeps the challenge until it is asked for,
forwards each decapsulation, and gives up if the caller decapsulates the challenge too early. This costs the number of decapsulations
times the spread, which is the largest chance of one ciphertext under a key, in the mean over keys.

*The spread is a premise on the KEM.* Coins have 32 bytes, so it is at least 2^-256. It passes 2^-256 by at most the chance that a key sends two
coins to one ciphertext, and also by at most the chance δ that the holder of the secret key does not recover the coins. The second bound is
too weak for the joined claims: at δ = 2^-174.8 their term is void or nearly so. They need a spread near 2^-255, a premise on ML-KEM's hashes,
which all but a share 2^-182 of the functions PRF meet (Corollary 7 of proofs/varve-padding.md). Ding, Esgin, Sakzad and Steinfeld (eprint 2022/1757)
bound the first chance by 2^-1687 for Kyber1024 with a random oracle. No claim computes the spread of ML-KEM. The cap of 2^-255 on equal ciphertexts in
the bounds on bytes holds the spread only near 2^-128 (by hand), where the term is void.

*How ML-KEM-1024 is read.* The three functions stand for KeyGen_internal, Encaps_internal and Decaps_internal, made total on all strings. A
string of another length gets a fixed key, since a form that reads the first 1,568 bytes alone falls to one decapsulation. By reading, the solvers decapsulate strings of 1,568 bytes alone, and no claim says so. The
usual game here makes no check of inputs, and decapsulation always gives a key, as with implicit rejection. These folders hold stand-ins alone.

*Limits.* The hashes of the KEM are no oracles of the game, and work is not counted. So no count of calls bounds the advantage: a caller with
no call that tries all coins wins (`CountsSeeNoWork`), and a bound has content only for the named solver, priced by a reader. No form reaches
a game with ML-KEM's hashes as quantum oracles. The count e takes all decapsulations, also those after the challenge, so the term is loose.
The advantage is the gap of two chances without its sign, which is twice the advantage in guessing a bit. -/
noncomputable section
namespace MoulinMajority.StandardKem
open Classical Finset Common

/-- The KEM with its seed and its coins drawn uniformly. -/
def drawn (K : Kem) : Common.Kem Empty Nothing Coins :=
  ⟨Bytes, Bytes, Bytes, K.gen <$> sample (unif Dig), fun ek => K.enc ek <$> sample (unif Coins), fun dk ct => pure (K.dec dk ct)⟩
/-- The calls of the usual game: a decapsulation gives a key, or none for the challenge. -/
abbrev Decaps := Two Nothing fun _ : Bytes => Option Coins
/-- The advantage of D in the usual game. Its input is the public key, the challenge and the real or uniform key. -/
def standard (K : Kem) (D : Bytes × Bytes × Coins → Prog (Empty ⊕ Bytes) Decaps Prop) : ℝ := |(drawn K).cca Env.closed D|
/-- The largest chance of one ciphertext under a key, in the mean over keys. -/
def spread (K : Kem) : ℝ := (mean (unif Dig) fun d => ⨆ ct, (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}).toReal
/-- The solver. Its state is the challenge, a mark that it was asked for, and a mark that it was decapsulated before. -/
def toStandard : Layer Bytes CcaReply Bool (Bytes × Bytes × Coins) Decaps Prop where
  σ := (Bytes × Coins) × Bool × Bool
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (y.1, y.2, false, false)
  host
    | none, s => pure (s.1, s.1, true, s.2.2)
    | some ct, s => .ask (.inl (.inr ct)) fun r => .ret (r, s.1, s.2.1, s.2.2 || decide (¬ s.2.1 ∧ ct = s.1.1))
  last b s := pure (b ∧ ¬ s.2.2)

/-- **The step**, for a caller with at most e decapsulations. The solver makes no more. -/
def Step : Prop := ∀ (K : Kem) (D : Bytes → Prog (Option Bytes) CcaReply Bool) (e : ℕ), (∀ y, Law.Calls Option.isSome (D y) e) →
  K.cca D ≤ standard K (toStandard.run D) + e * spread K ∧ ∀ y, Law.Calls (fun _ => true) (toStandard.run D y) e
/-- **From many keys to the usual game**, for any caller B of the KEM at all hosts, with one term for each ciphertext and host. -/
def ManyToOne : Prop := ∀ (G : Setup) (k : Kit G) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) (e : ℕ) (ε : ℝ),
  (∀ m < k.m, ∀ p, k.host p = p → Sends (fun _ => false) ((toKem k m p).run B) e ∧ standard k.K (toStandard.run ((toKem k m p).run B)) ≤ ε) →
  ManyKeys.advantage k B ≤ k.m * #{p | k.host p = p} * (ε + e * spread k.K)
/-- The least value of the spread, a condition that gives it, and two upper bounds: by the keys that are not one to one, and by the failures
of any function that recovers the coins from the secret key and the ciphertext. -/
def SpreadFloor : Prop := ∀ K : Kem, let ct (d c) := (K.enc (K.gen d).1 c).1
  1 / 2 ^ 256 ≤ spread K ∧ ((∀ d, Function.Injective (ct d)) → spread K = 1 / 2 ^ 256) ∧
  spread K ≤ 1 / 2 ^ 256 + ((unif Dig).toOuterMeasure {d | ¬ Function.Injective (ct d)}).toReal ∧
  ∀ recover : Bytes → Bytes → Coins,
    spread K ≤ 1 / 2 ^ 256 + ((unif (Dig × Coins)).toOuterMeasure {x | recover (K.gen x.1).2 (ct x.1 x.2) ≠ x.2}).toReal
/-- **A control.** Under a KEM with one ciphertext and no failure, a caller with one decapsulation wins the game in two phases, while the
solver around it has no advantage. So this solver needs the term. The KEM falls to other solvers in the usual game too. -/
def NeedsSpread : Prop := ∃ (K : Kem) (D : Bytes → Prog (Option Bytes) CcaReply Bool), K.fail = 0 ∧ spread K = 1 ∧
  (∀ y, Law.Calls Option.isSome (D y) 1) ∧ K.cca D = 1 - 1 / 2 ^ 256 ∧ standard K (toStandard.run D) = 0
/-- **A control.** The solver keeps the advantage of a caller that decapsulates nothing, so it is no program that always gives up. -/
def KeepsAdvantage : Prop := ∀ (K : Kem) (D : Bytes → Prog (Option Bytes) CcaReply Bool), (∀ y, Law.Calls Option.isSome (D y) 0) →
  standard K (toStandard.run D) = K.cca D
/-- **A limit.** Under each KEM with the least spread by the condition above, some caller with no decapsulation wins through the solver. -/
def CountsSeeNoWork : Prop := ∀ K : Kem, (∀ d, Function.Injective fun c => (K.enc (K.gen d).1 c).1) →
  ∃ D : Bytes → Prog (Option Bytes) CcaReply Bool, (∀ y, Law.Calls Option.isSome (D y) 0) ∧ standard K (toStandard.run D) = 1 - 1 / 2 ^ 256
end MoulinMajority.StandardKem

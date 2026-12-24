import Common.Threshold.Statement.Votes
import Common.Threshold.Statement.Adaptive
/-! # The list of votes with a signer that may give up

An honest signer that gives up has approved and sends no valid vote, so the honest coordinator blames it, and may have no
signature. The claims here bound that chance. They split the keys into good keys and the rest. A fresh key is bad with
chance at most `ε`, and under a good key one signature fails with chance at most `δ`, on each message. Then an adversary
that asks for `q` signatures among `N` machines stalls a session or frames a party with chance at most `N ε + q δ`. The
count is needed, since an adversary may run sessions until a signer gives up. The limits in the header of
`Statement/Votes` hold here too.

There are two forms. At fixed oracles the premise speaks of those oracles, and no instance at ML-DSA-65 is shown. In the
random oracle model the premise holds whatever values a bounded number of earlier calls have fixed, and ML-DSA-65 meets
it (`Statement/Mldsa`). The split of keys is needed there: with `ε = 0` either premise forces `δ ≥ 0.63` at the standard's
814 passes (`MldsaNotEveryKey`). The premises are made for a signer that draws its own randomness. For one that draws
nothing they allow no `δ` between 0 and 1 (`NoDrawNoMiddle`). -/
noncomputable section
namespace Common.Threshold
/-- Marks the commands to sign. -/
def Move.isSign {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} : Move S → Bool
  | .step _ _ (.inl (.sign _)) => true
  | _ => false
namespace Witness
open Classical Finset Function

variable {Q : Type} {R : Q → Type} {N : ℕ} (Γ : SigScheme Q R)

/-- A fresh key lies outside `G` with chance at most `ε`. -/
def RareOutside (E : Env Q R) (G : Γ.PK × Γ.SK → Prop) (ε : ℝ) : Prop := E.Pr ((¬ G ·) <$> Γ.keygen) ≤ ε
/-- At the fixed oracle `g`, under each key in `G` and on each message, the signer gives a signature that the verifier
accepts, except with chance `δ`. -/
def SignsUnder (g : (x : Q) → R x) (G : Γ.PK × Γ.SK → Prop) (δ : ℝ) : Prop := ∀ k, G k → ∀ m,
  1 - δ ≤ (fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m) True).toReal
/-- The same under random oracles, from each table `T` that has fixed at most `n` values, whatever they are. The set `G`
does not read the oracles, so this suits a scheme whose pairs of keys do not depend on them. -/
def SignsUnderRandom (ν : (x : Q) → PMF (R x)) (G : Γ.PK × Γ.SK → Prop) (n : ℕ) (δ : ℝ) : Prop := ∀ k, G k → ∀ m
  (T : (x : Q) → Option (R x)), {x | T x ≠ none}.encard ≤ n →
  1 - δ ≤ (lazy ν (Γ.sign k.2 m >>= verifyOpt Γ k m) T True).toReal
/-- Each algorithm of `Γ` makes at most `c` oracle calls. -/
def Costs (c : ℕ) : Prop := Γ.keygen.Calls (fun _ => true) c ∧ (∀ sk m, (Γ.sign sk m).Calls (fun _ => true) c) ∧
  ∀ pk m s, (Γ.verify pk m s).Calls (fun _ => true) c
/-- The adversary gives at most `q` commands to sign, makes at most `s` steps of any kind (commands, deliveries and ticks,
refused ones too) and at most `h` oracle calls. -/
def Counted {τ : Types} {S : Scheme τ Q R} {α : Type} (A : Adversary S α) (q s h : ℕ) : Prop :=
  ∀ x, (A x).Calls Move.isSign q ∧ (A x).Calls Move.isStep s ∧ (A x).Calls Move.isOracle h

/-- **The votes meet the goals with a signer that may give up, at fixed oracles.** An adversary that gives at most `q`
commands to sign stalls a session, or frames a party, with chance at most `N ε + q δ`. -/
def VotesMeetExcept : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)) (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) (q : ℕ), DetVerifier Γ → 0 ≤ δ →
  RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ →
  let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  (∀ A, (∀ x, (A x).Calls Move.isSign q) → M.adv (.fixed g) C (M.stalled W 1) A ≤ N * ε + q * δ) ∧
  ∀ A, (∀ x, (A x).Calls Move.isSign q) → M.adv (.fixed g) C M.framed A ≤ N * ε + q * δ
/-- **The same in the random oracle model**, for oracles whose answers range over countable types. The set-up, the steps
and the adversary's own calls fix at most `h + c (N + s)` values, and the premise on the signer is asked up to that
number. -/
def VotesMeetRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ x, Countable (R x)] (N : ℕ) (Γ : SigScheme Q R)
  (code : Ballot N → Bytes) (ν : (x : Q) → PMF (R x)) (C : Finset (Fin N)) (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ)
  (q s h c : ℕ), DetVerifier Γ → Costs Γ c → 0 ≤ δ →
  RareOutside Γ (.random ν) G ε → SignsUnderRandom Γ ν G (h + c * (N + s)) δ →
  let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  (∀ A, Counted A q s h → M.adv (.random ν) C (M.stalled W 1) A ≤ N * ε + q * δ) ∧
  ∀ A, Counted A q s h → M.adv (.random ν) C M.framed A ≤ N * ε + q * δ

/-- **A control.** With nobody corrupt and one signer `j`, the network that starts the honest coordinator, carries the vote
and ticks stalls the session, and frames `j`, at least as often as one signature on the ballot fails under a fresh key. So
a bound for a signer that may give up cannot be 0. -/
def GivingUpLoses : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (r : Request (VoteTypes N Γ)) (j : Fin N), DetVerifier Γ → Drivable ∅ r → r.signers = {j} →
  let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair; let m := code (ballotOf r)
  FixedAndRandom fun E =>
    let fails := 1 - E.Pr (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)
    fails ≤ M.adv E ∅ (M.stalled W 1) (network code fair ∅ r) ∧
      fails ≤ M.adv E ∅ M.framed fun x => (·, j, ()) <$> network code fair ∅ r x
/-- **A limit of the premises.** For a signer that draws nothing, such as the deterministic variant of FIPS 204, a bound
below 1 is a bound of 0. At fixed oracles, one message that fails under a key puts that key outside `G`. Under random
oracles, a table with room for `2 c` more values can hold those of a run that fails, so a key under which the signer can
fail at all lies outside `G`. -/
def NoDrawNoMiddle : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (G : Γ.PK × Γ.SK → Prop) (δ : ℝ),
  DetVerifier Γ → (∀ sk m, NoDraw (Γ.sign sk m)) → δ < 1 → (∀ g, SignsUnder Γ g G δ → SignsUnder Γ g G 0) ∧
  ∀ ν c n, Costs Γ c → SignsUnderRandom Γ ν G (n + 2 * c) δ → SignsUnderRandom Γ ν G n 0

/-- A toy with no oracle. One key in four is bad, and under it the signer always gives up. Under a good key it gives up
on the toss of a coin. A signature is the message itself, and the verifier refuses anything else. -/
abbrev moody : SigScheme Empty fun _ => Unit where
  PK := Unit
  SK := Bool
  Sig := Bytes
  keygen := (fun x : Fin 4 => ((), decide (x ≠ 0))) <$> sample (unif (Fin 4))
  sign good m := (fun coin : Bool => if good && coin then some m else none) <$> sample (unif Bool)
  verify _ m s := pure (s = m)
/-- One party, which is the only signer and the coordinator. -/
def soloRequest (m : Bytes) : Request (VoteTypes 1 moody) := ⟨⟨(1, univ), ⟨1, univ, ()⟩⟩, univ, m, (0, 0)⟩
/-- **The premises can be met strictly between 0 and 1.** The toy meets both forms with `ε = 1/4` and `δ = 1/2`, with no
smaller `δ`, and with no `δ` below 1 if all keys count as good. With one party and one command to sign, the network
stalls the session and frames the party with a chance between `5/8` and the bound `ε + δ = 3/4`. -/
def MoodyMeets : Prop :=
  let G (k : Unit × Bool) : Prop := k.2 = true; let g : (x : Empty) → Unit := fun _ => ()
  DetVerifier moody ∧ Costs moody 0 ∧ RareOutside moody (.fixed g) G (1 / 4) ∧ SignsUnder moody g G (1 / 2) ∧
  (∀ ν n, RareOutside moody (.random ν) G (1 / 4) ∧ SignsUnderRandom moody ν G n (1 / 2)) ∧
  (∀ δ < 1 / 2, ¬ SignsUnder moody g G δ) ∧ (∀ δ < 1, ¬ SignsUnder moody g (fun _ => True) δ) ∧
  ∀ (code : Ballot 1 → Bytes) (m : Bytes),
    let M := voteModel (Γ := moody) code fair; let A := network code fair ∅ (soloRequest m)
    M.adv (.fixed g) ∅ (M.stalled (voteWire code fair) 1) A ∈ Set.Icc (5 / 8 : ℝ) (3 / 4) ∧
      M.adv (.fixed g) ∅ M.framed (fun x => (·, 0, ()) <$> A x) ∈ Set.Icc (5 / 8 : ℝ) (3 / 4)
end Witness
end Common.Threshold

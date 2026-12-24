import Gyre.Party.Many.Quantum.Statement.Translator
import Gyre.Party.Many.Statement.Rules
import Gyre.Band.Records.Quantum.Statement
import Quantum.Lift.Statement.Lift
/-! # The party on bytes with many records and resharing, against quantum queries to cSHAKE256

The chain of `Gyre.Party.Many.Statement.Claim` with no count of calls of the hash: seeds by three uses of the game Hide (`Drawn.SeedsBy`, in
`Gyre.Party.Many.Statement.Rules`), the translator up to a collision among honest digests (`TranslatesBy`), and the bounds of `Gyre.Records.Quantum` and
`Gyre.Band.Records.Quantum`. With the old committee fit, the decoder of the code and the typed newcomer can differ only where vectors of honest givers
disagree, and the typed game of those bounds counts that as a win. A quantum adversary queries the hash in superposition and makes all other moves classically. `Statement/Prices` gives numbers.

Scope. The game is that of `Gyre.Party.Many.Statement.Game`, on the machine of the specification, which is written by hand. Corruption is static, and the
forgery is the ordinary one, under a key that an honest party has stored. A key is protected while its committees are within their bounds. One honest gift
to an unfit committee ends that, and the approvals of one fit committee excuse a message for ever. One width of masks serves all keys. One test of the game
stands for what the claims leave out: a newcomer is handed no share from an unfit committee. The callers keep three rules that the specification
does not print. They store a name once, sign a link key only beside a valid old record, and use no record above the caps `p.T` and `p.f`. The proof of Theorem 5 in proofs/gyre-links.md
hides the bytes behind link seeds and pays for a late preimage of a name in a purpose. Here link seeds are drawn, and the second rule stands in place of that
term. `Ends` holds of the seeds `ρ` on which a caller can build a key. It is free, and where it never holds no key is stored and nobody wins. No claim says
that a batch ends or that the share a newcomer stores fits the key, and no witness in `Gyre.Party.Many.Quantum.Witness` runs a signing task. Those in
`Gyre.Party.Many.Witness.Signs` run one in the same game, on toy primitives.

Premises. The setup caps the members of a record by `p.T ≤ 128` and has as many places for keys that are not honest, which serve all records. It has the rows
of the code, at most `2^20` parties and at most `2^24` rows. The decoder meets its specification. `κ` is tied to ML-DSA-87 and ML-KEM-1024 by the premise `Sizes` alone.
There are under `2^64` moves beside the hash. `K` caps the link seeds, `NG` the key generations that open and `N` the attempts under all keys. `a`, `F` and `G`
count moves, bytes over nine and frames, and no premise ties `K` or `p.procs` to them. The labels of cSHAKE256 are random functions, and the hash `H` of
FIPS 204 and ExpandA are fixed functions.

The bound. It ends at the signer on ideal draws that shows all of `t` and makes at most `L ≥ 6` passes (FIPS 204 allows 814 or more). No claim here goes on
to `t₁` alone or to FIPS 204 as written. It has `NG` terms for that signer, `NG N` for MLWE with short masks, a term on ExpandA that is a premise for a fixed
function, one term for each honest identity key, and `2 p.T K` terms each of IND-CCA security and of failure of the KEM. Equal identity keys, link keys and
ciphertexts, and link keys that a task names before they are shown, add terms that the primitives set. Session seeds hide at `2^-249` and batch keys at
`2^-256`, so these terms are void from `d q = 2^247` and `2^254` on. The term for hash chains is that of the caps `p.T` and `p.f` for every record.

The solvers. Each term of a hard problem is a mean over the translator's private table `g`, which has a value for each input below `2^64` bytes. The circuits
of `StaysQuantum` hold `g` at no charge, and `Reads` counts what they read of it. A query is also parsed into its typed input, which is unique by
`Gyre.Party.Many.OneToOne`. The solvers hold the private random oracles of `Gyre.Records.Quantum.Statement.Stays`, on infinite domains and with the kinds of
limits listed there. `Gyre.Prf.Records` puts PRFs that are secure against quantum queries in place of the table and the oracles. The answer to a query also
reads lists of disclosed seeds, dealings, opened batches and streams, which needs a scan at each query or a memory that can be read in superposition. The
terms of hard problems say something only with such a memory. At the sizes of `Corner` a scan of the disclosed seeds at each of `2^96` queries costs over
`2^158` bit operations, which voids the terms of the KEM, and at 128 members the scans of the solvers for the key cost `2^186` to `2^195` (all estimated). Each
solver first draws all identity keys, `K` link keys and `2 p.T K` encapsulations. No claim bounds time. -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Quantum
open Gyre.Engine (Setup stockLayer mlweLayer AtMost privately)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Typed.Lifted (circuit played)
open Gyre.Records (Public distinguisher)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (busy chained parted sizes rooted online spent onlineLayer clientLayer forgerLayer distinguisherLayer)
open Gyre.Band.Records.Lifted (banded bandLayer)
open Gyre.Party.Bridge (Sizes digestOf mat suiteOf)
open scoped BigOperators
variable {p : Setup} (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat)

/-- The terms of the identity signatures and of the KEM, for a typed adversary. -/
def linkTerms (wide : Bool) (𝒯 : Records.Typed.Adversary p (primitives p κ K)) (NG N : ℕ) : ℝ :=
  Records.linkTerms (client enc (mat E) (suiteOf wide) H E NG N 𝒯)
/-- The terms of ML-DSA-65, of its MLWE instance for short masks and of ExpandA, with `2^-299` for each key generation and attempt. -/
def keyTerms (wide : Bool) (𝒯 : Records.Typed.Adversary p (primitives p κ K)) (NG N L : ℕ) : ℝ := let W := World.plain H E
  if wide then ∑ g ∈ range NG, W.euf65 true L (Band.toStock W L (banded enc (mat E) H E g N 𝒯)) +
      NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)
  else ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (online enc (mat E) H E g N 𝒯)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (online enc (mat E) H E g N 𝒯) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299)
/-- The root of `win` is at most the root of the typed bound with `e₁`, `alike`, `ahead`, the gains `e` and the collisions of secrets and of fresh bytes in
`Drawn.guessed` added, plus the gains `y`. Here `e₁` is the gain
in collisions, `(x, e₂)` in hiding batch keys, `e₃` in hash chains, and `(y, e)` in hiding seeds. -/
def Under (win : ℝ) (wide : Bool) (Ends : Rho → Prop) (𝒜 : Adversary p) (NG N L a G : ℕ) (e₁ x e₂ e₃ : ℝ) (y e : Fin 3 → ℝ) : Prop :=
  let 𝒯 g := translatorOn κ K wide H E Ends g 𝒜
  Near win ((𝔼 g, linkTerms κ K H E wide (𝒯 g) NG N) +
      rooted p (primitives p κ K) (movesOf a G) e₁ x e₂ e₃ (𝔼 g, keyTerms κ K H E wide (𝒯 g) NG N L))
    (y 0 + y 1 + y 2) (e₁ + alike p κ + ahead p κ K a + e 0 + e 1 + e 2 + Drawn.guessed p K 0 a)
/-- The chance of a forgery in the game on bytes. -/
def forged (wide : Bool) (Ends : Rho → Prop) (dec : Decoder) (𝒜 : Adversary p) (NG N : ℕ) : ℝ :=
  game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜
/-- What the claims ask of the setup, the primitives, the decoder and the counts. -/
def Premises (wide : Bool) (p : Setup) (κ : Fixed) (dec : Decoder) (L a : ℕ) : Prop :=
  Coded wide p ∧ p.N ≤ 2 ^ 20 ∧ p.rows ≤ 2 ^ 24 ∧ Sizes κ ∧ dec.Good ∧ a < 2 ^ 64 ∧ 6 ≤ L
/-- For each adversary, at its own gains in the games on the hash. -/
def ByRules : Prop := ∀ wide (p : Setup) κ K H E Ends dec (𝒜 : Adversary p) (NG N L a F G : ℕ) (e₁ x e₂ e₃ : ℝ) (y e : Fin 3 → ℝ),
  Premises wide p κ dec L a → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → (∀ i, 0 ≤ y i ∧ 0 ≤ e i) → Meets κ K 𝒜 a F G e₁ x e₂ e₃ → Drawn.Hides K 𝒜 a y e →
  Under κ K H E (forged κ K H E wide Ends dec 𝒜 NG N) wide Ends 𝒜 NG N L a G e₁ x e₂ e₃ y e
/-- The gains of a quantum adversary in collisions and in hash chains, at the counts of the translator. -/
def collided (p : Setup) (q d h a F G : ℕ) : ℝ := let c : ℝ := 2 * busy p * movesOf a G + 2 * own p a F
  min (collisionBound (3 * q + 2 * h) (3 * d + 2 * h) c (1 / 2 ^ 512)) (collisionBound (3 * q) (3 * d) (c + 2 * h) (1 / 2 ^ 512))
def chains (p : Setup) (κ : Fixed) (K q d h a F G : ℕ) : ℝ :=
  let n : ℝ := chained p (primitives p κ K) * movesOf a G + own p a F; let m : ℝ := parted p * movesOf a G + own p a F
  let z := sizes p (primitives p κ K); let ε := Records.Late.share p
  min (chainBound z ε (q + h) (d + h) n m) (chainBound z ε q d (n + h) (m + h))
/-- `Under` at the gains of an adversary with `q` queries in `d` layers and `h` classical calls of the hash. -/
def Quantumly (win : ℝ) (wide : Bool) (Ends : Rho → Prop) (𝒜 : Adversary p) (NG N L a F G q d h : ℕ) : Prop :=
  Under κ K H E win wide Ends 𝒜 NG N L a G (collided p q d h a F G) (2 * √(d * q / 2 ^ 256)) ((own p a F + h) / 2 ^ 256) (chains p κ K q d h a F G)
    (fun i => 2 * √(d * q * Drawn.masses K a i)) fun i => h * Drawn.masses K a i
/-- A quantum adversary on bytes. -/
abbrev Circuit (p : Setup) := Attacker (Fin p.N → Bytes) (Move p) Move.Reply (Bytes × Bytes × Sig)
/-- A quantum adversary with `a` other moves, and deliveries within `F` and `G`. -/
def AgainstQuantum : Prop := ∀ wide (p : Setup) κ K H E Ends dec (A : Circuit p) (NG N L a F G q d h : ℕ),
  Premises wide p κ dec L a → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  Quantumly κ K H E (forged κ K H E wide Ends dec A.shadow NG N) wide Ends A.shadow NG N L a F G q d h
/-- The game answers a call of the hash from its table, with no draw and no change of state, so `Quantum.Born` applies. -/
def Tables : Prop := ∀ (p : Setup) (κ : Fixed) (K : ℕ) ids (g : Table) (M : Machine) links wide,
  Law.Pointwise isHash (fun _ : Empty => false) 0 (answer (p := p) κ K ids g M links wide)
/-- The code of `translatorOn`. -/
def code (wide : Bool) (Ends : Rho → Prop) (g : Table) : Code (Fin p.N → Bytes) (Move.Reply (p := p)) (Bytes × Bytes × Sig) (Public p.N (primitives p κ K))
    (Replies p κ K) (Digest × Bytes × Sig) := ⟨Public p.N (primitives p κ K) × Desk p, fun k => pure (keysOf κ K k, k, .empty),
  fun x s => (fun r => (r.1, s.1, r.2)) <$> (answerQ κ K wide H E Ends s.1 x s.2).via fun | .inl y => call y | .inr y => pure (g y),
  fun a _ => pure (digestOf a.1, a.2)⟩
/-- The translator around a quantum adversary is a quantum adversary of the typed game: the adversary's own circuit inside that code, with
the same queries and layers, one typed value for each query, and the translator's classical calls added. -/
def StaysQuantum : Prop := ∀ wide (p : Setup) κ K H E Ends (A : Circuit p) (a F G q d h : ℕ) g y,
  A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let B := (A.inside (code κ K H E wide Ends g)).trimmed Sum.isLeft y (own p a F + h)
  B.Caps Sum.isLeft 1 q d (own p a F + h) ∧ ∀ k, Same (translatorOn κ K wide H E Ends g A.shadow k) (B.shadow k) ∧
    Law.Calls Sum.isRight (B.shadow k) (movesOf a G)
/-- The terms of the bound are those of that circuit. -/
def Joins : Prop := ∀ wide (p : Setup) κ K H E Ends (A : Circuit p) (NG N L a F G q d h : ℕ) g y,
  A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let B := (A.inside (code κ K H E wide Ends g)).trimmed Sum.isLeft y (own p a F + h)
  let 𝒯 := translatorOn κ K wide H E Ends g A.shadow
  linkTerms κ K H E wide 𝒯 NG N = linkTerms κ K H E wide B.shadow NG N ∧ keyTerms κ K H E wide 𝒯 NG N L = keyTerms κ K H E wide B.shadow NG N L
/-- Each term of a hard problem is the advantage of named code around that circuit. It keeps the queries and layers, answers a query by 1 or 5 values of
private oracles, and makes `m` or `n` classical calls of them. Its requests for signatures and decapsulations are counted. -/
def ByCircuits : Prop := ∀ wide (p : Setup) κ K H E Ends (A : Circuit p) (NG N L a F G q d h : ℕ) g y,
  A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let π := primitives p κ K; let W := World.plain H E; let a' := movesOf a G; let h' := own p a F + h
  let n := spent p * (a' + 2) + 5 * h'; let m := busy p * (a' + 2) + h'
  let B := (A.inside (code κ K H E wide Ends g)).trimmed Sum.isLeft y h'
  let 𝒯 := translatorOn κ K wide H E Ends g A.shadow; let C := client enc (mat E) (suiteOf wide) H E NG N 𝒯
  let cl := bif wide then Band.Records.Lifted.clientLayer (p := p) (π := π) enc (mat E) H E NG N else clientLayer enc (mat E) H E NG N
  (∀ i, π.sig.euf Env.closed (Records.forger p.C C i) = π.sig.euf Env.closed (played B cl (forgerLayer i) m) ∧
    (circuit B cl (forgerLayer i) m).Caps (privately _ _) 1 q d m ∧ ∀ k, AtMost Sum.isRight (played B cl (forgerLayer i) m k) ((p.T + 1) * a')) ∧
  (∀ i l, π.kem.cca Env.closed (distinguisher p.C C i l) = π.kem.cca Env.closed (played B cl (distinguisherLayer i l) m) ∧
    (circuit B cl (distinguisherLayer i l) m).Caps (privately _ _) 1 q d m ∧ ∀ x, AtMost Sum.isRight (played B cl (distinguisherLayer i l) m x) (p.T * a')) ∧
  ∀ j, bif wide then let on := bandLayer (p := p) (π := π) enc (mat E) H E j N; let S := Band.Engine.stockLayer H E L pure
    W.euf65 true L (Band.toStock W L (banded enc (mat E) H E j N 𝒯)) = W.euf65 true L (played (β' := Bytes × Sig) B on S n) ∧
      (circuit B on S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) B on S n k) N
  else let on := onlineLayer (p := p) (π := π) enc (mat E) H E j N; let S := stockLayer H E L pure
    (W.euf65 true L (Online.toStock W L (online enc (mat E) H E j N 𝒯)) = W.euf65 true L (played (β' := Bytes × Sig) B on S n) ∧
      (circuit B on S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) B on S n k) N) ∧
    ∀ τ, W.mlwe65 (Online.toMlwe W false L (online enc (mat E) H E j N 𝒯) τ) = W.mlwe65 (Function.curry (played B on (mlweLayer H E L false τ) n)) ∧
      (circuit B on (mlweLayer H E L false τ) n).Caps (privately _ _) 5 q d n
end Gyre.Party.Many.Lifted

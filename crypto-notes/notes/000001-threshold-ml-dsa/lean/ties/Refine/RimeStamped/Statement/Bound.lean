import Refine.RimeStamped.Statement.Game
import Refine.RimeStamped.Statement.OuterBound
/-! # The bound on forgery in the stamped form, for the code

The right sides are those of Statement/OuterBound for the adversary behind the front. They read the inner game at twice the
messages, at 2 Q_off + 1 offers and at one more session, add a term for zero outputs of the hash, and sum over the honest parties where some party
made at most Q_g runs. Their terms are MLWE at the law of a piece and at three laws for the columns, SelfTargetMSIS, the
distances of the opening sampler, ML-KEM-1024, F, and forgeries under identity keys. Two of the three laws are narrower than
a column, with widths that the claim leaves free, and their factors are about 2^174, 2^130 and 2^74. The right side is at
least 1 at 2^249 classical calls, and no claim gives a NIST level.

The wins. If pair holds, the output verifies under a context that 66 bytes head, and no honest party answered a session on
the rest of the context and the message, under any stamp. Otherwise the point of the output is the pick of no attempt that
all honest signers of a session on this context and message answered. The second win also counts a signature under a
shorter context. It does not limit a request to one signature, since a session can release several points. HashML-DSA and
an external message hash are no wins, and no claim here is on strong unforgeability. A released signature is also a plain
ML-DSA-87 signature under a context that no application approved.

Limits:
* SHAKE256 and SHAKE128 are random oracles. The premise asks that the outside calls compute the game's tables, which no
  single instance does, that with the bodies of hash.rs included. A call of SHAKE256 shows a stream of the fixed length that
  covers what the steps of this statement read. F, ML-DSA-87 and ML-KEM-1024 are fixed functions, apart from the tables, which asks
  more of identity keys here, since the group's key has their format. The four laws on ML-KEM-1024 are assumed, with no
  tie to FIPS 203, and the sampler's tables read num-bigint as the integers.
* The judge reads 256 bytes for a challenge, as the crate mldsa does, where FIPS 204 reads on.
* Fewer than T parties are corrupt, from the start. Each signature that ML-DSA-87 returns verifies.
* The host names one description for a seed, gives uniform fresh bytes, hides why a call refused, and copies no state. A
  copied commitment can show the share. The compiler enforces single use, and the translation does not see it. The crate's
  README asks a host to call hedged before each Commit and unless_stuck after it. This host calls neither, so no bound
  here speaks of a host that does. It keeps states by process, and Recover may make many of one share. Wiping and timing lie outside, and columns that leak later give a forgery.
* A win asks that the run kept the counts k, which no code keeps. So a host must cap them.
* The game takes place only if each honest seed gives an identity key. No claim bounds the chance that a seed gives none.
* Identity keys enter by the game in which the forger names rnd, which asks more than EUF-CMA. The group's key has the format of ML-DSA-87 and less security.
* No program gives the opening sampler, which five solvers run. Four solvers of MLWE draw a role for each of up to 2^68
  commitments in their first step, so their terms say nothing on feasible programs unless one can hold these roles. The counts bound calls and messages, and no
  running time. Strings are sorted with no parser,
  and one solver draws Gaussians on the reals.
* Lifts carries the usual quantum model down to the inner game and no further. The solvers meet the weak form of Joined.Rows
  and Joined.Sides, so no claim makes them solvers of MLWE or SelfTargetMSIS in that model.
* The numbers of Small ask for one run of key generation by an honest party, so a restart on the same seeds leaves them.
  They are the weakest of the model's numbers, and its other numbers are not carried. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Common Common.Hop
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
/-- A quantum adversary calls both hashes in superposition and sends classical messages. Its chance is that of its shadow
(Quantum/Statement/Model.lean). -/
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world87 κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Model.Output ρ (φ.world87 κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) : Quantum.Attacker (Model.Keys ρ (φ.world87 κ)) ((face φ κ).O ⊕ Model.Move ρ (φ.world87 κ))
    (Model.Replies (face φ κ)) (Model.Output ρ (φ.world87 κ)) :=
  ⟨F.S, F.start, fun vk => Rime.Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- The front keeps every bound on gains. The game answers a call of a hash from one cell of the tables and keeps its state.
The front is pointwise on such calls. The lifted adversary is the adversary behind the front, with the same counts, and stays in the usual model if F does. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α), (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧ ∀ g : More,
    (g.Bounds Sum.isLeft A → g.Bounds Sum.isLeft (toModel A)) ∧ (g.Marks Sum.isLeft A → g.Marks Sum.isLeft (toModel A))) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  (∀ vk, Law.Pointwise Sum.isLeft Sum.isLeft 1 (front (φ := φ) (κ := κ) vk)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h
/-- The bound holds for an adversary of the code with N messages, at gains that bound it, at those of q classical calls and at
those of a quantum adversary, for both wins. Fit says that h is honest, U holds the corrupt parties, i deals U, returned
signatures verify, Q_run ≤ 2^256 and 1 ≤ Q_c ≤ 2^68. -/
def Bounded : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) →
  ∀ (Cn : Type) [Fintype Cn] [Nonempty Cn] (U : PieceSet (G φ κ)) i (y : Bound.Choice ρ Cn), Bound.Fit U i → y.Ok →
  ∀ k, Model.Covers (φ.world87 κ) k → ∀ pair N (A : Player φ κ (Model.Output ρ (φ.world87 κ))) v g, Sends Sum.isLeft A N →
    Model.Gained Sum.isLeft A v g → Joined.growth (φ.world87 κ) true g (2 * N) ≤ 8 * y.s ^ 2 →
    chance code k False pair A ≤ Model.atParty (w := wire φ κ) U i y (toModel A) v g N ∧
      chance code k True pair A ≤ Model.atFewest (w := wire φ κ) U i y (toModel A) v g N
/-- The numbers of Model.Small hold for a quantum adversary of the code, under the premises named there. -/
def Small : Prop := ∀ (φ : Fns), ∀ e₀ ∈ Num.table, let e := e₀.upTo (2 ^ 64); ∀ (κ : Caps e.row.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ (U : PieceSet (G φ κ)) i (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener e.row Cn) v k pair
  (F : Foe φ κ) q d h N, Bound.Fit U i → Bound.Capped (φ.world87 κ) → Model.Covers (φ.world87 κ) k → Bound.Close O →
  1 / 2 ≤ Box.passRate (G φ κ) → Bound.Inside (2 * q) d (2 * h) (2 * N) → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow N →
    (Model.Hard (w := wire φ κ) U i O v (toModel F.shadow) → chance code k False pair F.shadow ≤ 1 / 2 ^ 62) ∧
    ((∀ j ∉ κ.C, Model.Hard (W := Model.counting _ j) U i O v (Model.moved (w := wire φ κ) j (toModel F.shadow))) →
      chance code k True pair F.shadow ≤ 1 / 2 ^ 59)
end Rime.Mldsa87.StampedTie

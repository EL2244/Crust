import Gyre.Party.Many.Statement.Translator
import Gyre.Party.Statement.Wide
import Gyre.Band.Records.Typed.Statement.Givers
/-! # The party on bytes is unforgeable, with many records and resharing

The chain from the game on the specification's bytes to the engine, with the labels of cSHAKE256 as random oracles: the secrets that the code derives
from seeds are drawn (`Drawn.Seeds`), the translator plays the game on bytes against the party with typed inputs (`Translates`), and from there
`Gyre.Records.Typed.Givers.Unforgeable`, or its twin for wide masks, goes down to the stock signer on ideal draws with `t` shown, the identity signatures and the KEM.
With the old committee fit, the decoder of the code and the typed newcomer can differ only where vectors of honest givers disagree. The typed game counts
that as a win, at no further term. No claim says that the share a newcomer stores fits the key.

The scope is that of `Game`. The setup caps the members of a record by `p.T ≤ 128` and its bound by `p.f`. It has at least `p.T` places for keys that are not
honest, which serve all records. `K` caps the link seeds, `p.procs` the processes, `NG` the key generations that open, `N` the signing attempts, and `L` the loop
of the stock signer. `Q`, `a`, `F` and `G` count as in `Gyre.Party.Statement.Claim`. Calls of the hash are classical. The bound has `NG` terms for the stock signer,
`NG * N` for MLWE with short masks, a term on ExpandA, one term for the identity signatures of each honest party, and `2 p.T K` terms each of IND-CCA security
and of failure of the KEM. The term `ahead` pays for a task that names a link key before that key is shown. Its factor `kemSpread` is a premise on the KEM.

The term `luck` follows the caps `p.T` and `p.f` for every record, and not the threshold. At `2 ^ 128` calls it costs about `2 ^ -85` for 128 members with bounds
up to 63, and at most `2 ^ -188` for 25 members, where guesses of seeds and keys set a floor of about `2 ^ -120` for the terms of the oracles. `Premises` admits
`2 ^ 250` calls, but at the caps the terms of the oracles are void from `2 ^ 208` calls on. `Small` and `Figures` in `More` hold these numbers. At `2 ^ 40` link seeds and `2 ^ 20`
parties the KEM and the identity keys lead them. The KEM has `2 ^ 45.6` terms at 25 members and `2 ^ 48` at 128, and the identity keys have `2 ^ 20`. A search over 32 bytes at
`2 ^ 128` calls puts them near `2 ^ -82`, `2 ^ -80` and `2 ^ -108` (estimates, outside Lean). It leaves out lattice problems. At the estimates for ML-KEM-1024 the terms of the KEM are near `2 ^ -70.7` and `2 ^ -68.3` (262.3 bits in gates, `2 ^ 18` gates a call) or `2 ^ -79` and `2 ^ -76.6` (252.6 bits, core-SVP). The terms of the key are larger, near `2 ^ -58` each (203.8 bits in gates). So those of MLWE reach 1 at `NG * N = 2 ^ 58`, and near that count they stay small only at the masks' own width (`Gyre.Own.Terms`). These estimates price a solver at the adversary's work, so they take solvers that draw a value when it is read and index their tables, and they leave out the 1 to 3 bits that such solvers are estimated to lose. The written ones draw `2 ^ 25` values for a call of a stream, pad or gift and scan a list at each call. The counted requests for signatures and decapsulations, about
`300 (p.N + 1) (G + a)` for each solver, can pass the usual cap of `2 ^ 64`.

No claim bounds time. Each solver first draws `K` key pairs and `2 p.T K` encapsulations, which is `2 ^ 48` at the caps. The solvers for the stock signer and for
MLWE do so twice, and also draw `p.procs * p.N` keys and `p.procs * (p.rows + 16) * (p.f + 1)` values, where `Premises` caps neither `p.procs` nor `p.f`. The
requests of the solvers for identity keys and for the KEM are counted on typed moves alone (`Gyre.Records.Typed.Givers.Requests`, with `Counts`). The runs in
`Witness` use toy primitives and chosen tables, and they give no rate.
The numbers of records and labels are picked by choice from countability, and are no format to run. -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Suite)
open Gyre.Keyed (Digest)
open Gyre.Records (chance simulator linkTerms guesses Text)
open Gyre.Records.Typed (Use extractor clashes)
open Gyre.Records.Typed.Givers (client)
open Gyre.Reshare (luck toOnline)
open Gyre.Party.Bridge (Sizes digestBytes mat parsed twins suiteOf)
open scoped BigOperators

def useText : Use → String
  | .link => "gyre/link" | .hello => "gyre/hello" | .header => "gyre/header" | .objection => "gyre/objection" | .statement => "gyre/statement"
  | .approval => "gyre/approval" | .certificate => "gyre/certificate" | .given => "gyre/given" | .stored => "gyre/stored"
def enc (x : Use × Digest) : Bytes := formatted (text (useText x.1)) (digestBytes x.2)
variable {p : Setup}
/-- The weights `w` of all deliveries sum to at most the bound. -/
def Frames {α : Type} (w : Bytes → ℕ) : Prog (Move p) Move.Reply α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, F => ∀ x, Frames w (k x) F
  | .ask (.deliver _ b) k, F => w b ≤ F ∧ ∀ r, Frames w (k r) (F - w b)
  | .ask _ k, F => ∀ r, Frames w (k r) F
def Bounded (𝒜 : Adversary p) (Q a F G : ℕ) : Prop := ∀ ids, (𝒜 ids).Calls (· matches .hash _) Q ∧ (𝒜 ids).Calls (fun x => !(x matches .hash _)) a ∧
  Frames (fun b => b.length / 9 + 1) (𝒜 ids) F ∧ Frames (fun b => parsed b.length b) (𝒜 ids) G
/-- The cap on members is within that of the code, a committee at the cap has a place for each key that is not honest, and the rows are those of the code. -/
def Coded (wide : Bool) (p : Setup) : Prop := p.T ≤ 128 ∧ p.T ≤ #p.C ∧ 2944 + 64 * (suiteOf wide).len ≤ p.rows ∧
  ∀ T f c n x m, p.used (some (Nat.pair (Nat.pair (Nat.pair (Nat.pair T f) c) n) x)) m =
    if c = 0 then (2944 + 11544) ⌈/⌉ (T - f) else if c % 2 = 1 then (2944 + c / 2 * (suiteOf wide).len) ⌈/⌉ (m - f) else ((c / 2 - 1) * 1280) ⌈/⌉ (T - f)
/-- The decoder meets its specification on the inputs that a newcomer gives it. -/
def Decoder.Good (dec : Decoder) : Prop := ∀ f l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = 1280) → f ≤ 64 → Decodes f 1280 l (dec f 1280 l)
def callsOf (p : Setup) (Q a F : ℕ) : ℕ := Q + (2 ^ 23 + 32 * p.N) * (F + a)
def movesOf (a G : ℕ) : ℕ := 300 * (G + a)
/-- Two honest parties have one identity key. -/
def alike (p : Setup) (κ : Fixed) : ℝ := p.N ^ 2 * Env.closed.Pr do
  let a ← (Bridge.prims κ).sig.keygen; let b ← (Bridge.prims κ).sig.keygen
  pure (a.1 = b.1)
/-- The largest chance of one link key on a uniform seed. ML-KEM makes the key from 32 bytes of the seed, so there it is at least `2 ^ -256`. -/
def kemSpread (κ : Fixed) : ℝ := ⨆ ek, Env.closed.Pr do
  let a ← (Bridge.prims κ).kem.keygen
  pure (a.1 = ek)
/-- A task names a link key before that key is shown: each of `a` moves names at most `2 p.T` link keys, and `K` keys can be hit. -/
def ahead (p : Setup) (κ : Fixed) (K a : ℕ) : ℝ := 2 * p.T * a * K * kemSpread κ
/-- The translator plays the game with drawn secrets against the party with typed inputs, on the real service. -/
def Translates (wide : Bool) : Prop := ∀ (p : Setup) κ K H E Ends dec (𝒜 : Adversary p) (NG N Q a F G : ℕ), Coded wide p → Sizes κ → Decoder.Good dec →
  Bounded 𝒜 Q a F G → Drawn.game p κ K H E Ends dec wide NG N 𝒜 ≤
    chance p.C False (client enc (mat E) (suiteOf wide) H E NG N (translator κ K wide H E Ends 𝒜)) + twins (callsOf p Q a F) + alike p κ + ahead p κ K a
def Counts (wide : Bool) : Prop := ∀ (p : Setup) κ K H E Ends (𝒜 : Adversary p) (Q a F G : ℕ), Bounded 𝒜 Q a F G →
  Records.Typed.Counted enc (mat E) (suiteOf wide) H E (translator κ K wide H E Ends 𝒜) (callsOf p Q a F) (movesOf a G) ∧
  ∀ pub, (inner κ K wide H E Ends 𝒜 pub).Calls Sum.isRight (callsOf p Q a F)
def Premises (wide : Bool) (p : Setup) (κ : Fixed) (K : ℕ) (dec : Decoder) (enc₀ : Text p (primitives p κ K).bare → Bytes) (𝒜 : Adversary p)
    (Q a F G L : ℕ) : Prop :=
  enc₀.Injective ∧ Coded wide p ∧ p.N ≤ 2 ^ 20 ∧ p.rows ≤ 2 ^ 24 ∧ K ≤ 2 ^ 40 ∧ Sizes κ ∧ Decoder.Good dec ∧ Bounded 𝒜 Q a F G ∧ a < 2 ^ 64 ∧
    callsOf p Q a F ≤ 2 ^ 250 ∧ movesOf a G ≤ 2 ^ 250 ∧ 6 ≤ L
variable (p) (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (enc₀ : Text p (primitives p κ K).bare → Bytes) (𝒜 : Adversary p)
/-- The adversary of the ideal game: the simulator over the extractor over the translator. -/
def ideal (wide : Bool) : Reshare.Adversary p :=
  simulator enc₀ (suiteOf wide) H E (extractor enc (mat E) (suiteOf wide) H E (translator κ K wide H E Ends 𝒜))
/-- The terms for the primitives and the oracle. -/
def price (wide : Bool) (NG N Q a F G : ℕ) : ℝ :=
  linkTerms (client enc (mat E) (suiteOf wide) H E NG N (translator κ K wide H E Ends 𝒜)) +
    Band.Records.Typed.oracle p (primitives p κ K) (callsOf p Q a F) (movesOf a G) + twins (callsOf p Q a F) + alike p κ + ahead p κ K a + Drawn.guessed p K Q a
def bound (NG N Q a F G L : ℕ) : ℝ := let W := World.plain H E; let S := ideal p κ K H E Ends enc₀ 𝒜 false
  ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) + ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + price p κ K H E Ends 𝒜 false NG N Q a F G
def wideBound (NG N Q a F G L : ℕ) : ℝ := let W := World.plain H E; let S := ideal p κ K H E Ends enc₀ 𝒜 true
  ∑ g ∈ range NG, W.euf65 true L (Band.toStock W L (Band.Reshare.toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Common.Regularity.fine (E rho)))) + N / 2 ^ 299) + price p κ K H E Ends 𝒜 true NG N Q a F G
/-- The party on bytes is unforgeable, with short masks and with wide ones. -/
def Unforgeable : Prop := ∀ (p : Setup) κ K H E Ends dec enc₀ (𝒜 : Adversary p) (NG N Q a F G L : ℕ),
  (Premises false p κ K dec enc₀ 𝒜 Q a F G L → game p κ K (fun g => machine (oracles κ g) H E Ends dec) false H E NG N 𝒜 ≤
    bound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L) ∧
  (Premises true p κ K dec enc₀ 𝒜 Q a F G L → game p κ K (fun g => machine (oracles κ g) H E Ends dec) true H E NG N 𝒜 ≤
    wideBound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L)
end Gyre.Party.Many

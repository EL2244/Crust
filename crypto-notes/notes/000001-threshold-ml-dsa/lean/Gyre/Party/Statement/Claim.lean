import Gyre.Party.Bridge.Statement.Translator
import Gyre.Keyed.Statement.Reader
/-! # The party on bytes is unforgeable

The chain from the game on the specification's bytes to the engine, with the labels of cSHAKE256 as random oracles: the secrets that the code derives from seeds are
drawn (`Drawn.Seeds`), the translator plays the game on bytes against the party with typed inputs (`Translates`), and from there
`Gyre.Keyed.Typed.Unforgeable` goes down to the stock signer on ideal draws with `t` shown, ML-DSA-65's own MLWE instance, the identity signatures and the KEM, through
the reductions `extractor`, `simulator`, `toOnline` and `toStock` or `toMlwe`.

The excuse is at the level of approvals: a message is excused when `T - |C|` honest parties approved it, through their callers or by
an endorsement, which a party gives only for a key whose share it stores. One committee and no resharing, as the scope of Gyre/Keyed/Statement/Real.lean says.
The sizes in `Sizes` are those of
ML-DSA-87 (keys of 2592 bytes, signatures of 4627) and ML-KEM-1024 (keys and ciphertexts of 1568 bytes). A member does not
erase its seeds at the lock. The seed of a batch leaves only in a disclosure, which follows a vote, and no member votes after its lock. Here `wide` is false and
the masks are short; Gyre/Party/Statement/Wide.lean has the claim for wide masks. Calls of the hash are classical, and no claim bounds time. A stronger excuse, by echoes within one batch,
is neither stated nor proved.

The game is on the machine of the specification, which is written by hand. At most `f < T / 2` of `N ≤ 128` parties are corrupt from the start.
A win needs a key on the disk of an honest party: the game does not read certificates, so trust in a key by its certificates is not covered.
`NG` caps key generations that open, `N` caps signing attempts, and `L` is the bound on attempts of the stock signer. The bound loses the
factors `NG` and `NG * N`, and has a term on ExpandA and one on failures of the KEM. `Unforgeable` is one inequality; `Counts` bounds the
calls of the translator, `Asks` the requests to the stock signer, and the further limits stand in Gyre/Keyed/Statement/Reader.lean and Simulator.lean. The simulator takes
any one-to-one encoding of texts, and the one witness (`Encodes`) comes from countability and is no format to run. `p.procs` is not tied to `a`. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
open Gyre.Keyed (Key Digest Primitives chance)
open Gyre.Keyed.Typed (Use)
instance (κ : Fixed) : Inhabited (prims κ).sig.Sig := ⟨([] : Bytes)⟩

/-- The context strings of the signatures, and the bytes that a signature covers. -/
def useText : Use → String
  | .link => "gyre/link" | .hello => "gyre/hello" | .header => "gyre/header" | .objection => "gyre/objection"
  | .statement => "gyre/statement" | .approval => "gyre/approval" | .certificate => "gyre/certificate"
def enc (x : Use × Digest) : Bytes := formatted (text (useText x.1)) (digestBytes x.2)
/-- The matrix of a key as the first view of a signing task reads it: `t` and the transform of `A`. -/
def mat (E : Rho → Mat) (rho : Rho) (t : Vec 6 Fq) : List Fq :=
  List.ofFn t ++ (List.ofFn fun r => (List.ofFn fun c => (Fips204.ntt (.ofFn (E rho r c))).toList).flatten).flatten
/-- The frames at the head of a delivery whose lengths fit, up to `n` of them. The code parses no others. -/
def parsed : ℕ → Bytes → ℕ
  | n + 1, b@(_ :: _) => let len := number (cut b 4 4)
    if b.length < 9 ∨ len = 0 ∨ b.length < 8 + len then 0 else 1 + parsed n (b.drop (8 + len))
  | _, _ => 0
/-- The weights `w` of all deliveries sum to at most the bound. -/
def Frames {α : Type} (w : Bytes → ℕ) : Prog Party.Move Party.Move.Reply α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, F => ∀ x, Frames w (k x) F
  | .ask (.deliver _ b) k, F => w b ≤ F ∧ ∀ r, Frames w (k r) (F - w b)
  | .ask _ k, F => ∀ r, Frames w (k r) F
/-- At most `Q` calls of the hash and `a` other moves. `F` bounds the bytes: a delivery counts one, and one more for each 9 bytes.
`G` bounds the frames, and with them the translator's moves. -/
def Bounded (𝒜 : Party.Adversary) (Q a F G : ℕ) : Prop :=
  ∀ ids, (𝒜 ids).Calls (· matches .hash _) Q ∧ (𝒜 ids).Calls (fun x => !(x matches .hash _)) a ∧
    Frames (fun b => b.length / 9 + 1) (𝒜 ids) F ∧ Frames (fun b => parsed b.length b) (𝒜 ids) G
/-- The rows of a dealing are those of the code: the setup divides the values of a task, rounding up, by the count of listed members less `f` in signing and by
`T - f` in key generation, and holds the
largest of them. -/
def Coded (p : Setup) : Prop := (∀ m, p.used none m = (2944 + 11544) ⌈/⌉ (p.T - p.f)) ∧
  (∀ B m, p.used (some B) m = (2944 + B * Engine.gyre.len) ⌈/⌉ (m - p.f)) ∧
  ∀ B ≤ 64, ∀ m, p.T ≤ m → m ≤ p.T + p.f → p.used none m ≤ p.rows ∧ p.used (some B) m ≤ p.rows
/-- The calls of the translator and of the parties below, by bytes, and the moves of the translator, by frames. -/
def callsOf (p : Setup) (Q a F : ℕ) : ℕ := Q + 256 * (p.N + 2) ^ 2 * (F + a)
def movesOf (p : Setup) (a G : ℕ) : ℕ := (p.N + 140) * (G + a)
/-- Two inputs of the typed oracle or the private table have one digest. -/
def twins (Q : ℕ) : ℝ := (2 * Q) ^ 2 / 2 ^ 512
variable (p : Setup) (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- The translator plays the game with drawn secrets against the party with typed inputs, on the real service. -/
def Translates : Prop := ∀ (p : Setup) κ H E Ends (𝒜 : Party.Adversary) (NG N Q a F G : ℕ), p.Ok → Coded p → Sizes κ → Bounded 𝒜 Q a F G →
  Drawn.game (p := p) κ H E Ends false NG N 𝒜 ≤
    chance p.C False (Gyre.Keyed.Typed.client enc (mat E) Engine.gyre H E NG N (translator κ false H E Ends 𝒜)) + twins (callsOf p Q a F)
/-- The counts of the translator, and of its calls of the private table. -/
def Counts : Prop := ∀ (p : Setup) κ H E Ends (𝒜 : Party.Adversary) (Q a F G : ℕ), p.Ok → Bounded 𝒜 Q a F G →
  Gyre.Keyed.Typed.Counted enc (mat E) Engine.gyre H E (translator (p := p) κ false H E Ends 𝒜) (callsOf p Q a F) (movesOf p a G) ∧
  ∀ keys, (inner (p := p) κ false H E Ends 𝒜 keys).Calls Sum.isRight (callsOf p Q a F)
/-- The texts below have an encoding that is one to one, so that the premise on `enc₀` in `Unforgeable` can be met. -/
def Encodes : Prop := ∀ (p : Setup) κ, ∃ enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes, Function.Injective enc₀
/-- What the claim on bytes asks of the setup, the primitives, the encoding of texts and the adversary. -/
def Premises (p : Setup) (κ : Fixed) (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Party.Adversary) (Q a F G L : ℕ) : Prop :=
  Function.Injective enc₀ ∧ p.Ok ∧ Coded p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Sizes κ ∧ Bounded 𝒜 Q a F G ∧ a < 2 ^ 64 ∧
    callsOf p Q a F ≤ 2 ^ 250 ∧ movesOf p a G ≤ 2 ^ 250 ∧ 6 ≤ L
/-- The bound of the claim on bytes. Every reduction is named: `S` is the simulator over the extractor over the translator, and its
forgers are `toStock` and `toMlwe` over `toOnline`, which as written draws `procs (rows + 16) (f + 1)` values at the start. -/
def bound (p : Setup) (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes)
    (𝒜 : Party.Adversary) (NG N Q a F G L : ℕ) : ℝ :=
  let π := prims κ; let 𝒯 := translator κ false H E Ends 𝒜
  let W := World.plain H E; let B := Gyre.Keyed.Typed.client enc (mat E) Engine.gyre H E NG N 𝒯
  let S := Gyre.Keyed.simulator enc₀ Engine.gyre H E
    (Gyre.Keyed.Typed.extractor enc (mat E) Engine.gyre H E 𝒯)
  let Q₀ := callsOf p Q a F; let a₀ := movesOf p a G; let Q' := (p.N + 1) * (Q₀ + 3 * a₀); let a' := (p.N + 3) * a₀
  ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q' + 2 * p.N * a') * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (Gyre.Keyed.forger p.C B i) +
    ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (Gyre.Keyed.distinguisher p.C B x.1 x.2) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure +
    Gyre.Keyed.guesses p Q' a' + Gyre.Keyed.Typed.clashes p Q₀ + twins Q₀ + Drawn.guessed p Q a
/-- The party on bytes is unforgeable: the chance of a forgery is at most `bound`. -/
def Unforgeable : Prop := ∀ (p : Setup) κ H E Ends (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Party.Adversary)
  (NG N Q a F G L : ℕ), Premises p κ enc₀ 𝒜 Q a F G L →
  Party.game p κ (fun g => machine (Party.oracles κ g) H E Ends false) H E NG N 𝒜 ≤ bound p κ H E Ends enc₀ 𝒜 NG N Q a F G L
/-- Each forger of the stock signer in `bound` asks for at most `N` signatures. -/
def Asks : Prop := ∀ (p : Setup) κ H E Ends (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Party.Adversary) (N L g : ℕ) pk,
  (Online.toStock (.plain H E) L (toOnline H E g N (Gyre.Keyed.simulator enc₀ Engine.gyre H E
    (Gyre.Keyed.Typed.extractor enc (mat E) Engine.gyre H E (translator κ false H E Ends 𝒜)))) pk).Calls Sum.isRight N
end Gyre.Party.Bridge

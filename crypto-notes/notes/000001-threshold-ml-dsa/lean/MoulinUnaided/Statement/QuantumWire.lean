import MoulinUnaided.Statement.Quantum
import MoulinUnaided.Statement.Wire
import Common.Channels.Quantum.Statement.Solvers
/-! # Unaided Moulin on real messages, against quantum adversaries

The adversary calls `H`, ExpandA, the weights and the hash `G` of commitments in superposition. It talks to the honest parties
and to the preprocessing by classical messages, which carry the pads, tags, digests and commitments of `Statement/Wire`.
* `Common.Channels.Quantum` joins this game to the game over the board. Its simulator answers `G` by two private random
  functions, so a slot costs two calls. `Played` there gives the chance of `wireForgery` by Born's rule, and `Solvers` there
  names the solver against the PRF and the finder of two views with one digest, which `toHash` reads.
* The bounds are those of `Statement/Quantum` at the caller `caller`, in the root form `Near` for all counts and without roots in `Figure`.
* `Solvers` names the four solvers and the two forgers against the stock signer. Their private oracles are drawn as they are read.

*Ideal here:* the preprocessing, the keys of honest pairs, the coins, and the oracles, which are random. Corruption is
static, and fewer than `T` parties of a committee are corrupt. The PRF and the hash of digests are fixed functions, and each
bound is on the chance of a forgery less the advantages of the two named solvers against them. The PRF term is one advantage
under many keys. No claim counts the keys or the two solvers' calls, and no step to one key is named. Keys grow with steps, and
two keys of 256 bits meet with chance over `2^-71` from about `2^93` keys on, so that term leads long before `2^128` steps. All problems are
assumed hard for quantum solvers with private random functions, which also read the values written into `H` (up to `2^64`) and
into `G` (one for each honest release, with no bound stated) from memory at superposed addresses.

*The notion* is TS-UF-4, where a message counts as signed from round 1 on. There is one key generation, a check names one
value, and a request has one attempt. `Statement/Wire` lists where the messages differ from the specification.
*Ranges.* `Inside` admits `2^256` calls, but the added terms pass 1 near `2^168` calls (classical, or of free depth) or `2^156` moves. The term on fingerprints in
`Reaches` is cubic at any depth: it passes `2^-71` near `2^145` quantum calls and 1 near `2^169`. `Deep` counts layers there, and
has no figure. The solvers'
advantages mostly lead `2^-71`, and at `2^140` quantum calls of free depth they may be near 1. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). Calls are counted, and gates, time
and memory are not. -/
noncomputable section
namespace MoulinUnaided.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open IdealSigner (Oracle Instance Output State Table)

abbrev Forger (f : Functions) (Q : Caps) := Channels.Quantum.Attacker (τ := τ) (protocol Q) (suite f) (Forgery τ)
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (𝒜 : Forger f Q) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
/-- The adversary makes `q` calls in superposition in `d` layers, `h` classical calls of the oracles and of `G`, and `M` other
moves, of which `n` are steps of honest parties. -/
def Counts (n q d h M : ℕ) : Prop :=
  𝒜.Caps (quantumMove (τ := τ)) 1 q d h ∧ Sends (quantumMove (τ := τ)) 𝒜.shadow M ∧ ∀ w, (𝒜.shadow w).Calls (· matches .step ..) n
/-- The advantages of the solver against the PRF and of the finder of a collision of the hash of digests. -/
def solved : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A)
/-- The chance of a forgery on real messages, less those advantages, is near `R`, with the terms of the channels. -/
def Reaches (n q d h : ℕ) (R : ℝ) : Prop := Near (wireForgery f Q C 𝒜.shadow - solved f Q C 𝒜.shadow) R
  (root (τ := τ) (suite f) n q d h 2) (extra (τ := τ) (suite f) n q d h 2)
/-- **A quantum forger on real messages gives a forger over the board.** -/
def OnWire : Prop := ∀ f Q C 𝒜 n q d h M, Counts f Q 𝒜 n q d h M →
  Reaches f Q C 𝒜 n q d h (forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow))

/-! ## The solvers -/
/-- The caller of the ideal signer: the simulator of the channels, inside the reduction over the board. -/
def caller : IdealSigner.Adversary := reduction Q C (Channels.Quantum.simulator (τ := τ) 2 A)
/-- The code of the reduction over the board, as a layer with no oracle of its own. -/
def board : Layer Quantum.Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit IdealSigner.Call.Reply Output :=
  let below {β : Type} (p : Prog IdealSigner.Call IdealSigner.Call.Reply β) := p.via fun y => call (R := Two _ Nothing) (.inl y)
  ⟨(Quantum.code Q C).σ, Empty, Nothing, fun _ => .pure (), fun j => below ((Quantum.code Q C).first j),
    fun x s => below ((Quantum.code Q C).host x s), fun a s => below ((Quantum.code Q C).last a s)⟩
/-- It passes a call of an oracle on. -/
def forward : (x : Move (scheme Q)) → Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) x.Reply
  | .oracle y => .ask (.inl (.oracle y)) .ret
  | .step .. | .corrupt _ | .ideal .. => pure none
section
variable {β : Type} (last : Output → Instance → State × Table → IdealSigner.Code β)
/-- A solver: the simulator of the channels, the reduction over the board, and the simulator of the ideal signer with the
last step `last`. Its private oracles are the fingerprints and pads of `G`, ExpandA and the weights. -/
def solver := (simLayer (τ := τ) (P := protocol Q) (Γ := suite f) 2).comp ((board Q C).comp (IdealSigner.reduction Q.signer last))
/-- The classical calls of a solver: 40,532 for a move, and two for each classical call of the adversary. -/
def calls (h M : ℕ) : ℕ := 40532 * (M + 2) + 2 * h
/-- The solver around `caller` is this layer, and it is a reduction in the sense of `Hop.Reduction`. A slot makes at most two calls,
after a look at the corrupt parties, the values written into `G`, the instance and a table of at most 16 written values an
attempt. In the usual model a slot costs four calls. -/
def Solves : Prop := ∀ f Q C, Hop.Reduction (solver f Q C last) (quantumMove (τ := τ)) (fun _ => true)
  (fun A => (IdealSigner.reduction Q.signer last).run (caller f Q C A))
  (fun s => (Channels.Quantum.data (τ := τ) s.1, s.2.2.1, s.2.2.2.2)) (fun t => {y | t.2.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ))
  (fun t x => (Channels.Quantum.ans (τ := τ) t.1 x).via (Hop.readsBoth (fun u y => (forward Q y).via (Hop.readsBoth IdealSigner.reading u)) t.2))
  [Octets 64, Bits, Out, Mat, Weights] 2 40532 4
variable (pre : Bytes) (S : LowBits.Solver) (N : ℕ) (F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig))
/-- The code `Quantum.carry`, for any private oracles. It asks for `N` signatures and solves for `t₀`, passes the solver's calls
on, and ends as `F` does on the solver's output. -/
def carry {Z : Type} (V : Z → Type) : Code Instance (Two (fun _ : Bytes => Out) V) β Instance
    (Two (Two (fun _ : Bytes => Out) fun _ : Bytes => Option Sig) V) (Bytes × Sig) where
  σ := Instance
  first k := (fun rows => let k' := (k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption)); (k', k')) <$>
    (each N fun _ => LowBits.probe .rom pre k).via fun y => .ask (.inl y) .ret
  host | .inl y, k => .ask (.inl (.inl y)) (.ret ⟨·, k⟩) | .inr z, k => .ask (.inr z) (.ret ⟨·, k⟩)
  last b k := (F (fun _ => pure b) k).via fun y => .ask (.inl (.inl y)) .ret
/-- The forger against the stock signer has the distribution of the solver inside `carry`, with `N + w` more classical calls. -/
def Carries (w : ℕ) : Prop := ∀ f Q C 𝒜 n q d h M, Counts f Q 𝒜 n q d h M → let Λ := solver f Q C last
  let P := (𝒜.through Λ).inside (carry pre S N F Λ.V); let o := Sum.elim Sum.isLeft fun _ => true
  (∀ k, Same (LowBits.reduce .rom pre S N (LowBits.silent .rom (F ((IdealSigner.reduction Q.signer last).run
    (caller f Q C 𝒜.shadow)))) k) (aside Λ.ν (P.shadow k))) ∧ P.Within o (Law.Plain o · 2) q d (N + calls h M + w)
end
/-- **The four solvers, and the two forgers against the stock signer, are quantum programs with the adversary's slots and layers.** -/
def Solvers : Prop :=
  (Solves IdealSigner.lastForgery ∧ Solves IdealSigner.lastKey ∧ Solves IdealSigner.lastVerdict ∧ Solves IdealSigner.lastTarget) ∧
  ∀ pre S N L, Carries IdealSigner.lastForgery pre S N id 0 ∧
    Carries IdealSigner.lastKey pre S N (KeyOnly.signWith .rom pre L) (2 * L + 2)

/-! ## The bound -/
/-- The moves over the board that the simulator makes: five for a move on real messages. -/
def moves (M : ℕ) : ℕ := 5 * (M + 2)
/-- The gains of `caller` in the games on oracles: a slot costs two calls, and the reduction adds 462 calls for a move. -/
def gains (q d h M : ℕ) : Gains := (Gains.quantum q d h).under (max · 2) (462 * (moves M + 2))
/-- The chance of a message whose `μ` equals `H(pk)`. -/
def searched (q d h M : ℕ) : ℝ := (gains q d h M).search 1 (64 * (96 * moves M + 2)) (1 / 2 ^ 512)
/-- The chance that two messages have one `μ`, and `P^-3` for each check, load and attempt. -/
def added (q d h M : ℕ) : ℝ := (gains q d h M).collide 1 (64 * (96 * moves M + 2)) (1 / 2 ^ 512) + Q.checks
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's counts. -/
def Inside (α : ℝ) (n q d h M : ℕ) : Prop :=
  Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧ Counts f Q 𝒜 n q d h M ∧ q + h + M ≤ 2 ^ 256
/-- **A quantum forger on real messages** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key, or it breaks the PRF or the hash of digests. -/
def Secure : Prop := ∀ f Q C 𝒜 α n q d h M, Inside f Q 𝒜 α n q d h M → let B := caller f Q C 𝒜.shadow
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + added Q q d h M) ∧
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + searched q d h M) + added Q q d h M)
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`. -/
def AtStock : Prop := ∀ f Q C 𝒜 α n q d h M pre S N L, Inside f Q 𝒜 α n q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (caller f Q C 𝒜.shadow) pre S N L + searched q d h M) + added Q q d h M)
/-- **At bounded depth**, by `Common.Channels.Quantum.Deep`, for the two endings of `Secure`. -/
def Deep : Prop := ∀ f Q C 𝒜 α n q d h M, Inside f Q 𝒜 α n q d h M → let B := caller f Q C 𝒜.shadow
  let Close (R : ℝ) := Near (wireForgery f Q C 𝒜.shadow - solved f Q C 𝒜.shadow) R
    (root (τ := τ) (suite f) n q d h 2 + Channels.Quantum.deepRoot (τ := τ) (suite f) n q d h 2) (n * 256 / 2 ^ 256 + (n * 258 + h) / 2 ^ 512)
  Close (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + added Q q d h M) ∧
  Close (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer B + searched q d h M) + added Q q d h M)
/-- **The added terms** at the sizes of `Statement/Quantum`. The channels add `2^-87` up to `2^128` steps
(`Common.Channels.Quantum.Linear`), and the sum stays below `2^-71`. -/
def Small : Prop := ∀ (Q : Caps) q d h M, Quantum.Sized Q q d h M →
  added Q q d h M + 1 / 2 ^ 87 ≤ 1 / 2 ^ 71 ∧ searched q d h M ≤ 1 / 2 ^ 227
/-- **In numbers**, at `2^140` calls, `2^128` moves, which may all be steps, and the order `2^12`. -/
def Figure : Prop := ∀ f Q C 𝒜 n q d h M, Quantum.Sized Q q d h M → n ≤ 2 ^ 128 → Counts f Q 𝒜 n q d h M →
  let B := caller f Q C 𝒜.shadow; let win := wireForgery f Q C 𝒜.shadow - solved f Q C 𝒜.shadow
  win ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  win ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71

/-! ## The adversary and the game -/
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ f Q (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)) s h M, (∀ w, Law.Calls (quantumMove (τ := τ)) (A w) h) →
  Sends (quantumMove (τ := τ)) A M → (∀ w, (A w).Calls (· matches .step ..) s) → ∃ 𝒜 : Forger f Q, 𝒜.shadow = A ∧ Counts f Q 𝒜 s 0 0 h M
/-- **The game and the two solvers are those that `Common.Channels.Quantum.Played` and `Solvers` name**, at the goal of a
forgery read on the log. The finder of a collision of the hash reads the two views that the finder of digests returns. -/
def Played : Prop := ∀ f Q C (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)),
  let goal := onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)
  wireForgery f Q C A = (wired (model Q)).adv (.random Oracle.law) C goal.onWire A ∧
  Same (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) ((Channels.Quantum.prfLayer (τ := τ) (Γ := suite f) (model Q) C goal).run A ()) ∧
  Same (toHash f Q C A) ((fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    (Channels.Quantum.digestLayer (τ := τ) (Γ := suite f) (model Q) C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])).run A ())
end MoulinUnaided.QuantumWire

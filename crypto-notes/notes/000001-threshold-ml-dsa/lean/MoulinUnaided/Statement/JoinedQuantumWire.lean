import MoulinUnaided.Statement.JoinedQuantum
import MoulinUnaided.Statement.JoinedWire
import MoulinUnaided.Statement.QuantumWire
/-! # Unaided Moulin on the lattice engine and on real messages, against quantum adversaries

This joins `JoinedQuantum` and `QuantumWire`. The protocol is that of `JoinedWire`: the engine prepares, and the rounds after
its final check run on padded messages, echoes with tags and hash commitments. The adversary calls `H`, ExpandA, the weights
and the hash `G` of those commitments in superposition. Its other moves are classical, the moves in the engine among them.
One bound runs from this game to the engine's LWE problems and to the ideal signer's problems.

*Ideal here:* the channels, echoes, tosses and reference string of the engine's own rounds, the keys of pairs, the pads of
nonces and of the shares of `s₁`, and the oracles, which are random. Corruption is static. The PRF and the hash of digests
are fixed functions, and each bound is on the chance of a forgery less the advantages of the two solvers that
`Common.Channels.Quantum.Solvers` names. `Played` there gives the chance by Born's rule. All problems are assumed hard for quantum solvers
with private random functions, as `JoinedQuantum` says of LWE. Calls are counted, and gates, time and memory are not.

*The notion.* The goal is TS-UF-4, and a message counts as approved from round 1 on, so late approval is not covered. There
is one key generation, the committees are fixed, a request has one attempt, and the matrices of the escrow are uniform.
*Ranges.* `Inside` admits `2^256` calls, but the added terms pass 1 near `2^168` calls (classical, or of free depth) or `2^156` moves. The term on fingerprints
in `Reaches` is cubic at any depth: it passes `2^-71` near `2^145` quantum calls and 1 near `2^169`, and no claim here counts layers in it. At `2^140` quantum
calls of
free depth the solvers' advantages may themselves be near 1, so `2^-71` leads only where depth times
calls is below about `2^151` and the solvers' work is more than 72 bits below the price of the lattice problems. *Cost.* A move costs a solver up to 160,592 classical calls. The engine's terms sum over all
runs. Each solver here runs the engine and draws its random values, which no claim counts. `Joined` gives the number of
those terms and bits, which can pass the strength of the PRF's keys. `Solvers` names layers and counts their calls.
It does not show that a layer uses the adversary, which only the written code of the named layers shows.
`Witness/JoinedWire` plays two honest parties on the engine and on real messages to a signature, and wins the game with a
positive chance. No witness there has a corrupt party. -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open MoulinUnaided.QuantumWire (added searched)
open IdealSigner (Oracle Instance Output State Table)
variable (f : Functions) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

abbrev Forger := Channels.Quantum.Attacker (τ := τ) (joined Q Z C R n) (suite f) (Forgery τ)
variable {f Q Z C R n} (𝒜 : Forger f Q Z C R n) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
/-- The adversary makes `q` calls in superposition in `d` layers, `h` classical calls of the oracles and of `G`, and `M` other
moves, of which `s` are steps of honest parties. -/
def Counts (s q d h M : ℕ) : Prop :=
  𝒜.Caps (quantumMove (τ := τ)) 1 q d h ∧ Sends (quantumMove (τ := τ)) 𝒜.shadow M ∧ ∀ w, (𝒜.shadow w).Calls (· matches .step ..) s
/-- The advantages of the solver against the PRF and of the finder of a collision of the hash of digests. -/
def solved : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A)
/-- The chance of a forgery on real messages, less those advantages, is near `x`, with the terms of the channels. -/
def Reaches (s q d h : ℕ) (x : ℝ) : Prop := Near (wireForgery f 𝒜.shadow - solved 𝒜.shadow) x
  (root (τ := τ) (suite f) s q d h 2) (extra (τ := τ) (suite f) s q d h 2)
/-- The adversary in the game of `Joined`: the simulator of the channels, under `lower`. -/
def inEngine : Attacker Q Z C R := lower (Channels.Quantum.simulator (τ := τ) 2 A)
/-- The caller of the ideal signer. -/
def caller : IdealSigner.Adversary := reduction Q C (reduce Q n (inEngine A))

/-! ## The bound -/
/-- **A quantum forger on the engine and on real messages gives a forger in the game of `Joined`.** -/
def OnWire : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M, Counts 𝒜 s q d h M →
  Reaches 𝒜 s q d h (forgery Q n (inEngine 𝒜.shadow))
/-- The members fit, a check names one value, there are at most `2^60` attempts and `2^61` batches, the order is in range, and the adversary's counts hold. -/
def Inside (α : ℝ) (s q d h M : ℕ) : Prop :=
  Z.Ok C ∧ Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧ Counts 𝒜 s q d h M ∧ q + h + M ≤ 2 ^ 256
/-- **It gives quantum solvers for the engine's LWE problems, and for MLWE and SelfTargetMSIS**, or a key-only forger against
ML-DSA-65 with `t` in full or a finder of its key, or it breaks the PRF or the hash of digests. -/
def Secure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M, Inside 𝒜 α s q d h M →
  let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow
  Reaches 𝒜 s q d h (total Q n B (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D) + added Q q d h M)) ∧
  Reaches 𝒜 s q d h (total Q n B (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer D + searched q d h M) + added Q q d h M))
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`, the
signatures that the forgers ask for. Their work to solve for `t₀` is not counted. -/
def AtStock : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M pre S N L, Inside 𝒜 α s q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Reaches 𝒜 s q d h (total Q n (inEngine 𝒜.shadow) (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (caller 𝒜.shadow) pre S N L + searched q d h M) + added Q q d h M))
/-- **In numbers**, at `2^140` calls, `2^128` moves, which may all be steps, and the sizes of `Statement/Quantum`. The channels add `2^-87`.
`Joined.Small` bounds the terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, but only for up to `2^62 + 2^55`
runs and `2^40` memberships. This claim sets no such cap, and it says nothing from about `2^82` runs on. -/
def Figure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → s ≤ 2 ^ 128 →
  Counts 𝒜 s q d h M → let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow; let win := wireForgery f 𝒜.shadow - solved 𝒜.shadow
  win ≤ total Q n B (1.02 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) + 1 / 2 ^ 87 ∧
  win ≤ total Q n B (1.02 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) + 1 / 2 ^ 87

/-! ## The solvers -/
/-- Classical code as a layer with no oracle of its own. -/
def plain {I X α J G β : Type} {RX : X → Type} {RG : G → Type} (c : Code I RX α J RG β) : Layer I RX α J RG β :=
  let up {γ : Type} (p : Prog G RG γ) := p.via fun y => call (R := Two RG Nothing) (.inl y)
  ⟨c.σ, Empty, Nothing, fun _ => .pure (), fun i => up (c.first i), fun x s => up (c.host x s), fun a s => up (c.last a s)⟩
variable (Q Z C R n)
/-- The code of `lower`. -/
def lowered : Code (Unit × (ℕ → Option (joined Q Z C R n).onBoard.State)) (Move.Reply (S := (joined Q Z C R n).onBoard)) (Forgery τ)
    (Joined.Quantum.Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) where
  σ := Engine.Crs (Z.setup C R) × Book Q Z C R n
  first i := pure (((), fun j => (i.1.2 j).map (·, ∅)), i.2, ⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
  host x u := (fun r => (r.1, u.1, r.2)) <$> lowering Q Z C R n u.1 x u.2
  last a _ := pure a
/-- Answers a call of an oracle by `k`. -/
def onOracle {G : Type} {RG : G → Type} (k : (z : Oracle) → Prog G RG (Oracle.Answer z)) :
    (x : Move (joined Q Z C R n).onBoard) → Prog G RG x.Reply
  | .oracle z => k z
  | .step .. | .corrupt _ | .ideal .. => pure none
variable (f) {Q Z C R}
section
variable {ι G β T : Type} {RG : G → Type}
  (L : Layer (Joined.Quantum.Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) ι RG β)
/-- A solver: the simulator of the channels, the code of `lower`, and a layer `L` around adversaries in the game of `Joined`. -/
def solver := (simLayer (τ := τ) (P := joined Q Z C R n) (Γ := suite f) 2).comp ((plain (lowered Q Z C R n)).comp L)
/-- The run of `L` around `inEngine` is this layer's, and the layer is a reduction in the sense of `Hop.Reduction`. A slot makes
at most two calls, after a look at the corrupt parties, the values written into `G` and the data of `L`. A move costs `w`
classical calls. In the usual model a slot costs four calls. -/
def Solves (data : L.σ → T) (fits : T → Prop) (read : T → (z : Oracle) → Prog (G ⊕ L.Z) (Two RG L.V) (Oracle.Answer z)) (w : ℕ) : Prop :=
  Hop.Reduction (solver f n L) (quantumMove (τ := τ)) (fun _ => true) (fun A => L.run (inEngine A))
    (fun s => (Channels.Quantum.data (τ := τ) s.1, data s.2.2)) (fun t => fits t.2)
    (fun t x => (Channels.Quantum.ans (τ := τ) t.1 x).via (Hop.readsBoth (fun u => onOracle Q Z C R n fun z => right (read u z)) t.2))
    [Octets 64, Bits, Out, Mat, Weights] 2 w 4
end
/-- The engine's solvers hold the three oracles as private random functions. -/
def cell (z : Oracle) : Prog (Empty ⊕ Oracle) (Two Nothing Oracle.Answer) (Oracle.Answer z) := .ask (.inr z) .ret
section
variable (Q Z C R) {β : Type} (last : Output → Instance → State × Table → IdealSigner.Code β)
/-- The reduction to the scheme, the reduction over the board, and the simulator of the ideal signer with the last step `last`. -/
def toSigner := (plain (Joined.Quantum.code Q Z C R n)).comp
  ((MoulinUnaided.QuantumWire.board Q C).comp (IdealSigner.reduction Q.signer last))
/-- A solver in the ideal signer's terms looks at the instance and a table of at most 16 written values an attempt. -/
def Signs : Prop := (∀ B, (toSigner Q Z C R n last).run B = (IdealSigner.reduction Q.signer last).run (reduction Q C (reduce Q n B))) ∧
  Solves f n (toSigner Q Z C R n last) (fun s => (s.2.2.1, s.2.2.2.2)) (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ))
    (fun t z => right (right (IdealSigner.reading t (.oracle z)))) 160592
/-- The forger against the stock signer has the distribution of the solver inside `carry`, with `N + w` more classical calls. -/
def Carries (pre : Bytes) (S : LowBits.Solver) (N : ℕ) (F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig))
    (w : ℕ) : Prop := ∀ (𝒜 : Forger f Q Z C R n) s q d h M, Counts 𝒜 s q d h M → let L := solver f n (toSigner Q Z C R n last)
  let P := (𝒜.through L).inside (MoulinUnaided.QuantumWire.carry pre S N F L.V); let o := Sum.elim Sum.isLeft fun _ => true
  (∀ k, Same (LowBits.reduce .rom pre S N (LowBits.silent .rom (F ((IdealSigner.reduction Q.signer last).run (caller 𝒜.shadow)))) k)
    (aside L.ν (P.shadow k))) ∧ P.Within o (Law.Plain o · 2) q d (N + (160592 * (M + 2) + 2 * h) + w)
end
/-- **The solvers below the board are quantum programs with the adversary's slots and layers**: those of the engine's terms, the
four of the ideal signer, and the two forgers against the stock signer. `Played` names the solvers against the PRF and the
hash of digests, whose classical calls have no count. -/
def Solvers : Prop := ∀ f Q Z C R n, let K := drawn Q Z C R
  ((∀ r, Solves f n (K.forTrapdoor (rules n) r) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧ ∀ i back,
    Solves f n (K.solving (rules n) i back Engine.forCk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 ∧
    (∀ j, Solves f n (K.solving (rules n) i back (Engine.forRk j)) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧
    Solves f n (K.solving (rules n) i back Engine.forUk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 ∧
    Solves f n (K.solving (rules n) i back Engine.forSk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧
  (Signs f Q Z C R n IdealSigner.lastForgery ∧ Signs f Q Z C R n IdealSigner.lastKey ∧ Signs f Q Z C R n IdealSigner.lastVerdict ∧
    Signs f Q Z C R n IdealSigner.lastTarget) ∧
  ∀ pre S N L, Carries f Q Z C R n IdealSigner.lastForgery pre S N id 0 ∧
    Carries f Q Z C R n IdealSigner.lastKey pre S N (KeyOnly.signWith .rom pre L) (2 * L + 2)

/-! ## The adversary and the game -/
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ f Q Z C R n (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)) s h M, (∀ w, Law.Calls (quantumMove (τ := τ)) (A w) h) →
  Sends (quantumMove (τ := τ)) A M → (∀ w, (A w).Calls (· matches .step ..) s) → ∃ 𝒜 : Forger f Q Z C R n, 𝒜.shadow = A ∧ Counts 𝒜 s 0 0 h M
/-- **The game and the two solvers are those that `Common.Channels.Quantum.Played` and `Solvers` name**, at the goal of a
forgery read on the log. The finder of a collision of the hash reads the two views that the finder of digests returns. -/
def Played : Prop := ∀ f Q Z C R n (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)),
  let goal := onLog ((board Q Z C R n).unanswered 4) 
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)
  wireForgery f A = (wired (board Q Z C R n)).adv (.random Oracle.law) C goal.onWire A ∧
  Same (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) ((Channels.Quantum.prfLayer (τ := τ) (Γ := suite f) (board Q Z C R n) C goal).run A ()) ∧
  Same (toHash f A) ((fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    (Channels.Quantum.digestLayer (τ := τ) (Γ := suite f) (board Q Z C R n) C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])).run A ())
end MoulinUnaided.Joined.QuantumWire

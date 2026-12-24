import MoulinMajority.Live.Hints.Statement
import MoulinMajority.Statement
/-! # A control: f + 1 stored shares win both games

The network of Live/Network makes a key and runs its batches. At the end a thief reads the shares that f + 1 honest members have stored.
It interpolates them, and names the key, or signs a message that no session named. It signs as one holder of the key
runs an attempt of Moulin: it draws a block and exact Gaussian dithers, picks the challenge, applies the test and tries again after a failure.
The verdicts are those of the bounds on forgery and secrecy (Model/KeyOnly), and the oracles are random. In a setup with no corrupt party
the thief has broken f + 1 parties in all, one more than the bounds bear.

The thief searches nothing. It reads the shares, the public part of the key and the lengths of the messages that the network sent, and it makes at most 34
calls of H an attempt. The counts of 256 runs and 2^22 attempts come from the loose chances of Live/Hints.

Limits. One read beside f corrupt parties is not shown, and no claim ties these reads to the game of Adaptive. -/
noncomputable section
namespace MoulinMajority.Live.Thief
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The shares that the parties R have stored under the key. -/
def read (R : Finset (Party G)) (key : KeyInfo) (s : State G) (j : Party G) : Vals :=
  if j ∈ R then (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).elim 0 (·.2.2) else 0
/-- The value at 0 of the polynomials through these shares, read as small integers. -/
def keyFrom (R : Finset (Party G)) (x : Party G → Vals) : Pair := both fun i => (through G.point R x 0 i).1.valMinAbs
/-- The place of a share of the key in the public list. -/
def place (key : KeyInfo) (s : State G) : ℕ := s.stored.findIdx (·.2.1 = key)
/-- A message that is longer than all messages of sessions. -/
def newMessage (s : State G) : Bytes := List.replicate ((s.sessions.map (·.2.2.1.length)).sum + 1) 0
/-- Runs p until it gives a value, at most N times. -/
def retry {β : Type} (p : X (Option β)) : ℕ → X (Option β)
  | 0 => pure none
  | N + 1 => p >>= fun y => if y.isSome then pure y else retry p N
section
variable (t : Task G) (rho : Common.Rho) (A : Mat) (k : Pair) (m : Bytes)
/-- One attempt by a holder of the key k. -/
def attempt : X (Option Sig) := do
  let z ← sample (unif BlockDraw); let e ← sample t.blurred
  let y := (⟨t, 0, 0, 0, 0⟩ : Past G).y (slice (Block.nonce z.1) 0) e
  let mu ← digest hash ⟨rho, A, high (image A k)⟩ m
  let q ← pickOffset Class.c32.row hash A mu (digitsOf A y)
  pure ((q.filter fun p => AcceptedAt k p.c 0 z ∧ Correct.Short A k y p (signatureOf rho A k y p)).map (signatureOf rho A k y))
/-- At most N attempts. -/
def sign (N : ℕ) : X (Option Sig) := retry (attempt t rho A k m) N
end
/-- The thief names the key, under the verdict of the bounds on secrecy. -/
def finds (R : Finset (Party G)) (o : Output G) (s : State G) : X Bool := let key := o.1.1
  KeyOnly.stock true false (.key (place key s) (keyFrom R (read R key s))) s
/-- The thief signs a new message, under the verdict of the bounds on forgery. -/
def forges (R : Finset (Party G)) (N : ℕ) (o : Output G) (s : State G) : X Bool := let key := o.1.1; do
  let σ ← sign (G := G) (.keygen key.committee) key.rho (← call (Ora.a key.rho)) (keyFrom R (read R key s)) (newMessage s) N
  σ.elim (pure false) fun σ => KeyOnly.stock false false (.forged (place key s) (newMessage s) σ) s

/-! ## The same thief as an adversary of a game with reads -/
/-- A move of Model/Game, a read of the shares that the parties R have stored under a key, or a look at the lengths of the messages of sessions, which are public. -/
inductive Act (G : Setup) | move (x : Move G) | read (R : Finset (Party G)) (key : KeyInfo) | lengths
abbrev Act.Reply : Act G → Type | move x => x.Reply | read .. => Party G → Vals | lengths => List ℕ
def Act.answer : (x : Act G) → GameState G → X (x.Reply × GameState G)
  | move x, z => host (mode realHooks fun _ _ _ => pure 0) x z
  | read R key, z => pure (Thief.read R key z.2, z)
  | lengths, z => pure (z.2.sessions.map (·.2.2.1.length), z)
/-- The games of MoulinMajority/Statement with these moves: on forgery, or on secrecy if the flag is set. -/
def leaky (G : Setup) (all : Bool) : Game Unit (Act.Reply (G := G)) Win :=
  .on Ora.law (pure ((), GameState.init)) Act.answer fun o z => KeyOnly.stock all false o z.2
/-- An adversary of Model/Game, which reads nothing. -/
def plain {α : Type} (A : Adversary G α) : Unit → Prog (Act G) Act.Reply α := fun u => (A u).via fun x => call (Act.move x)
/-- The network, then one read of R, and the thief's signature. -/
def thief (D : Driver G) (n : ℕ) (R : Finset (Party G)) (N : ℕ) : Unit → Prog (Act G) Act.Reply Win := fun u => do
  let key := (← plain (network D n) u).1.1
  let k := keyFrom R (← call (Act.read R key)); let m : Bytes := List.replicate ((← call Act.lengths).sum + 1) 0
  let no := (← call (Act.move (.online .look))).2.2.findIdx (·.2 = key)
  let σ ← (call (Ora.a key.rho) >>= fun A => sign (G := G) (.keygen key.committee) key.rho A k m N).via fun z => call (Act.move (.online (.ora z)))
  pure (σ.elim (.key 0 0) (.forged no m))
/-- The network, then one read of R, and the key. -/
def finder (D : Driver G) (n : ℕ) (R : Finset (Party G)) : Unit → Prog (Act G) Act.Reply Win := fun u => do
  let key := (← plain (network D n) u).1.1; let k := keyFrom R (← call (Act.read R key))
  pure (.key ((← call (Act.move (.online .look))).2.2.findIdx (·.2 = key)) k)
/-- R holds f + 1 honest members of committee c. -/
def OneMore (G : Setup) (c : ℕ) (R : Finset (Party G)) : Prop := R ⊆ G.members c \ G.corrupt ∧ #R = G.f c + 1

/-- **The key.** With 2,048 runs of key generation the thief names it, but for the errors of key generation, of the check and of key consistency. -/
def Finds : Prop := ∀ (G : Setup) (D : Driver G) n R, G.Ok → Room G D.committee D.runs n → D.runs = 2048 → OneMore G D.committee R →
  1 - (3 * checkError G + G.maxKeys / 2 ^ 146 + (2 + samplerFactor G) / 2 ^ 90) ≤ (game (finds R)).chance (network D n)
/-- **A forgery.** With 256 runs and N attempts. M bounds the moves of the network and the attempts. -/
def Forges : Prop := ∀ (G : Setup) (D : Driver G) (n N : ℕ) R, G.Ok → Room G D.committee D.runs n → D.runs = 256 → OneMore G D.committee R →
  let M : ℝ := 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2) + N
  1 - (3 * checkError G + G.maxKeys / 2 ^ 146 + 1 / 2 ^ 13 + samplerFactor G * (1 / 2 ^ 14 + 256 * (1.001 / 2 ^ 20 + 1 / 2 ^ 198 + M / 2 ^ 241) +
    (1 - 1 / 2 ^ 16 + (M + 1) / 2 ^ 368) ^ N)) ≤ (game (forges R N)).chance (network D n)
/-- **At 17 of 25**, within the caps of the bounds and with no corrupt party, any nine shares give the key but for 2^-88, and a forgery but for 2^-11. -/
def AtCaps : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧ G.corrupt = ∅ ∧ G.n = 25 ∧ #(G.members 0) = 25 ∧ G.threshold 0 = 17 ∧ G.f 0 = 8 ∧
  ∀ R ⊆ G.members 0, #R = 9 → ∀ (D : Driver G), ∀ n ≤ 2 ^ 20, D.committee = 0 →
    (D.runs = 2048 → 1 - (1 / 2 ^ 88 : ℝ) ≤ (game (finds R)).chance (network D n)) ∧
    (D.runs = 256 → 1 - (1 / 2 ^ 11 : ℝ) ≤ (game (forges R (2 ^ 22))).chance (network D n))
/-- With no read the games are those on forgery and secrecy, and the thief wins them at least as often as above. -/
def InGame : Prop := ∀ G : Setup, (∀ A : Adversary G Win, (leaky G false).chance (plain A) = MoulinMajority.forgery G A ∧
    (leaky G true).chance (plain A) = MoulinMajority.breach G A) ∧ ∀ (D : Driver G) n R,
  (∀ N, (game (forges R N)).chance (network D n) ≤ (leaky G false).chance (thief D n R N)) ∧
    (game (finds R)).chance (network D n) = (leaky G true).chance (finder D n R)
/-- The signer makes at most 34 calls an attempt, and the network at most 2^24 (p + 1)^2 (r + n^2) moves and calls, for p parties in all. -/
def Counted : Prop := ∀ G : Setup, (∀ (t : Task G) rho A k m N, Law.Calls (fun _ => true) (sign t rho A k m N) (34 * N)) ∧
  ∀ (D : Driver G) n, Law.Calls (fun _ => true) (network D n ()) (2 ^ 24 * (G.n + 1) ^ 2 * (D.runs + n ^ 2))
end MoulinMajority.Live.Thief

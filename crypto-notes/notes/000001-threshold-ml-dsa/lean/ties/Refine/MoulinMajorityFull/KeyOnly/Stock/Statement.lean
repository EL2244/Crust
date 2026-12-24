import Refine.MoulinMajorityFull.KeyOnly.Statement
import Refine.MoulinMajorityFull.Stock.Statement.Plain
/-! # A forgery on bytes that the standard's verifier accepts, bounded by forgery of ML-DSA-65 and by ML-KEM

The verdict is Stock.Defeated, and the header of Stock.Statement.Verdict says what counts as a forgery: ML-DSA.Verify of FIPS 204
judges a context, a message and a signature on bytes. The decoded signature has at most 55 hints, so the trimmed output of
KeyOnly.Statement leaves nothing out. The flag all is false, so one forger counts for each key. The term longBall pays for a
SampleInBall past 256 bytes. Solvers.Claims states the claim on the translated Signer.

*The right side.* It is keyOnlyBound, which is never below 2^-82. It sums over the keys the forger's advantage plus 2^-170, to the
power 511/512. The advantages are read at named circuits, and no theorem bounds them. KeyOnlyValues gives values at stated
advantages. They include the 2^-92 that StockStops allows for the stops, under a premise on equal host keys that StockFromStock
does not make. The game on the KEM has up to 2^20 keys and 2^39 challenges, and no theorem ties the KEM to FIPS 203.

*The problems on ML-DSA-65.* They are games of the internal signer and verifier, with drawn keys and nonces, a random H and a
uniform matrix. The key-only forger is shown all of t. The forger against EUF-CMA asks for 2^38 signatures and solves linear
inequalities. This work and the signer's calls are not counted (KeyOnly.Statement, under Counts). Each forger names a formatted
message or a blank signature (ForgerFormats). The messages that it sends to the signer start with pre' (`LowBits.Keeps`), so
the prefix [0, 0] makes them formatted messages with an empty context. No theorem takes the step to a game on the outer functions or on SHAKE, and the steps
to derived keys and nonces in `Fips204.Main` are not composed with this claim.

*Limits.* The premises, stops and limits of Main.Signer hold, among them random oracles, static corruption, under 2^52 messages
and quantum depth at most 2^32. The attacker does not call SHAKE128, and no stream under ExpandA runs out (Stock.Circuits lifts this
for the lattice form alone). The counts, heavy steps and limits of Solvers.Statement hold for the circuits, among them private
oracles that assume a quantum-secure pseudorandom function with no term. A program that refuses each start meets the claim too,
and so does one that writes no file, shows no report and leaks its seed. So its content rests on Stock.Controls.signer_follows.
No theorem runs the translated code to a stored share. IdleAtCircuits shows only that the right side can be small. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Common
/-- The chance of Stock.Defeated, or that a call does not return, is bounded at circuits by key-only forgery and by EUF-CMA, for quantum
and for classical attackers. The shadow of lifted A is A (classical_lifted). -/
def StockFromStock (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    Caps k (sent M) → Reach k M → ∀ r, let stop (v : Gains) := stops v M + clashes k + Stock.longBall v M
  let c (A) := chance k N (P G) r (Stock.Defeated k) A
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Stock.Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M →
    AtCircuits k N false Stock.Forgery.read A (c A.shadow) q d h M (stop (Mix.mixed q d h))) ∧
  ∀ (A : Attacker G (Stock.Forgery G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    AtCircuits k N false Stock.Forgery.read (lifted A) (c A) 0 0 h M (stop (Gains.counted h))
/-- If two uniform seeds give one host key with chance at most 2^-200, the terms beside keyOnlyBound are at most 2^-92 within the caps. -/
def StockStops : Prop := ∀ (G : Setup) (k : Kit G) (M q d h : ℕ), Caps k (sent M) → Reach k M → keyClash k ≤ 1 / 2 ^ 200 →
  q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → let stop (v : Gains) := stops v M + clashes k + Stock.longBall v M
  stop (Mix.mixed q d h) ≤ 1 / 2 ^ 92 ∧ stop (Gains.counted h) ≤ 1 / 2 ^ 92

variable {G : Setup} (k : Kit G) (N κ : ℕ)
/-- The relay's last step in StockFromStock. -/
abbrev stockLast (o : Stock.Forgery G) : St G → Dn G Aim := finCombined (o.read.trim false)
/-- The layers of its key-only forger for key number κ. -/
abbrev stockForger := overIdeal k N stockLast (LightSimulator.forging G false κ)
/-- The message has the form that Algorithms 2 and 3 of FIPS 204 give it, from a context of at most 255 bytes, or the signature has
an empty commitment hash, which no verifier accepts. -/
def Formats (o : Bytes × Sig) : Prop := (∃ c m, c.length ≤ 255 ∧ o.1 = formatted c m) ∨ o.2.ct = []
/-- Each output of the program meets Formats, under each host that holds whole tables for the calls that o marks. -/
def AllFormat {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R (Bytes × Sig)) : Prop :=
  ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Quantum.Still o host → ∀ y ∈ (lawWith host p s).support, Formats y.1
/-- The circuits of both forgers in StockFromStock name formatted messages. -/
def ForgerFormats : Prop := ∀ (G : Setup) (k : Kit G) (N κ M : ℕ), k.Ok →
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Stock.Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
  Sends Move.isOra A.shadow M → let n := ownIdeal M + 2 * h
  (∀ (x : Coding (stockForger k N κ) fun _ => true) i, AllFormat (fun _ => true) (x.player A n i)) ∧
  ∀ pre S (x : Coding ((stockForger k N κ).comp (probing pre S)) Sum.isLeft) i, AllFormat Sum.isLeft (x.player A n i)
/-- Around the attacker that makes no call, each circuit that counts in StockFromStock has the advantage 0, and at such advantages
the right side is below 2^-81. Stock.WideMet meets the premises on the setup. -/
def IdleAtCircuits : Prop := (∀ (G : Setup) (k : Kit G) (N M : ℕ) (o : Stock.Forgery G), k.Ok → let A := lifted (Stock.idle o)
    (∀ z : Coding (overKem k N stockLast (ManyKeys.toMany k)) fun _ => false,
      ManyKeys.cca k.K (ManyKeys.Hosts k) k.m (z.player A (ownKem M)) = 0) ∧
    ∀ κ, (∀ x : Coding (stockForger k N κ) fun _ => true, World.rom.nma65 true (x.player A (ownIdeal M)) = 0) ∧
      ∀ L pre S (x : Coding ((stockForger k N κ).comp (probing pre S)) Sum.isLeft),
        World.rom.euf65 false L (x.player A (ownIdeal M)) = 0) ∧
  KeyOnlyBelow 0 (2 ^ 23) 0 0 (1.002 / 2 ^ 82)
end Refine.MoulinMajorityFull

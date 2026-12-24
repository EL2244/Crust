import Rime.Estimates.Repair.Proof.KeyGeneration.ShellSpec
import Rime.Statement.Identity
/-! # Keys from seeds and repair: identity keys under EUF-CMA of the hedged signer, below the layer of repair

The bounds hold terms euf, forgery in a game whose forger names rnd. Here each is bounded by EUF-CMA of the signer
that draws a new rnd for each signature. The notion (scheme, hedged, GivesUp, strip) is that of the core game. The
step is made below the layer that serves repair from private tables. There the moves of repair are two calls: one
gives seeds of a signer, and one loads a share from offered values. The bounds hold two forgers, which differ in the
first call alone. -/
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (scheme hedged GivesUp strip)
variable {G : Setting} {T : Signer G} (free : Bool)

/-- The honest parties as the forger runs them. If free holds, the call for seeds gives those of any signer. -/
def served : (x : Call T) → Now T → Full T (x.Reply × Now T)
  | .spare n o q, s => if free then pure (s.1.spared True n o q, s) else Shell.serve (.spare n o q) s
  | x, s => Shell.serve x s
/-- The forger with named rnd. The bound on key generation holds it at free = false, and the price of heads at free =
true. -/
def toEufAt (T : Signer G) : ToEuf T := { toEuf T with host := served free }
/-- The number of the run that a message starts or steps. -/
def slot (s : State T) : Call T → ℕ | .start _ => s.runs.length | .step m _ => m | _ => 0
/-- A way to read the oracles and private tables of the forger. -/
abbrev Route (T : Signer G) := (z : Ora T ⊕ Cell G) → Low T (Below T z)
/-- Run m draws rnd afresh, and reads its other draws from a private table in place of the hash under its run value. -/
def fresh (m : ℕ) : Route T
  | .inl (.h (.draw _ _ .sig)) => sample (unif Key)
  | .inl (.h (.draw _ V x)) => cell (.draw m V x)
  | z => call z
/-- A request for a signature gets a new rnd, and other calls read through the route. -/
def liftR (τ : Route T) : (c : Sg G ⊕ Ora T ⊕ Cell G) → Full T (Two (Signing G.W.identity (HonestParty G)) (Below T) c)
  | .inl c => do call (Sum.inl (c.1, c.2.1, ← sample (unif Key))) | .inr z => Shell.low (τ z)
/-- toEufAt, whose answer to a message on run m reads through fresh m, and whose requests draw a new rnd. -/
def toRedraw (T : Signer G) : ToEuf T :=
  { toEuf T with host := fun x s => (served free x s).via (liftR (if x.isOra then call else fresh (slot s.1 x))) }
/-- The forger of party i's identity key. It runs the adversary once, makes the other parties' keys, and sends each
message under key i to the signer. -/
def forger (T : Signer G) (i : HonestParty G) (d : G.W.identity.Sig) (A : Attacker T) : (scheme G.W.identity).Forger (Bytes × G.W.identity.Sig) :=
  (strip G.W.identity d).run ((toSigner G.W.identity i).run ((toRedraw free T).run A))

/-- hedge, on the calls below the layer of repair. -/
def hedge : (x : Call T) → Prog (Call T) Call.Reply x.Reply
  | .away i (.ack gid _) => do call (Call.away i (.ack gid (← sample (unif Key))))
  | .away i (.round V k j e _) => do call (Call.away i (.round V k j e (← sample (unif Key))))
  | .away i (.certify z V pub j secret tail _) => do call (Call.away i (.certify z V pub j secret tail (← sample (unif Key))))
  | .away _ (.run ..) => pure none
  | x => call x
/-- The adversary runs alike with and without hedge. -/
def Hedged (A : Attacker T) : Prop := ∀ vk, Alike (A vk) ((A vk).via hedge)
/-- The bound on euf, from the advantage x of the hedged forger. It pays for equal random inputs of two runs, for a
guessed run value, for a collision of views, and δ for each request, as the hedged game lists a message on which the
signer gave up. -/
def price (G : Setting) (w : ℕ) (v : Gains) (N : ℕ) (δ x : ℝ) : ℝ := let n := calls G w N; let μ : ℝ := G.W.qRun / 2 ^ 512
  G.W.qRun ^ 2 / 2 ^ 257 +
    (√(x + (N + 4 : ℕ) * δ + v.collide 1 n (1 / 2 ^ 512) + (v.hideE 1 n μ + G.W.qRun ^ 2 / (2 * 2 ^ 512))) + v.hideX 1 n μ) ^ 2
/-- For each Hedged adversary and each honest party, euf at toEufAt is at most the price at the hedged advantage of the
forger. -/
def HopAt : Prop := ∀ G (T : Signer G) U dl w (A : Attacker T) (v : Gains) N δ d, Keygen.Fit T U dl w → v.Bounds Call.isOra A →
  Sends Call.isOra A N → Hedged A → 0 ≤ δ → GivesUp G.W.identity δ → ∀ i,
  euf G.W.identity ((toSigner G.W.identity i).run ((toEufAt free T).run A)) ≤ price G w v N δ (hedged G.W.identity (forger free T i d A))
/-- The step, for both forgers. -/
def Hop : Prop := ∀ free, HopAt free
end Rime.Estimates.Repair.Still.Identity

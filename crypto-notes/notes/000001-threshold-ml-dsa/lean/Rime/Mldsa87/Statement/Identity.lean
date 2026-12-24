import Rime.Mldsa87.Proof.KeyGeneration.ShellSpec
import Rime.Statement.Identity
/-! # Rime at ML-DSA-87: identity keys under EUF-CMA of the hedged signer

This is the step of Rime.Statement.Identity for key generation at the sizes of ML-DSA-87. The hedged signer, its
advantage and the premise GivesUp are those of that module, and its header holds here. Identity keys have the format
of the group's key, so it is a premise of the model that their inner hashes stay apart from the game's oracles. -/
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
open Rime.Identity (scheme hedged GivesUp strip)
variable {G : Setting} {T : Signer G}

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
/-- The honest parties as the forger runs them: an answer to a message on run m reads through fresh m, and each request
draws a new rnd. -/
def toRedraw (T : Signer G) : ToEuf T :=
  { toEuf T with host := fun x s => (Shell.serve x s).via (liftR (if x.isOra then call else fresh (slot s.1 x))) }
/-- The forger of party i's identity key. It runs the adversary once, makes the other parties' keys, and sends each
message under key i to the signer. -/
def forger (T : Signer G) (i : HonestParty G) (d : G.W.identity.Sig) (A : Attacker T) : (scheme G.W.identity).Forger (Bytes × G.W.identity.Sig) :=
  (strip G.W.identity d).run ((toSigner G.W.identity i).run ((toRedraw T).run A))

/-- Other work of an honest seed: a signature gets a new rnd, and a call for a run value is dropped. -/
def hedge : (x : Call T) → Prog (Call T) Call.Reply x.Reply
  | .away i (.ack gid _) => do call (Call.away i (.ack gid (← sample (unif Key))))
  | .away i (.round V k j e _) => do call (Call.away i (.round V k j e (← sample (unif Key))))
  | .away i (.certify z V pub j secret tail _) => do call (Call.away i (.certify z V pub j secret tail (← sample (unif Key))))
  | .away _ (.run ..) => pure none
  | x => call x
/-- The adversary runs alike with and without hedge. -/
def Hedged (A : Attacker T) : Prop := ∀ vk, Alike (A vk) ((A vk).via hedge)
/-- The bound on euf, from the advantage x of the hedged forger. -/
def price (G : Setting) (w : ℕ) (v : Gains) (N : ℕ) (δ x : ℝ) : ℝ := let n := calls G w N; let μ : ℝ := G.W.qRun / 2 ^ 512
  G.W.qRun ^ 2 / 2 ^ 257 +
    (√(x + (N + 4 : ℕ) * δ + v.collide 1 n (1 / 2 ^ 512) + (v.hideE 1 n μ + G.W.qRun ^ 2 / (2 * 2 ^ 512))) + v.hideX 1 n μ) ^ 2
/-- For each Hedged adversary and each honest party, euf is at most the price at the hedged advantage of the forger. -/
def Hop : Prop := ∀ G (T : Signer G) C' ld w (A : Attacker T) (v : Gains) N δ d, Keygen.Fit T C' ld w → v.Bounds Call.isOra A →
  Sends Call.isOra A N → Hedged A → 0 ≤ δ → GivesUp G.W.identity δ → ∀ i,
  euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) ≤ price G w v N δ (hedged G.W.identity (forger T i d A))
/-- The forger as a quantum program, and its count of requests for signatures. -/
def Row : Prop := ∀ G (T : Signer G) C' ld w i d, Keygen.Fit T C' ld w →
  Hop.Solver ((toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d))) Call.isOra (fun _ => false) (forger T i d)
    (fun _ => ((), (), ())) (fun _ => True) 1 (work G w) False ∧ Bound.Asks (forger T i d) Call.isOra (· + 6)
end Rime.Mldsa87.Identity

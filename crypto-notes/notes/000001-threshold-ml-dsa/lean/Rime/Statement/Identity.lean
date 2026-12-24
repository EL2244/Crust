import Common.Hardness
import Rime.Proof.Bound.Statement.Rows
/-! # Rime: identity keys under EUF-CMA of the hedged signer

The term euf lets the forger name the 32 bytes rnd of each signature, and it counts a message as signed only if a
signature came back. The standard notion is EUF-CMA of the hedged signer, which draws rnd itself and counts a message
at the query. This module defines that signer on messages formatted with their context as FIPS 204 formats them, the
forger against it, and the price of the step from euf to the standard notion.

The step holds for adversaries of the inner game that are Hedged. Every adversary that the reductions make from the
forgery game is Hedged. The price pays for two runs with one input of the run value, a hash call at a run value, two
equal run values, two equal views of one run, and a signer that gives up. The chance δ that the signer gives up is a
premise. It must hold for each key, context and message. At ML-DSA-87 it depends on the cap on the signer's passes and
is an assumption on SHAKE256 that no theorem proves. Hedged also excludes the use of an honest seed for the run value
of another description. The forger asks for at most one signature for each message of the inner game and six more, so
for up to 2 Q_m + 6 in the forgery game, where acknowledgements have no cap of their own. The hashes inside the signer
stay apart from the game's oracles. -/
noncomputable section
namespace Rime.Identity
open Classical Finset Function Shared.Games Common Rime.Keygen Rime.Keygen.Shell
variable {G : Setting} {T : Signer G}

/-- The context and the message of a formatted message 0 || len(ctx) || ctx || M, and nothing for any other string. -/
def unformat : Bytes → Option Signed
  | z :: l :: r => if z = 0 ∧ l.val ≤ r.length then some (r.take l, r.drop l) else none
  | _ => none
/-- The hedged signer: the key comes from a uniform seed, and each signature from a uniform rnd. -/
def scheme (L : Scheme) : SigScheme Empty fun _ => Unit where
  PK := L.VK
  SK := L.SK
  Sig := L.Sig
  keygen := L.gen <$> sample (unif Key)
  sign sk m := (unformat m).elim (pure none) fun y => L.sign sk y.1 y.2 <$> sample (unif Key)
  verify vk m s := pure (∃ y ∈ unformat m, L.verify vk y.1 y.2 s)
/-- EUF-CMA of the hedged signer. -/
def hedged (L : Scheme) (B : (scheme L).Forger (Bytes × L.Sig)) : ℝ := (scheme L).euf .closed B
/-- For each key, context and message, the signer gives up with a chance of at most δ over rnd. -/
def GivesUp (L : Scheme) (δ : ℝ) : Prop := ∀ x ctx M, ctx.length < 256 →
  (unif Key).toOuterMeasure {rnd | L.sign (L.gen x).2 ctx M rnd = none} ≤ .ofReal δ

/-- It drops rnd and formats each message. With no forgery it returns d on the empty string, which is no formatted
message. -/
def strip (L : Scheme) (d : L.Sig) : Layer L.VK (fun _ : Signed × Key => Option L.Sig) (Option (Signed × L.Sig)) L.VK
    (Two (fun _ : Empty => Unit) fun _ : Bytes => Option L.Sig) (Bytes × L.Sig) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ())
  host x s := .ask (.inl (.inr (format x.1.1 x.1.2))) fun y => .ret (y, s)
  last a _ := pure (a.elim ([], d) fun y => (format y.1.1 y.1.2, y.2))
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
end Rime.Identity

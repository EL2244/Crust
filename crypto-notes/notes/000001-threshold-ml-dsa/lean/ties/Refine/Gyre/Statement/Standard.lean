import Gyre.Standard.Statement
import Refine.Gyre.Statement.Bound
/-! # The bound on the code, down to FIPS 204 as written

At the top stands the game on the translated members, and the adversary wins with bytes that the standard's Verify_internal accepts
under the standard's encoding of a stored key. That verifier, and the games below, are cut at the code's bounds on loops
(`used`: 256 bytes for SampleInBall and 336 turns for ExpandA). The claims are silent on inputs that only larger bounds accept.

At the bottom stand six kinds of solvers. The first is the forger of `Gyre.Standard` against ML-DSA-65 on SHAKE256 and SHAKE128, whose
oracle is Sign_internal on raw strings `M'`, which asks more than the external interface. The others are forgers of internal ML-DSA-87
for the identity keys, distinguishers for the KEM, distinguishers of SHAKE256, a search for an input on which SampleInBall runs out
(`runsOut`) and, with short masks, solvers of MLWE at ML-DSA-65's instance. The KEM must meet `Sizes`, and its failures are a term. For each key generation there are `N + n + 3` distinguishers of SHAKE256 and, with short masks, `N` solvers of MLWE.
Only the requests to the ML-DSA-65 signer are counted here, and running time is outside.

The scope is that of `Party.game`: one record and one width of masks, no resharing, a fixed set of at most `f < T/2` corrupt parties, classical queries and
ordinary forgery. A message is excused by `T - |C|` honest approvals in any batches, the key lies on an honest party's disk (no certificate is
read), and link seeds are drawn. The labels of cSHAKE256 in hash.rs are random functions, and no claim is made at the table of hash.rs itself.

The instance to quote has `n = 2^38` probes, as the header of `Gyre.Standard` says, and a small `n` makes the bound void. The sizes of
`atypical`, of the means over `ρ` and of `matrixFails` are premises on SHAKE, so no claim here puts the right side under 1. -/
noncomputable section
namespace Refine.Gyre
open Common gyre Classical Finset
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Bridge
open Fips204 (real ml65 verifyInternal decodeSig pkOf matrixFails)
open Mldsa (used)
open Gyre.Engine (Setup toOnline luck)

/-- The adversary of `Party.game`, which gives the bytes of a signature. -/
abbrev Attacker := List Bytes → Prog Party.Move Party.Move.Reply (Bytes × Bytes × Bytes)
/-- `Party.game` with the standard's verifier, under pkEncode of the seed and the high bits of `t`. -/
def onBytes (p : Setup) (κ : Fixed) (machine : Table → Machine) (NG N : ℕ) (𝒜 : Attacker) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Party.Seed)); let links ← sample (unif (Fin p.N → Party.Seed))
  let ((called, m, sig), s) ← (𝒜 ((upTo p.N).map fun i => if Honest p i then (Party.identity p κ ids i []).vk else [])).serve
    (answer p κ g (machine g) ids links) ⟨[], none, [], [], []⟩
  let some h := s.disk.find? fun x => ((machine g).sharing x.2).name = called | pure False
  let k := (machine g).sharing h.2
  pure (verifyInternal ml65 real used (pkOf false ((k.rho, E k.rho), k.t)).1 m sig = some true ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opened.map (·.2.2.2)).sum ≤ N)
/-- **This game on the code is this game on the specification**, so a call that fails does not empty the claims below. -/
def PlayedOnBytes : Prop := Words64 → ∀ (p : Setup) (κ : Fixed) (X : Table → Ext) wide NG N 𝒜, p.N ≤ 128 → Stock κ →
  (∀ g, Answers (X := X g) (oracles κ g)) → onBytes p κ (fun g => @code (X g) (oracles κ g) wide) NG N 𝒜 =
    onBytes p κ (fun g => machine (oracles κ g) H E Ends wide) NG N 𝒜
/-- The adversary with its signature decoded. -/
def decoded (𝒜 : Attacker) : Party.Adversary := fun ids => (fun r => (r.1, r.2.1, decodeSig r.2.2)) <$> 𝒜 ids
variable (p : Setup) (κ : Fixed) (enc₀ : Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Attacker)
/-- The reductions of `Bridge.bound`: the translator, the forger in the online game for key generation number `g`, and from it
the forger of the signer on uniform draws and the solver of MLWE for attempt `τ`. -/
def typed := translator (p := p) κ false H E Ends (decoded 𝒜)
def online (g N : ℕ) : Online.Forger (.plain H E) :=
  toOnline H E g N (Keyed.simulator enc₀ Engine.gyre H E (Keyed.Typed.extractor enc (mat E) Engine.gyre H E (typed p κ 𝒜)))
def stock (g N : ℕ) : Fips204.Fixed.IdealForger := Online.toStock (.plain H E) used.tries (online p κ enc₀ 𝒜 g N)
def solver (g N τ : ℕ) : Rho × Mat → Vec 6 Fq → Prog Empty (fun _ => Unit) Prop :=
  Online.toMlwe (.plain H E) false used.tries (online p κ enc₀ 𝒜 g N) τ
/-- The terms of `Gyre.Standard.Short`, a term for seeds on which ExpandA passes its bound (the code's matrix and the standard's differ
there alone), and the other terms of `Bridge.bound`. `NG` and `N` bound the key generations and the opened attempts, and `Q` and `a` the
adversary's hashes and other moves. `F` bounds the bytes: a delivery counts one, and one more for each 9 bytes. `G` bounds the frames.
`n` counts the probes, and `pre` and `S` are the prefix and the solver that they use. -/
def standardBound (NG N Q a F G n : ℕ) (pre : Bytes) (S : LowBits.Solver) : ℝ :=
  let π := prims κ; let B := Keyed.Typed.client enc (mat E) Engine.gyre H E NG N (typed p κ 𝒜)
  let Q₀ := callsOf p Q a F; let a₀ := movesOf p a G; let Q' := (p.N + 1) * (Q₀ + 3 * a₀); let a' := (p.N + 3) * a₀
  ∑ g ∈ range NG, (Standard.forging real used pre S n false (stock p κ enc₀ 𝒜 g N) N +
      ∑ τ ∈ range N, (Fips204.Fixed.plain real used).mlwe65 (solver p κ enc₀ 𝒜 g N τ)) +
    NG * Standard.shortLoss real used N + NG * (1 + 3 * N) * matrixFails real.G used + (Q' + 2 * p.N * a') * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (Keyed.forger p.C B i) +
    ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (Keyed.distinguisher p.C B x.1 x.2) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure +
    Keyed.guesses p Q' a' + Keyed.Typed.clashes p Q₀ + twins Q₀ + Drawn.guessed p Q a
/-- **Unforgeability of the code down to the standard**, with short masks. Each forger of the standard makes at most `N + n` requests. -/
def ToStandard : Prop := Words64 → ∀ (p : Setup) (κ : Fixed) (X : Table → Ext) enc₀ (𝒜 : Attacker) (NG N Q a F G n : ℕ) pre S,
  p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (oracles κ g)) → Premises p κ enc₀ (decoded 𝒜) Q a F G used.tries →
  onBytes p κ (fun g => @code (X g) (oracles κ g) false) NG N 𝒜 ≤ standardBound p κ enc₀ 𝒜 NG N Q a F G n pre S ∧
  ∀ g, Standard.Requests real used pre S n (stock p κ enc₀ 𝒜 g N) N
/-- With wide masks and band opening: the translator, and the forger of the signer on uniform draws. -/
def wideTyped := translator (p := p) κ true H E Ends (decoded 𝒜)
def wideStock (g N : ℕ) : Fips204.Fixed.IdealForger := Band.toStock (.plain H E) used.tries (Band.Engine.toBand H E g N
  (Keyed.simulator enc₀ Band.Engine.band H E (Keyed.Typed.extractor enc (mat E) Band.Engine.band H E (wideTyped p κ 𝒜))))
/-- The terms of `Gyre.Standard.Wide`, the term for ExpandA, and the other terms of `Bridge.wideBound`. -/
def wideStandardBound (NG N Q a F G n : ℕ) (pre : Bytes) (S : LowBits.Solver) : ℝ :=
  ∑ g ∈ range NG, Standard.forging real used pre S n false (wideStock p κ enc₀ 𝒜 g N) N +
    NG * Standard.bandLoss real used N + NG * 2 * matrixFails real.G used +
    Band.Keyed.primitives p (Keyed.Typed.client enc (mat E) Band.Engine.band H E NG N (wideTyped p κ 𝒜)) +
    Band.Keyed.oracle p (callsOf p Q a F) (movesOf p a G) + twins (callsOf p Q a F) + Drawn.guessed p Q a
/-- **The same with wide masks.** The terms for MLWE at ML-DSA-65's instance go, and those for ML-DSA-87 and the KEM stay. -/
def WideToStandard : Prop := Words64 → ∀ (p : Setup) (κ : Fixed) (X : Table → Ext) enc₀ (𝒜 : Attacker) (NG N Q a F G n : ℕ) pre S,
  p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (oracles κ g)) → WidePremises p κ enc₀ (decoded 𝒜) Q a F G used.tries →
  onBytes p κ (fun g => @code (X g) (oracles κ g) true) NG N 𝒜 ≤ wideStandardBound p κ enc₀ 𝒜 NG N Q a F G n pre S ∧
  ∀ g, Standard.Requests real used pre S n (wideStock p κ enc₀ 𝒜 g N) N
end Refine.Gyre

import Common.Dist
/-! # The assumptions

Each definition gives the advantage of one named program against one problem, and a security theorem bounds the success
of an adversary by such advantages of explicit reductions. Distributions and norm bounds are parameters, and the
instances under ML-DSA-65 have names.

* No running time is counted, so the lattice problems and the games of ML-DSA have solvers that make a few calls at most.
  No claim says "there is a solver" of such a problem or assumes a bound for all its solvers. (Problems on a random oracle
  alone, such as a collision, are bounded by the count of calls.) A term has content through its written reduction alone, whose draws, tests and
  result a reader checks for cost. A collision under a fixed hash is read in this sense too: one exists, and the
  reduction turns a forger into a program that prints it.
* Calls are classical. The library `Quantum` carries claims to adversaries that call oracles in superposition.
* The lattice problems and the games of ML-DSA are stated in a `World`, which fixes the oracles, how the hash `H` of
  FIPS 204 is called and how the public matrix is drawn. The others take an environment, or fix their own oracle.
* Advantages of decision problems carry a sign. A term `+ Adv` or `- Adv` in a bound may be weakened to `+ |Adv|`. Only
  `mlweR` and `gap` are absolute values already. -/
noncomputable section
namespace Common
open Classical Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Q A S T α β : Type} {R : Q → Type} {n N : ℕ}

/-! ## Worlds -/
/-- The oracles with their environment, the way to call `H`, and the way to draw the seed `ρ` with its matrix. -/
structure World where
  (Q : Type) (R : Q → Type) (env : Env Q R)
  (hash : Bytes → Prog Q R Out) (matrix : Prog Q R (Rho × Mat))
namespace World
/-- A program that calls the world's oracles. -/
abbrev Prog (W : World) := Common.Prog W.Q W.R
def Pr (W : World) (p : W.Prog Prop) : ℝ := W.env.Pr p
/-- The random oracle model: `H` is a random oracle, and `ρ` and `A` are uniform and independent of it. -/
def rom : World := ⟨Bytes, fun _ => Out, .random fun _ => unif Out, call, sample (unif _)⟩
/-- The same, beside further random oracles `Z` that a protocol uses. -/
def romWith {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : World :=
  ⟨Bytes ⊕ Z, Two (fun _ => Out) V, .random fun | .inl _ => unif Out | .inr z => ν z, 
    fun x => call (Sum.inl x), sample (unif _)⟩
/-- Fixed functions in place of `H` and ExpandA, such as the standard's own (with the matrix taken out of the transform).
Programs compute them and call nothing, so counts of calls say nothing here. `Common/Seeded` has the worlds in which a
program expands a seed that it names. -/
def plain (H : Bytes → Out) (expandA : Rho → Mat) : World :=
  ⟨Empty, fun _ => Unit, .closed, fun x => pure (H x), (fun rho => (rho, expandA rho)) <$> sample (unif Rho)⟩
end World

/-! ## Learning with errors -/
/-- The common form of all LWE problems: a public value `a` names a map `f a`, and `D` must tell the image of a secret
drawn from `χ` from a uniform value. Ring-LWE and module-LWE over other rings are cases of it. -/
def lwe [Fintype T] [Nonempty T] (E : Env Q R) (pub : Prog Q R A) (f : A → S → T) (χ : PMF S)
    (D : A → T → Prog Q R Prop) : ℝ :=
  E.Pr (do let a ← pub; D a (f a (← sample χ))) - E.Pr (do let a ← pub; D a (← sample (unif T)))
namespace World
variable (W : World)
abbrev Distinguisher (T : Type) := Rho × Mat → T → W.Prog Prop
/-- Decision MLWE on ML-DSA-65's matrix: tell `A s₁ + s₂`, for `(s₁, s₂)` drawn from `χ`, from a uniform vector. -/
def mlwe (χ : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) : ℝ := lwe W.env W.matrix (fun a => image a.2) χ D
/-- The instance under ML-DSA-65, with coefficients uniform on `[-4, 4]` (ePrint 2017/916, equation 21). It is the published
problem where `A` is uniform. With a fixed ExpandA it is an assumption on that function too. -/
abbrev mlwe65 := W.mlwe Stock.key
end World
/-- A hint on a secret `s`: a uniform answer `o` of the hash and `c s + r`, for `c = SampleInBall(o)` and noise `r`. -/
abbrev Hint := Out × Pair
/-- `N` hints on `s` with noise drawn from `ν`. -/
def hintsOf (N : ℕ) (ν : PMF Pair) (s : Pair) : PMF (Fin N → Hint) := each N fun _ => do
  let o ← unif Out; let r ← ν
  pure (o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2)
/-- Hint-MLWE (Kim, Lee, Seo and Song, ePrint 2023/623): MLWE beside `N` noisy multiples of the secret by known challenges.
Responses with no rejection show such hints once a proof has programmed their challenges. The challenges here are uniform
and not chosen by the adversary. Their reduction from MLWE (Theorem 1) is for Gaussian secret and noise, and the problem is
easy if a part of the noise is missing. -/
def World.hintMlwe (W : World) (N : ℕ) (χ ν : PMF Pair) (D : W.Distinguisher (Vec 6 Fq × (Fin N → Hint))) : ℝ :=
  W.Pr (do let a ← W.matrix; let s ← sample χ; D a (image a.2 s, ← sample (hintsOf N ν s))) -
  W.Pr (do let a ← W.matrix; let s ← sample χ; D a (← sample (unif _), ← sample (hintsOf N ν s)))
/-- The continuous Gaussian of standard deviation `a` on each coefficient. -/
def normal (n : ℕ) (a : ℝ) : Measure (Vec n ℝ) := Measure.pi fun _ => gaussianReal 0 (a ^ 2).toNNReal
/-- MLWE with a rounded continuous secret: for uniform `A` and `e` with Gaussian parts of widths `a1` and `a2`, tell
`(A, f, A e₁' + e₂')` from `(A, f, uniform)`, where `e' = round(e)` and `f = e - e'`. `D` gives the probability that the
distinguisher accepts, so each claim takes it measurable and at most 1. Given `f`, the secret is a discrete Gaussian
around `-f`. The problem is an intermediate step from Hint-MLWE, and `Ladder.RoundedSecret` reduces it further, at a loss of about a bit from width 6 on and with void bounds near 3 and below. A claim that ends in it at a
smaller width takes it as an assumption of its own. Since `D` is a
function on exact reals and no program, finite precision and the cost of these two steps are outside the claims. -/
def mlweR (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) : ℝ :=
  let run (b : Mat → Pair → PMF (Vec 6 Fq)) := ∫⁻ e, mean (unif Mat) (fun A =>
    mean (b A (fun i => round (e.1 i), fun i => round (e.2 i)))
      (D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 5 a1).prod (normal 6 a2)
  |(run fun A e => pure (image A e)).toReal - (run fun _ _ => unif _).toReal|

/-! ## Short integer solutions -/
namespace World
variable (W : World)
/-- MSIS: find `(x, u) ≠ 0` with `A x + u = 0`, `‖x‖∞ ≤ b₁` and `‖u‖∞ ≤ b₂`. -/
def msis (b₁ b₂ : ℕ) (B : Rho × Mat → W.Prog (Vec 5 Fq × Vec 6 Fq)) : ℝ := W.Pr do
  let a ← W.matrix; let (x, u) ← B a
  pure ((x, u) ≠ 0 ∧ a.2.app x + u = 0 ∧ size (centred x) ≤ b₁ ∧ size (centred u) ≤ b₂)
/-- The bounds that strong unforgeability of ML-DSA-65 needs: `2 (γ₁ - β - 1)` and `4 γ₂ + 2`. Both lie within the published
single bound `max(2 (γ₁ - β), 4 γ₂ + 2) = 1048184` (ePrint 2017/916, equation 23), so a solution here is one there. -/
abbrev msis65 := W.msis 1048182 1047554
/-- A solution of SelfTargetMSIS: `μ`, `w₁` and `z`. -/
abbrev Target := Bytes × Vec 6 (ZMod 16) × Vec 5 Fq
/-- SelfTargetMSIS with the hash called twice, as Verify calls it. For uniform `t`, find 64 bytes `μ`, `w₁` and `z` with
`‖z‖∞ ≤ b₁` and `‖2 γ₂ w₁ - (A z - c t)‖∞ ≤ b₂`, where `c = SampleInBall(H(μ ‖ w₁))`. `Ladder.OneOracle` reduces it to
the published form. -/
def stmsis (b₁ b₂ : ℕ) (B : Rho × Mat → Vec 6 Fq → W.Prog Target) : ℝ := W.Pr do
  let a ← W.matrix; let t ← sample (unif (Vec 6 Fq)); let (mu, w1, z) ← B a t
  let (_, c) ← challengeOf W.hash mu w1
  pure (mu.length = 64 ∧ size (centred z) ≤ b₁ ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.2.app z - scale c t))) ≤ b₂)
/-- The bound under ML-DSA-65: `ζ = max(γ₁ - β, 2 γ₂ + 1 + 2^(d - 1) τ) = 724481` (ePrint 2017/916, equation 22). The published
proofs use the form with one oracle, `Ladder.stmsisPublished`, to which this one reduces in the random oracle model. -/
abbrev stmsis65 := W.stmsis 724481 724481
end World
/-- The challenges of ML-DSA-65: 49 coefficients `±1` and the others 0. -/
def Ball : Finset (Fin 256 → ℤ) := (Fintype.piFinset fun _ => {-1, 0, 1}).filter fun c => #{i | c i ≠ 0} = 49
/-- The distribution of the challenge for a uniform answer of the hash. It is within `2^-400` of uniform on `Ball`. -/
def ballLaw : PMF (Fin 256 → ℤ) := sampleInBall <$> unif Out
/-- SelfTargetMSIS in its published form (ePrint 2017/916, section 4.5.1, which allows calls in superposition; ePrint
2023/246, Definition 4), with one random oracle `H'` from a message and a vector to challenges of the distribution `κ`. For uniform `A` and `t`, find `μ` and
`y = (u, z, c)` with `‖y‖∞ ≤ ζ` and `H'(μ, [I | A | t] y) = c`. -/
def stmsisOne (κ : PMF (Fin 256 → ℤ)) (ζ : ℕ) (B : Mat → Vec 6 Fq →
    Prog (Bytes × Vec 6 Fq) (fun _ => Fin 256 → ℤ) (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ))) : ℝ :=
  (Env.random fun _ => κ).Pr do
    let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let (mu, u, z, c) ← B A t
    pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)) = c)

/-! ## Unforgeability of a signature scheme -/
/-- A signature scheme whose algorithms may call oracles. A signer may give up. -/
structure SigScheme (Q : Type) (R : Q → Type) where
  (PK SK Sig : Type) (keygen : Prog Q R (PK × SK))
  (sign : SK → Bytes → Prog Q R (Option Sig)) (verify : PK → Bytes → Sig → Prog Q R Prop)
namespace SigScheme
variable (Γ : SigScheme Q R) (E : Env Q R)
/-- UF-NMA: forge on any message, given the public key alone. -/
def nma (B : Γ.PK → Prog Q R (Bytes × Γ.Sig)) : ℝ := E.Pr do
  let k ← Γ.keygen; let (m, s) ← B k.1
  Γ.verify k.1 m s
/-- A forger calls the oracles, or asks for a signature on a message. -/
abbrev Forger (α : Type) := Γ.PK → Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α
/-- The signing oracle, with its log of messages and answers. -/
def oracle (sk : Γ.SK) : (x : Q ⊕ Bytes) → List (Bytes × Option Γ.Sig) →
    Prog Q R (Two R (fun _ => Option Γ.Sig) x × List (Bytes × Option Γ.Sig))
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun s => (s, (m, s) :: log)) <$> Γ.sign sk m
/-- EUF-CMA: forge on a message that was not sent to the signer. -/
def euf (B : Γ.Forger (Bytes × Γ.Sig)) : ℝ := E.Pr do
  let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
  pure ((← Γ.verify k.1 m s) ∧ m ∉ log.map Prod.fst)
/-- SUF-CMA: output a valid pair of message and signature that the signer did not give. -/
def suf (B : Γ.Forger (Bytes × Γ.Sig)) : ℝ := E.Pr do
  let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
  pure ((← Γ.verify k.1 m s) ∧ (m, some s) ∉ log)
end SigScheme
/-- What a forger sees of `t`: all of it, or `2^d t₁` alone as in the standard's public key. -/
def shown (full : Bool) (t : Vec 6 Fq) : Vec 6 Fq := if full then t else scaleUp (high t)
namespace World
variable (W : World)
/-- ML-DSA-65 on ideal draws, with keys drawn from `χ`, at most `L` passes of the signer's loop and at most `ω` hints.
If `full` holds, the public key shows `t₀` too, as in the published proofs. -/
def mldsa (full : Bool) (χ : PMF Pair) (L ω : ℕ) : SigScheme W.Q W.R where
  PK := (Rho × Mat) × Vec 6 Fq
  SK := (Rho × Mat) × Pair
  Sig := Sig
  keygen := do let a ← W.matrix; let s ← sample χ; pure ((a, shown full (image a.2 s)), a, s)
  sign k := Stock.sign W.hash ω L k.1 k.2
  verify k := accepts W.hash ω (.of k.1 k.2)
/-- UF-NMA of ML-DSA's verifier with a limit of `ω` hints, under a key drawn from `χ`. -/
def nma (full : Bool) (χ : PMF Pair) (ω : ℕ) := (W.mldsa full χ 0 ω).nma W.env
/-- UF-NMA, EUF-CMA and SUF-CMA of ML-DSA-65 on ideal draws. The gaps to the standard: the seed, the key and the nonces are
drawn and not derived (`Fips204/Statement/Derived` is about this step, for a random `H`); `t₀` shows if `full` holds
(`Common/LowBits` removes it); messages are the formatted strings `M'` of whole bytes; SampleInBall reads at most 256 bytes; and `L` is free, where the standard
asks for 814 passes or more. -/
abbrev nma65 (full : Bool) := W.nma full Stock.key 55
abbrev euf65 (full : Bool) (L : ℕ) := (W.mldsa full Stock.key L 55).euf W.env
abbrev suf65 (full : Bool) (L : ℕ) := (W.mldsa full Stock.key L 55).suf W.env
end World

/-! ## Other primitives -/
/-- A key encapsulation mechanism with keys in `K`, such as ML-KEM. -/
structure Kem (Q : Type) (R : Q → Type) (K : Type) where
  (EK DK CT : Type) (keygen : Prog Q R (EK × DK)) (encaps : EK → Prog Q R (CT × K)) (decaps : DK → CT → Prog Q R K)
/-- IND-CCA: tell the encapsulated key from a uniform one, with decapsulation of every other ciphertext. -/
def Kem.cca {K : Type} [Fintype K] [Nonempty K] (kem : Kem Q R K) (E : Env Q R)
    (D : kem.EK × kem.CT × K → Prog (Q ⊕ kem.CT) (Two R fun _ => Option K) Prop) : ℝ :=
  let game (real : Bool) := E.Pr do
    let k ← kem.keygen; let c ← kem.encaps k.1; let u ← sample (unif K)
    (D (k.1, c.1, if real then c.2 else u)).via fun
      | .inl y => call y
      | .inr y => if y = c.1 then pure none else some <$> kem.decaps k.2 y
  game true - game false
/-- A pseudorandom function: tell `F k` under a uniform key from a random function, with classical calls. -/
def prf {K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env Q R) (F : K → X → Prog Q R Y)
    (D : Prog (Q ⊕ X) (Two R fun _ => Y) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif K); D.via fun | .inl y => call y | .inr x => F k x) - E.Pr (aside (fun _ => unif Y) D)
/-- Collision resistance: find two inputs with one value. -/
def collision {X Y : Type} (E : Env Q R) (h : X → Prog Q R Y) (B : Prog Q R (X × X)) : ℝ := E.Pr do
  let (x, x') ← B
  pure (x ≠ x' ∧ (← h x) = (← h x'))

/-! ## The same problems with the hash as the only oracle, in the form that several proofs use

`Ladder.OlderForms` ties them to the definitions above. -/
/-- The gap between the probabilities that `D` accepts a sample of the real and of the ideal distribution, for uniform `A`. -/
def gap (real ideal : Mat → PMF β) (D : Mat → β → P Prop) : ℝ :=
  let run (law : Mat → PMF β) := Pr do let A ← sample (unif Mat); D A (← sample (law A))
  |run real - run ideal|
/-- `N` hints with Gaussian noise. -/
def hints (N : ℕ) (σ1 σ2 : ℝ) (s : Pair) : PMF (Fin N → Hint) := each N fun _ => do
  let o ← unif Out; let r ← gauss₂ σ1 σ2
  pure (o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2)
/-- A sample of Hint-MLWE with Gaussian secret and noise, real or ideal. -/
def hinted (N : ℕ) (π1 π2 σ1 σ2 : ℝ) (real : Prop) (A : Mat) : PMF (Vec 6 Fq × (Fin N → Hint)) := do
  let s ← gauss₂ π1 π2; let t ← (if real then pure (image A s) else unif _)
  pure (t, ← hints N σ1 σ2 s)
end Common

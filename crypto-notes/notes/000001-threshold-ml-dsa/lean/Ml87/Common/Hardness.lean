import Ml87.Common.Dist
-- A copy of `Common.Hardness` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The assumptions

Each definition gives the advantage of one named program against one problem, and a security theorem bounds the success
of an adversary by such advantages of explicit reductions. Distributions and norm bounds are parameters, and the
instances under ML-DSA-87 have names.

* No running time is counted, so the lattice problems and the games of ML-DSA have solvers that make a few calls at most.
  No claim says "there is a solver" of such a problem or assumes a bound for all its solvers. (Problems on a random oracle
  alone, such as a collision, are bounded by the count of calls.) A term has content through its written reduction alone, whose draws, tests and
  result a reader checks for cost. A collision under a fixed hash is read in this sense too: one exists, and the
  reduction turns a forger into a program that prints it.
* Calls are classical. The library `Quantum` carries claims to adversaries that call oracles in superposition.
* The lattice problems and the games of ML-DSA are stated in a `World`, which fixes the oracles, how the hash `H` of
  FIPS 204 is called and how the public matrix is drawn. The others take an environment, or fix their own oracle.
* Advantages of decision problems carry a sign. A term `+ Adv` or `- Adv` in a bound may be weakened to `+ |Adv|`. -/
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
Programs compute them and call nothing, so counts of calls say nothing here. -/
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
/-- Decision MLWE on ML-DSA-87's matrix: tell `A s₁ + s₂`, for `(s₁, s₂)` drawn from `χ`, from a uniform vector. -/
def mlwe (χ : PMF Pair) (D : W.Distinguisher (Vec 8 Fq)) : ℝ := lwe W.env W.matrix (fun a => image a.2) χ D
/-- The instance under ML-DSA-87, with coefficients uniform on `[-2, 2]` (ePrint 2017/916, equation 21). It is the published
problem where `A` is uniform. With a fixed ExpandA it is an assumption on that function too. -/
abbrev mlwe87 := W.mlwe Stock.key
end World
/-- The continuous Gaussian of standard deviation `a` on each coefficient. -/
def normal (n : ℕ) (a : ℝ) : Measure (Vec n ℝ) := Measure.pi fun _ => gaussianReal 0 (a ^ 2).toNNReal
/-! ## Short integer solutions -/
namespace World
variable (W : World)
/-- MSIS: find `(x, u) ≠ 0` with `A x + u = 0`, `‖x‖∞ ≤ b₁` and `‖u‖∞ ≤ b₂`. -/
def msis (b₁ b₂ : ℕ) (B : Rho × Mat → W.Prog (Vec 7 Fq × Vec 8 Fq)) : ℝ := W.Pr do
  let a ← W.matrix; let (x, u) ← B a
  pure ((x, u) ≠ 0 ∧ a.2.app x + u = 0 ∧ size (centred x) ≤ b₁ ∧ size (centred u) ≤ b₂)
/-- The bounds that strong unforgeability of ML-DSA-87 needs: `2 (γ₁ - β - 1)` and `4 γ₂ + 2`. Both lie within the published
single bound `max(2 (γ₁ - β), 4 γ₂ + 2) = 1048336` (ePrint 2017/916, equation 23), so a solution here is one there. -/
abbrev msis87 := W.msis 1048334 1047554
/-- A solution of SelfTargetMSIS: `μ`, `w₁` and `z`. -/
abbrev Target := Bytes × Vec 8 (ZMod 16) × Vec 7 Fq
/-- SelfTargetMSIS with the hash called twice, as Verify calls it. For uniform `t`, find 64 bytes `μ`, `w₁` and `z` with
`‖z‖∞ ≤ b₁` and `‖2 γ₂ w₁ - (A z - c t)‖∞ ≤ b₂`, where `c = SampleInBall(H(μ ‖ w₁))`. At ML-DSA-87, `Ml87.Glaze.oneOracle` reduces it
to the published form with one oracle, and only bounds of Glaze are joined to that step. -/
def stmsis (b₁ b₂ : ℕ) (B : Rho × Mat → Vec 8 Fq → W.Prog Target) : ℝ := W.Pr do
  let a ← W.matrix; let t ← sample (unif (Vec 8 Fq)); let (mu, w1, z) ← B a t
  let (_, c) ← challengeOf W.hash mu w1
  pure (mu.length = 64 ∧ size (centred z) ≤ b₁ ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.2.app z - scale c t))) ≤ b₂)
/-- The bound under ML-DSA-87: `ζ = max(γ₁ - β, 2 γ₂ + 1 + 2^(d - 1) τ) = 769537` (ePrint 2017/916, equation 22). The published
proofs use the form with one oracle. -/
abbrev stmsis87 := W.stmsis 769537 769537
end World
/-! ## Unforgeability of a signature scheme -/
/-- A signature scheme whose algorithms may call oracles. A signer may give up. -/
structure SigScheme (Q : Type) (R : Q → Type) where
  (PK SK Sig : Type) (keygen : Prog Q R (PK × SK))
  (sign : SK → Bytes → Prog Q R (Option Sig)) (verify : PK → Bytes → Sig → Prog Q R Prop)
namespace SigScheme
variable (Γ : SigScheme Q R) (E : Env Q R)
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
end SigScheme
/-- What a forger sees of `t`: all of it, or `2^d t₁` alone as in the standard's public key. -/
def shown (full : Bool) (t : Vec 8 Fq) : Vec 8 Fq := if full then t else scaleUp (high t)
namespace World
variable (W : World)
/-- ML-DSA-87 on ideal draws, with keys drawn from `χ`, at most `L` passes of the signer's loop and at most `ω` hints.
If `full` holds, the public key shows `t₀` too, as in the published proofs. -/
def mldsa (full : Bool) (χ : PMF Pair) (L ω : ℕ) : SigScheme W.Q W.R where
  PK := (Rho × Mat) × Vec 8 Fq
  SK := (Rho × Mat) × Pair
  Sig := Sig
  keygen := do let a ← W.matrix; let s ← sample χ; pure ((a, shown full (image a.2 s)), a, s)
  sign k := Stock.sign W.hash ω L k.1 k.2
  verify k := accepts W.hash ω (.of k.1 k.2)
abbrev euf87 (full : Bool) (L : ℕ) := (W.mldsa full Stock.key L 75).euf W.env
end World

end Common

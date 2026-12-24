import Cost.Statement.Circuit
import Common.Ladder.Statement.Forgery
import Common.Ladder.Statement.Convolve
/-! # The ladder theorems, with reductions that are short and fast programs

The claims of `Common.Ladder` name their reductions. Here each claim says only that a reduction *exists* as a program of
the step machine, of bounded length and running time. So the bound means something for efficient adversaries, and no
reduction has to be read. A solver costs the adversary's own work, the steps `T` of the claim, and the price of `Forwards` for
each query. Each reduction passes oracle queries on unchanged, so it also runs around a quantum adversary whose oracles are
fixed functions (`Cost.Statement.Quantum`).

In each claim the programs come first: one program serves all oracles, codes of queries, prices, environments and
adversaries. It may still hold constants of up to five bits a symbol, so the problems are assumed hard for programs of the
stated length, with a matrix that is drawn after them. SelfTargetMSIS is in the form with the verifier's two calls of `H`. The
step to the published form (`Common.Ladder.OneOracle`) is not counted here. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder Val Circuit
open Data (code)

instance : Data Sig := ⟨fun s => code (s.ct, s.z, s.h)⟩
instance : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩

/-- The oracles: the hash `H` of FIPS 204 and any others, whose queries and answers have one-to-one codes. Answers have at
most `ρ` bits, and one Keccak permutation costs `g` steps. -/
structure Oracles where
  (Z : Type) (V : Z → Type) [query : Data Z] [answer : ∀ z, Data (V z)] [some : ∀ z, Nonempty (V z)]
  (query_inj : Function.Injective (code : Z → Val)) (answer_inj : ∀ z, Function.Injective (code : V z → Val))
  (ρ g : ℕ) (hash_fits : 2050 ≤ ρ) (fits : ∀ z (r : V z), (code r).size ≤ ρ)
attribute [instance] Oracles.query Oracles.answer Oracles.some
namespace Oracles
variable (O : Oracles)
abbrev Q := Bytes ⊕ O.Z
abbrev R := Two (fun _ : Bytes => Out) O.V
instance : ∀ x, Nonempty (O.R x) | .inl _ => inferInstanceAs (Nonempty Out) | .inr z => O.some z
/-- A call of `H`. -/
def hash (x : Bytes) : Prog O.Q O.R Out := call (R := O.R) (.inl x)
/-- Any environment may answer the oracles (random functions, fixed functions, a host with a state), and any program may
draw the matrix. -/
abbrev world (env : Env O.Q O.R) (matrix : Prog O.Q O.R (Rho × Mat)) : World := ⟨_, _, env, O.hash, matrix⟩
/-- The price of a call of `n` bits: the permutations that absorb it and those that squeeze a whole answer. -/
def toll (n : ℕ) : ℕ := O.g * (n / 1088 + O.ρ / 1088 + 1)
/-- Reductions get randomness and nothing else: a uniform number up to `n` (distribution 0), or `n` uniform bits
(distribution 1), at the price of the bits, fresh or through a private random function. There are no subroutines. Coins give
distribution 0 exactly in under two tries on average. -/
def library : Library where
  law | 0, u => (unif (Fin (u.snd.nat + 1))).map fun x => num x.val | _, u => (unif (Fin (2 ^ u.snd.nat))).map fun x => num x.val
  box _ _ := pure (num 0)
  fee | 0, u => u.snd.size | _, u => u.snd.nat
  toll z := O.toll (z.elim id (·.2)).size

variable {I α I' : Type} (α' : Type) [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α']
/-- The program that the reduction `M` makes of the adversary `A`. All calls of `A` are oracle queries. -/
def run (M : Reduction) (A : I → Prog O.Q O.R α) (i : I') : Prog O.Q O.R α' :=
  (M.layer O.library fun _ => true : Layer I O.R α I' O.R α').run A i
/-- Each output of `A` has at most `w` bits. -/
def Brief (A : I → Prog O.Q O.R α) (w : ℕ) : Prop := ∀ i, Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ w
/-- A classical query of `n` bits costs `M` the call below and `2 n + 2` steps. As a circuit, on a query register of any shape
`t`, it costs three units beyond the price of that one call. -/
def Forwards (M : Reduction) (s : Val) : Prop :=
  M.Quick O.R O.R O.library (fun _ => true) O.ρ O.ρ (fun y => O.toll (code y).size + 2 * (code y).size + 2) s ∧
  ∀ (L : Lent) a t, ∀ x ∈ called L O.g none t, Wired L a O.g M (.known (num 0)) t (fun d => (x.back d).1 + 3) s
variable (I') in
/-- Around `A`, the reduction `M` takes at most `T` steps of its own, and answers each query by at most one call below, with no private oracle. Inputs of the
lattice problems, and of the adversary, have under `2^18` bits. -/
def Runs (M : Reduction) (A : I → Prog O.Q O.R α) (T : ℕ) : Prop :=
  M.Costs I' α' O.R O.library (fun _ => true) O.ρ (2 ^ 18 + O.ρ) A (2 ^ 18) T (O.Forwards M) ∧
  Law.Pointwise (fun _ => true) Sum.isLeft 1 (M.layer O.library fun _ => true : Layer I O.R α I' O.R α').host
end Oracles

/-- An instance of MLWE or of SelfTargetMSIS: the seed, the matrix and a vector. -/
abbrev Instance := (Rho × Mat) × Vec 6 Fq
/-- Each instance fits the bound on inputs. -/
def InstancesFit : Prop := ∀ i : Instance, (code i).size ≤ 2 ^ 18
/-- **Key-only forgery.** Two programs of at most `2^15` symbols turn each forger, under keys of any distribution `χ` and a hash that keeps its answers, into
solvers for MLWE at `χ` and for ML-DSA-65's instance of SelfTargetMSIS. On forgeries of `w` bits they take `2^29 + 2^7 w` steps
and at most four calls of `H`. -/
def KeyOnlyForgery : Prop := ∀ (full : Bool) (ω : ℕ), ω ≤ 1536 → ∃ M₁ M₂ : Reduction, M₁.size ≤ 2 ^ 15 ∧ M₂.size ≤ 2 ^ 15 ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ (B : KeyOnly W) (w : ℕ), O.Brief B w →
    let T := 2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14)
    O.Runs Instance Prop M₁ B T ∧ O.Runs Instance World.Target M₂ B T ∧ (W.Consistent → ∀ χ,
      W.nma full χ ω B ≤ W.mlwe χ (fun a t => O.run Prop M₁ B (a, t)) + W.stmsis65 fun a t => O.run _ M₂ B (a, t))

/-- A distinguisher, with its two arguments as one input. -/
abbrev joined {W : World} (D : W.Distinguisher (Vec 6 Fq)) (i : Instance) : W.Prog Prop := D i.1 i.2
/-- **Wide boxes.** MLWE with coefficients uniform on `9 (m₁ + 1)` and `9 (m₂ + 1)` consecutive values is at least as hard as
ML-DSA-65's own instance, with no loss, by a program of `2^13` symbols in `2^29` steps. -/
def Boxes : Prop := ∀ (lo₁ lo₂ : ℤ) (m₁ m₂ : ℕ), |lo₁| < q → |lo₂| < q → m₁ < q → m₂ < q → ∃ M : Reduction, M.size ≤ 2 ^ 13 ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ D : W.Distinguisher (Vec 6 Fq),
    O.Runs Instance Prop M (joined D) (2 ^ 29) ∧
    W.mlwe (indep₂ (fun _ => interval lo₁ (9 * m₁ + 8)) fun _ => interval lo₂ (9 * m₂ + 8)) D =
      W.mlwe65 fun a t => O.run Prop M (joined D) (a, t)
/-- The mass of `p` outside `[-B, B]`. -/
def tail (p : PMF ℤ) (B : ℕ) : ℝ := (p.toOuterMeasure {x | B < x.natAbs}).toReal
/-- **Any added noise.** For coefficients drawn from `ν₁` and `ν₂`, the program holds two tables of `2 B` thresholds of `k`
bits, which count in its length, and scans one for each coefficient. It loses the tails and the rounding. -/
def Noise : Prop := ∀ (ν₁ ν₂ : PMF ℤ) (B k : ℕ), B < q → ∃ M : Reduction, M.size ≤ 2 ^ 13 + 2 * ((2 * B + 1) * (k + 3)) ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ D : W.Distinguisher (Vec 6 Fq),
    O.Runs Instance Prop M (joined D) (2 ^ 29 + 2816 * ((2 * B + 1) * (3 * k + 120))) ∧ ∀ χ,
    |W.mlwe (conv χ (indep₂ (fun _ => ν₁) fun _ => ν₂)) D - W.mlwe χ fun a t => O.run Prop M (joined D) (a, t)| ≤
      1280 * tail ν₁ B + 1536 * tail ν₂ B + 2816 * (2 * B) / 2 ^ k
/-- **Wide Gaussians.** MLWE with centred Gaussian secrets of widths `a₁, a₂ ≥ 21` is at least as hard as ML-DSA-65's own
instance, up to `2^-142`, by a program whose length and time grow linearly with the larger width. -/
def Gaussians : Prop := ∀ (a₁ a₂ : ℝ) (a : ℕ), 21 ≤ a₁ → 21 ≤ a₂ → a₁ ≤ a → a₂ ≤ a → a < 2 ^ 18 →
  ∃ M : Reduction, M.size ≤ 2 ^ 14 * a ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ D : W.Distinguisher (Vec 6 Fq),
    O.Runs Instance Prop M (joined D) (2 ^ 29 + 2 ^ 27 * a) ∧
    |W.mlwe (gauss₂ a₁ a₂) D - W.mlwe65 fun a t => O.run Prop M (joined D) (a, t)| ≤ 1 / 2 ^ 142
end Cost.Ladder

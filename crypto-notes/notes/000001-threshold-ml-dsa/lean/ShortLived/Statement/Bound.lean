import ShortLived.Statement.Game
import Common.Ladder.Statement.Convolve
import Common.Hops.Statement.Rules
import Common.Tools.GaussMeasure
/-! # The bound for one honest signer, with its reductions

The proof sets the commitment hash at each session's point to a value drawn ahead, so that every challenge is known at the
start. It keeps a session's challenge only while the challenges kept so far fit the budget, and puts 0 in its place after.
A slot that the signer answers always keeps its challenge. The kept challenges stack into a matrix `C` with `CᵀC ≤ B`, so
all the responses together are worth one noisy copy of the share, and given that copy the share is a discrete Gaussian
of width at least 6 around a known centre. Such a Gaussian is a stock secret, uniform on `[-4, 4]`, plus an independent
rest (`Common.Ladder.Gaussians`). So the key hides under ML-DSA-65's own MLWE, and a forgery under the uniform key that is
left solves ML-DSA-65's own SelfTargetMSIS. The MLWE term is a signed advantage, so it keeps a factor of its own.

Each reduction runs the adversary once, answers its calls of `H` by one call below or by a value that it set, and draws
its Gaussians exactly. The simulation of the copy draws continuous Gaussians, and turns them into integers by a rounding.
Lean counts calls, not work: exact continuous draws are efficient only in principle, and no term here pays for finite
precision; `Cost.oneSigner` (`Cost/Statement/ShortKeys.lean`) gives the same bound with counted programs that draw coins
alone, at the cost of `2^-199` at the rows. For a
quantum adversary the terms are those of the reductions at its classical shadow; `solvers` (`ShortLived.Main`) shows that
there they are quantum programs with its calls and layers. -/
noncomputable section
namespace ShortLived
open Common Common.Ladder Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

/-! ## Widths -/
/-- The widths of the exact Gaussians that the distributions of the share (`s1`, `s2`) and of the nonces (`y1`, `y2`) approach. -/
structure Widths where (s1 s2 y1 y2 : ℝ)
namespace Widths
variable (W : Widths) (B : ℝ)
/-- A nonce of width `y` is a continuous Gaussian of variance `y² - 4` rounded at width 2. -/
def cont (y : ℝ) : ℝ := y ^ 2 - 4
/-- The width of one noisy copy of a part of the share that is worth the budget `B` of responses. -/
def copy (y : ℝ) : ℝ := √(cont y / B)
/-- The width of a part of the share given the copy: `1/a² = 1/s² + B/(y² - 4)`. -/
def post (s y : ℝ) : ℝ := √((1 / s ^ 2 + B / cont y)⁻¹)
/-- Given the copy `e`, the share's part is a Gaussian around `pull · e`. -/
def pull (s y : ℝ) : ℝ := post B s y ^ 2 / copy B y ^ 2
end Widths

/-! ## The noisy copy -/
/-- A probability measure on a countable type, read as a distribution (a point mass if the measure is not one). -/
def toLaw {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] [Inhabited β] (μ : Measure β) : PMF β :=
  if h : IsProbabilityMeasure μ then @Measure.toPMF β _ _ _ μ h else PMF.pure default
/-- The matrix of `v ↦ (c_0 v, .., c_(n-1) v)` on `m` ring elements, over the reals. -/
def stack (m : ℕ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) : Matrix (Fin n × Fin (m * 256)) (Fin (m * 256)) ℝ :=
  .of fun i k => scale (cs i.1) (Pi.single k (1 : ℝ)) i.2
/-- The distribution of the copy: a share from the exact Gaussian, with continuous noise added to each part. -/
def copyMeasure (W : Widths) (B : ℝ) : Measure (Vec 5 ℝ × Vec 6 ℝ) :=
  ((gauss₂ W.s1 W.s2).toMeasure.prod ((normal 5 (Widths.copy B W.y1)).prod (normal 6 (Widths.copy B W.y2)))).map
    fun x => (fun i => (x.1.1 i : ℝ) + x.2.1 i, fun i => (x.1.2 i : ℝ) + x.2.2 i)
/-- The hints on `m` ring elements given their copy `e`: a continuous Gaussian around `C e` whose covariance fills the
variance `ω` of each response, rounded at width 2. The covariance is positive semidefinite when `CᵀC ≤ B`. -/
def hintMeasure (m : ℕ) (ω B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) (e : Vec m ℝ) : Measure (Fin n × Fin (m * 256) → ℤ) :=
  (multivariateGaussian (WithLp.toLp 2 (stack m cs *ᵥ e)) (ω • (1 - B⁻¹ • (stack m cs * (stack m cs)ᵀ)))).bind
    (Gauss.RR 2)
/-- Draw the copy, then a part of the share given the copy by `given`, and the hints given the copy. -/
def copiedWith (W : Widths) (B : ℝ) (given : Vec 5 ℝ × Vec 6 ℝ → PMF Pair) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) :
    PMF (Pair × (Fin n → Pair)) :=
  toLaw ((copyMeasure W B).bind fun e =>
    ((given (Widths.pull B W.s1 W.y1 • e.1, Widths.pull B W.s2 W.y2 • e.2)).toMeasure.prod
      ((hintMeasure 5 (Widths.cont W.y1) B cs e.1).prod (hintMeasure 6 (Widths.cont W.y2) B cs e.2))).map
      fun x => (x.1, fun k => (fun i => x.2.1 (k, i), fun i => x.2.2 (k, i))))
/-- The share given the copy, a discrete Gaussian around its centre, with the hints for the kept challenges `cs`. -/
def copiedShare (W : Widths) (B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) : PMF (Pair × (Fin n → Pair)) :=
  copiedWith W B (gaussAt (Widths.post B W.s1 W.y1) (Widths.post B W.s2 W.y2)) cs
/-- The same with the share's rest in place of the share: the share itself is a stock secret plus this rest. -/
def copied (W : Widths) (B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) : PMF (Pair × (Fin n → Pair)) :=
  copiedWith W B (restAt (Widths.post B W.s1 W.y1) (Widths.post B W.s2 W.y2)) cs

/-! ## The reductions -/
variable (S : Signer)
/-- The challenges that the simulation keeps: a slot keeps its challenge if it fits the budget after the slots before it,
as kept, and is 0 otherwise. -/
def keptList (B : ℕ) (cs : List (Fin 256 → ℤ)) : List (Fin 256 → ℤ) :=
  cs.foldl (fun acc c => acc ++ [if Fits B (acc ++ [c]) then c else 0]) []
def kept (cs : ℕ → Fin 256 → ℤ) : ℕ → Fin 256 → ℤ := fun k => (keptList S.B ((List.range S.cap).map cs)).getD k 0
/-- The values that the slots set as commitment hashes, drawn ahead, and each slot's challenge, read from `H` there. -/
def ahead : Prg ((ℕ → Out) × (ℕ → Fin 256 → ℤ)) := do
  let outs ← sample (unif (Fin S.cap → Out))
  let cs ← each S.cap fun k => sampleInBall <$> call (take 48 (outs k))
  pure (fun k => if h : k < S.cap then outs ⟨k, h⟩ else 0, fun k => if h : k < S.cap then cs ⟨k, h⟩ else 0)
/-- What a reduction fixes ahead: at the key's request the key and its image part, the value that each slot sets, each slot's
challenge and its kept form, and each slot's hint `c' s + y`. -/
structure Fixed where
  (key : Vec 6 Fq → Vec 6 Fq × Vec 6 Fq) (outs : ℕ → Out) (cs cs' : ℕ → Fin 256 → ℤ) (h : ℕ → Pair)
/-- The points set so far with their values, the key with its image part, and the sessions. -/
structure Sim where (table : Bytes → Option Out) (t : Option (Vec 6 Fq × Vec 6 Fq)) (sessions : ℕ → Option Session)
/-- `H` with the points that were set. -/
def look (table : Bytes → Option Out) (x : Bytes) : Prg Out := (table x).elim (call x) pure
/-- The simulated signer. Its share and nonces stand for the rotated ones, so it reads no rotation. A session shows
`Ā h - c' t`, which is `Ā X^g y` in the real run, and sets its point. A response is the hint's first part. -/
def simStep (a : Rho × Mat) (p : Fixed) : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)
  | .hash x, st => (·, st) <$> look st.table x
  | .key _ o, st => pure (match st.t with
    | none => (some (p.key o).1, { st with t := some (p.key o) })
    | some _ => (none, st))
  | .open k msg g o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then do
        let x := S.form (image a.2 (p.h k) - scale (p.cs' k) t.2)
        let mu ← digest (look st.table) (PK.of a t.1) msg
        let table := update st.table (mu ++ w1Encode (S.point o x)) (some (p.outs k))
        pure (some x, ⟨table, st.t, update st.sessions k (some ⟨mu, p.cs k, (p.h k).1, g⟩)⟩)
      else pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.sessions k with
    | some e => if ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32 then (some e.y, st) else (none, st)
    | none => (none, st))
def Sim.empty : Sim := ⟨fun _ => none, none, fun _ => none⟩
variable {S}
/-- **The MLWE reduction.** The key's image part is the challenge plus the image of the share's rest, and the hints come
from the noisy copy. On a stock sample this is the game up to factors; on a uniform one the key is uniform. -/
def toKey (W : Widths) (𝒜 : Adversary S) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (ν, hs) ← sample (copied W S.B fun k : Fin S.cap => cs' k)
  let t := b + image a.2 ν
  let p : Fixed := ⟨fun o => (t + o, t), outs, cs, cs', fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩
  let r ← (𝒜 a).serve (simStep S a p) .empty
  winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions
/-- **The SelfTargetMSIS reduction.** The key is the target, and the hints are real on a share that the key does not
hold. It outputs a signature whose point was not set. -/
def toSis (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  let h k := if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0
  let p : Fixed := ⟨fun o => (t, t - o), outs, cs, cs', h⟩
  let r ← (𝒜 a).serve (simStep S a p) .empty
  let found ← r.1.2.mapM fun sg => do
    let x ← recompute (look r.2.table) (PK.of a t) r.1.1 sg; pure (x.1, x.2.1, sg.z)
  pure ((found.find? fun x => r.2.table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0))

/-! ## The bound -/
variable (S)
/-- What the bound takes of the signer: distributions at most `1 + eS` times exact Gaussians at each point, nonces wider than
2, posterior widths of at least 6, and a mass of at most `μ` for each value of `w₁`, as a mean over the matrix. -/
structure Signer.Fit (W : Widths) (eS μ : ℝ) : Prop where
  share : RatioLe (.ofReal (1 + eS)) S.share (gauss₂ W.s1 W.s2)
  nonce : RatioLe (.ofReal (1 + eS)) S.nonce (gauss₂ W.y1 W.y2)
  widths : 0 ≤ eS ∧ 0 < W.s1 ∧ 0 < W.s2 ∧ 2 < W.y1 ∧ 2 < W.y2 ∧ 0 < S.B
  posterior : 6 ≤ Widths.post S.B W.s1 W.y1 ∧ 6 ≤ Widths.post S.B W.s2 W.y2
  mass : mean (unif Mat) (fun A => ⨆ (o : S.Off) (g : ZMod 512) (w : Vec 6 (ZMod 16)),
    S.nonce.toOuterMeasure {y | S.point o (S.form (image A (rotP g y))) = w}) ≤ .ofReal μ
  mass_nonneg : 0 ≤ μ
/-- The factor on the MLWE term: the sampler's excess on the draws of one share and its nonces, the rounding at width 2 of
the hints, and the ratio of the deconvolution. -/
def keyFactor (W : Widths) (eS : ℝ) : ℝ := (1 + eS) ^ (S.cap + 1) * Real.exp (2 * (S.cap + 1) * 2816 / 2 ^ 100) *
  Real.exp (1280 * slack (Widths.post S.B W.s1 W.y1) + 1536 * slack (Widths.post S.B W.s2 W.y2))
/-- The factor on the SelfTargetMSIS term, which also pays for the rounding of the hints on the way back. -/
def endFactor (W : Widths) (eS : ℝ) : ℝ := keyFactor S W eS * Real.exp (2 * (S.cap + 1) * 2816 / 2 ^ 100)
/-- **The one-signer bound**, against an adversary with at most `q` calls of `H` and at most `w` signatures in its output.
The first term pays for the points that the proof sets. -/
def Bound : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (q w : ℕ),
  (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) →
  chance S 𝒜 ≤ S.cap * (q + 4 * S.cap + 8 * w + 4) * μ +
    keyFactor S W eS * World.rom.mlwe65 (toKey W 𝒜) + endFactor S W eS * World.rom.stmsis65 (toSis W 𝒜)
/-- **The one-signer bound under the rules on oracles.** The adversary's calls of `H` enter only through `v`, so that a
classical adversary with `q` calls (`Rules.counted q`) gives `Bound` and a quantum adversary with `q` calls in `d` layers
(`Rules.quantum q d h`, at its classical shadow) gives the quantum form. Only the rule on reprogrammed points is used, for
`cap` points with a total mass of at most `cap μ` and the game's own calls of `H`. -/
def BoundRules : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (w : ℕ) (v : Rules),
  (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) → v.Bounds Move.isHash 𝒜 →
  chance S 𝒜 ≤ v.set 1 (4 * S.cap + 8 * w + 4) S.cap (S.cap * μ) +
    keyFactor S W eS * World.rom.mlwe65 (toKey W 𝒜) + endFactor S W eS * World.rom.stmsis65 (toSis W 𝒜)
end ShortLived

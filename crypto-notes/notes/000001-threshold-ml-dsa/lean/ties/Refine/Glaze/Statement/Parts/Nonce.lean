import Refine.Glaze.Statement.Parts.Normal
import Refine.Glaze.Statement.Parts.Rotation
import Refine.Gauss.Statement
import Glaze.Statement.KeyCheck
/-! # The nonce, as an integer program (section 6 of the specification, steps 4 to 7)

On a centred row, polynomial l has a variance of its own (section 3 of specs/glaze-centred.md). On all other rows that
variance is the second one, and the text is that of section 6. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Matrix
open Common (Bytes Fq q)
open Fips204 (R Rq modq ntt intt matrixVectorNTT)
open Mldsa (Gives intProduct par IsMatrix)
open Rime.Lemmas.Sampler (blk bound)
open _root_.Glaze (Elt times Checked)
namespace Nonce

/-- What the sampler reads of a key: the rest x on its scale, kappa^-1 / scale and phi / scale with 96 bits after the
point, and the variances of the integer draw, as fractions: of its two parts, and of polynomial l. -/
structure Rest where
  x : List R
  scale : ℤ
  (inverse phi : R)
  (v₁ v₂ v₀ : ℕ × ℕ)
def wideOf (a : Std.Array I128 256#usize) : R := Vector.ofFn fun j => (a.val[j.val]!).val
def fraction (v : I64 × I64) : ℕ × ℕ := (v.1.val.toNat, v.2.val.toNat)
def restOf (t : key.Tested) : Rest :=
  ⟨t.rest.x.val.map ip, t.rest.scale.val, wideOf t.inverse, wideOf t.phi, fraction t.variances.val[0]!, fraction t.variances.val[1]!,
    fraction t.wide⟩

variable (l k : ℕ) (t : Rest)
/-- The variance of polynomial j. The first l polynomials form the first part. -/
def Rest.var (j : ℕ) : ℕ × ℕ := if j < l then t.v₁ else if j = l then t.v₀ else t.v₂

/-! ## The program -/

/-- Bit p of string i, where the bytes b hold 64 strings of per blocks of 136 bytes. -/
def bit (per : ℕ) (b : Bytes) (i p : ℕ) : Bool := decide (i < 64 ∧ p < 1088 * per) && (b[136 * per * i + p / 8]!).val.testBit (p % 8)
/-- The draw at the variances of the two parts, by the sampler of the crate gauss, made again while it fails. -/
def draw₂ : Flow → ℕ → Option (List R × ℕ) :=
  firstKept (64 * ((l + k) / 2) * 136) fun b =>
    let X := bit ((l + k) / 2) b
    let B₁ := blk t.v₁.1 t.v₁.2
    let B₂ := blk t.v₂.1 t.v₂.2
    if Gauss.fails l k X B₁ B₂ then none else some <| (List.range (l + k)).map fun j => Vector.ofFn fun c =>
      if j < l then Gauss.first l k X B₁ j c else Gauss.second l k X B₁ B₂ (j - l) c
/-- Bit p of string i is bit i of word p, among n words of 8 bytes. -/
def plane (n : ℕ) (b : Bytes) (i p : ℕ) : Bool := decide (p < n) && (number ((b.drop (8 * p)).take 8)).testBit i
/-- Sample1: one polynomial of the variance v from bit planes, made again while it fails. -/
def sample1 (v : ℕ × ℕ) : Flow → ℕ → Option (R × ℕ) :=
  firstKept (Gauss.words v 1 * 8) fun b =>
    let X := plane (Gauss.words v 1) b
    let B := blk v.1 v.2
    if Gauss.fails 1 0 X B B then none else some (Vector.ofFn fun c => Gauss.first 1 0 X B 0 c)
/-- Step 4: the integer draw n_0. Polynomial l is drawn again, on the next bytes, if it has a variance of its own. -/
def draw (f : Flow) (i : ℕ) : Option (List R × ℕ) := do
  let (n, i) ← draw₂ l k t f i
  if t.v₀ = t.v₂ then pure (n, i) else (sample1 t.v₀ f i).map fun y => (n.set l y.1, y.2)
/-- a*(X) = a(X^-1). -/
def adjoint (a : R) : R := Vector.ofFn fun i => if i = 0 then a[0] else -a[-i]
/-- The product of two elements with 96 bits after the point, each term rounded. -/
def wide (a b : R) : R := Vector.ofFn fun i => ∑ e : Fin 256, rounded ((if e ≤ i then b[i - e] else -b[i - e]) * a[e]) 96
/-- The sum of x_j* n_j over the polynomials from a to b. -/
def part (n : List R) (a b : ℕ) (i : Fin 256) : ℤ := ∑ j ∈ Finset.Ico a b, (intProduct (adjoint t.x[j]!) n[j]!)[i]
/-- That sum over the variance v and the scale, with 96 bits after the point, cut toward zero. -/
def cut (n : List R) (a b : ℕ) (v : ℕ × ℕ) (i : Fin 256) : ℤ := (part t n a b i * (v.2 * 2 ^ 96)).tdiv (v.1 * t.scale)
/-- w: one quotient for each variance. -/
def weighed (n : List R) : R := Vector.ofFn fun i => cut t n 0 l t.v₁ i +
  if t.v₀ = t.v₂ then cut t n l (l + k) t.v₂ i else cut t n l (l + 1) t.v₀ i + cut t n (l + 1) (l + k) t.v₂ i
/-- h = kappa^-1 g_0 - phi w over the scale, formed at 96 bits and kept at 80. -/
def shift (g : List ℤ) (n : List R) : R :=
  let head := wide t.inverse (Vector.ofFn fun i => g[i.val]! * (2 : ℤ) ^ 16)
  let tail := wide t.phi (weighed l k t n)
  Vector.ofFn fun i => roundedUp (head[i] - tail[i]) 16
/-- The centres n_0 + x h, with 64 bits after the point. -/
def centres (g : List ℤ) (n : List R) : List R := (List.range (l + k)).map fun j => Vector.ofFn fun i =>
  (n[j]!)[i] * (2 : ℤ) ^ 64 + roundedUp (intProduct (shift l k t g n) t.x[j]!)[i] 16
/-- Each coefficient is drawn around its centre, in turn. -/
def roundOne (f : Flow) (c : R) (i : ℕ) : Option (R × ℕ) :=
  (c.toList.foldlM (fun (p : List ℤ × ℕ) x => (Normal.round x f p.2).map fun y => (p.1 ++ [y.1], y.2)) ([], i)).map
    fun p => (Vector.ofFn fun j => p.1[j.val]!, p.2)
def roundAll (f : Flow) (c : List R) (i : ℕ) : Option (List R × ℕ) :=
  c.foldlM (fun (p : List R × ℕ) x => (roundOne f x p.2).map fun y => (p.1 ++ [y.1], y.2)) ([], i)

variable {l k} (A : Vector (Vector Rq l) k)
/-- A y_1 + y_2 mod q, row after row, for the matrix A of transforms. -/
def image (y : List R) : List ℕ :=
  let y₁ : Vector R l := .ofFn fun j => y[j.val]!
  let y₂ : Vector R k := .ofFn fun r => y[l + r.val]!
  (Fips204.add ((matrixVectorNTT A ((modq y₁).map ntt)).map intt) (modq y₂)).toList.flatMap fun w => w.toList.map ZMod.val
/-- Steps 4, 5 and 7, once. -/
def attempt (cell : ℕ) (g : List ℤ) (f : Flow) (i : ℕ) : Option (Glaze.Nonce × ℕ) := do
  let (n, i) ← draw l k t f i
  let (y, i) ← roundAll f (centres l k t g n) i
  pure (⟨y, (image A y).map (· / cell)⟩, i)
/-- Step 6: a try is kept unless a coefficient of its image is q - 1. -/
def build (cell : ℕ) (g : List ℤ) (f : Flow) : ℕ → Option (Glaze.Nonce × ℕ) :=
  retry (attempt t A cell g f) fun x => q - 1 ∉ image A x.y

/-! ## Premises -/

/-- The ranges of a key's values. The variances fit the sampler. Over the scale, x has a length of at most 2^-5
deviations, each x_j at most 2^11, kappa^-1 at most 2^11, and phi at most 9/8 of 2^20. -/
structure KeyIn (l k : ℕ) (t : Rest) : Prop where
  length : t.x.length = l + k
  scale : 1 ≤ t.scale ∧ t.scale < 2 ^ 23
  fits : Gauss.Fits t.v₁ t.v₂ l k
  variances : ∀ v ∈ [t.v₁, t.v₂, t.v₀], v.1 < 2 ^ 50 ∧ v.2 < 2 ^ 31
  rest : ∀ j < l + k, sq t.x[j]!.toList * (t.var l j).2 * 2 ^ 10 ≤ t.scale ^ 2 * (t.var l j).1 ∧
    sq t.x[j]!.toList ≤ (t.scale * 2 ^ 11) ^ 2
  load : ∑ j ∈ Finset.range (l + k), (sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1 ≤ t.scale ^ 2 / 2 ^ 10
  inverse : t.scale ^ 2 * sq t.inverse.toList ≤ (2 ^ 107) ^ 2
  phi : t.scale ^ 2 * sq t.phi.toList ≤ (9 * 2 ^ 113) ^ 2
  wide : t.v₀ = t.v₂ ∨ Gauss.FitsPlanes t.v₀ 1 ∧ 1 ≤ k
/-- The group's samplers are those of its numbers, its public part holds A, and its cells split q - 1. -/
structure GroupIn [Ext] (g : session.Group) (A : Vector (Vector Rq (setting g).l) (setting g).k) : Prop where
  samplers : nonce.Samplers.new g.derived = .ok g.samplers
  format : g.derived.format = g.row.format ∧ g.public.format = g.row.format
  matrix : IsMatrix g.public.a A
  cell : g.derived.cell.val * 2 ^ (setting g).bits = q - 1
/-- The integer vectors within the sampler's bound on each value. Each draw on a key in range is one of them. -/
def Drawn (l k : ℕ) (t : Rest) (n : List R) : Prop :=
  n.length = l + k ∧ ∀ j < l + k, ∀ v ∈ n[j]!, |v| ≤ bound (t.var l j).1 (t.var l j).2

/-! ## Claims -/

/-- **Samplers::new returns** on a group whose variances are those of a key in range. -/
def Makes : Prop := ∀ [Ext] (g : session.Group) (t : key.Tested), (setting g).Ok g → g.derived.format = g.row.format →
  pairs t.variances.val = (setting g).variances → (t.wide.1.val, t.wide.2.val) = (setting g).wide → KeyIn (setting g).l (setting g).k (restOf t) →
  ∃ s, nonce.Samplers.new g.derived = .ok s
/-- **nonce::build computes build**, for a key that fits the group, on each stream and each latent in range. It never
panics. -/
def Builds : Prop := ∀ [Ext] g A (K : session.Key) O, Words64 → (setting g).Ok g → GroupIn g A → (keyOf K).Fits O (setting g) →
  KeyIn (setting g).l (setting g).k (restOf K.tested) → ∀ d f i x (g0 : Slice I128), Gives d f i → ranges.latent x →
    ints g0.val = x.g.take 256 → Runs (nonce.build d g.samplers g.public K.tested g0)
      (build (restOf K.tested) A g.derived.cell.val.toNat (x.g.take 256) f i) fun r y => nonceOf r.1 = y.1 ∧ Gives r.2 f y.2
/-- **What build gives.** It reads on in the stream. Each coefficient of y is below 2^45 in size, and within 224 of the
rounded centre of some vector within the sampler's bound. The image has no coefficient q - 1, and the cells are those of the image. -/
def Yields : Prop := ∀ (l k : ℕ) t (A : Vector (Vector Rq l) k) (cell bits : ℕ) x f i, KeyIn l k t → cell * 2 ^ bits = q - 1 →
  ranges.latent x → ∀ y ∈ build t A cell (x.g.take 256) f i, i < y.2 ∧ y.1.y.length = l + k ∧ (∀ v ∈ y.1.y, Small 45 v) ∧
    (∃ n, Drawn l k t n ∧ ∀ j < l + k, ∀ c : Fin 256,
      |(y.1.y[j]!)[c] - roundedUp ((centres l k t (x.g.take 256) n)[j]!)[c] 64| ≤ 224) ∧
    q - 1 ∉ image A y.1.y ∧ y.1.cells = (image A y.1.y).map (· / cell) ∧ y.1.cells.length = k * 256 ∧
    ∀ v ∈ y.1.cells, v < 2 ^ bits

/-- An integer element over a divisor. -/
def real (a : R) (d : ℝ) : Elt := fun i => a[i] / d
/-- w = X^T Sigma_0^-1 n_0, in real numbers. -/
def exactW (l k : ℕ) (t : Rest) (n : List R) : Elt :=
  ∑ j ∈ Finset.range (l + k), (((t.var l j).2 : ℝ) / (t.var l j).1) • (times (real t.x[j]! t.scale))ᵀ *ᵥ real n[j]! 1
/-- n_0 + x (kappa^-1 g_0 - phi w) in real numbers, on the key's values of kappa^-1 and phi. -/
def exact (l k : ℕ) (t : Rest) (g : Elt) (n : List R) (j : ℕ) : Elt :=
  real n[j]! 1 + times (real t.x[j]! t.scale) *ᵥ
    (times (real t.inverse (2 ^ 96 / t.scale)) *ᵥ g - times (real t.phi (2 ^ 96 / t.scale)) *ᵥ exactW l k t n)
/-- **The centres are near the exact ones**: within 2^-55 plus 2^-65 times the scale. -/
def Near : Prop := ∀ (l k : ℕ) t (g : List ℤ) n, KeyIn l k t → n.length = l + k → ∀ j < l + k, ∀ i : Fin 256,
  |((((centres l k t g n)[j]!)[i] : ℤ) : ℝ) / 2 ^ 64 - exact l k t (fun e => g[e.val]! / 2 ^ 80) n j i| ≤
    1 / 2 ^ 55 + (t.scale : ℝ) / 2 ^ 65
/-- The key's values of kappa^-1 and phi lie within ε₁ and ε₂, in length, of the inverse of the model's kappa and of φ. -/
def Shapes (t : Rest) (kappa φ : Elt) (ε₁ ε₂ : ℝ) : Prop := 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧
  (∃ ι, times ι = (times kappa)⁻¹ ∧ ∑ e, (real t.inverse (2 ^ 96 / t.scale) e - ι e) ^ 2 ≤ ε₁ ^ 2) ∧
  ∑ e, (real t.phi (2 ^ 96 / t.scale) e - φ e) ^ 2 ≤ ε₂ ^ 2
/-- **The exact centres are near the model's nonce** X kappa^-1 g_0 + n, with the noise n = n_0 - X φ w, for a latent with
entries of at most G. -/
def AsModel : Prop := ∀ (l k : ℕ) t n (M : Checked (l + k)) (c φ : Elt) (g : _root_.Glaze.Vec (256 + 1)) (ε₁ ε₂ G : ℝ),
  KeyIn l k t → Drawn l k t n → (∀ j, M.poly j = real t.x[j.val]! t.scale) → Shapes t M.kappa φ ε₁ ε₂ → (∀ e, |g e| ≤ G) →
  let noise : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p => real n[p.divNat.val]! 1 p.modNat -
    (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p
  ∀ p : Fin ((l + k) * 256), |exact l k t (fun e => g e.castSucc) n p.divNat p.modNat - (M.party c).nonce g noise p| ≤
    2 ^ 19 * (G * ε₁ + 2 ^ 8 * ε₂)
/-- **Which φ fills the covariance.** Let φ be self-adjoint with 2 φ - φ Γ φ = kappa^-2, for Γ = X^T Sigma_0^-1 X. Then the map
n_0 ↦ n_0 - X φ X^T Sigma_0^-1 n_0 takes the covariance Sigma_0 to Sigma_0 - X kappa^-1 (X kappa^-1)^T, which the model asks of
the noise before the rounding. -/
def Fills : Prop := ∀ (r : ℕ) (M : Checked r) (c φ : Elt), (∀ p, 0 < M.dev p) → (times φ)ᵀ = times φ →
  2 • times φ - times φ * (M.matrixᵀ * M.cov₀⁻¹ * M.matrix) * times φ = (times M.kappa)⁻¹ * ((times M.kappa)⁻¹)ᵀ →
  let L := 1 - M.matrix * times φ * M.matrixᵀ * M.cov₀⁻¹
  L * M.cov₀ * Lᵀ = M.cov₀ - (M.party c).lift * (M.party c).liftᵀ
/-- **The value w is that of Fills.** If the model has the key's rest and variances, w is X^T Sigma_0^-1 n_0. -/
def Weighted : Prop := ∀ (l k : ℕ) (t : Rest) (n : List R) (M : Checked (l + k)), (∀ j, M.poly j = real t.x[j.val]! t.scale) →
  (∀ j, 0 < M.dev j ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2) →
  exactW l k t n = (M.matrixᵀ * M.cov₀⁻¹) *ᵥ fun p => real n[p.divNat.val]! 1 p.modNat
/-- **The centres are those of the model's nonce, with the model's covariance.** Let the model have the key's rest and
variances, let φ be a self-adjoint solution of the equation of Fills, and let the key's values lie near kappa^-1 and φ. Then
the centres lie near X kappa^-1 g_0 + L n_0, where L takes Sigma_0 to the covariance that the model asks of the noise. -/
def Joins : Prop := ∀ (l k : ℕ) t n (M : Checked (l + k)) (c φ : Elt) (g : List ℤ) (ε₁ ε₂ G : ℝ), KeyIn l k t → Drawn l k t n →
  (∀ j, M.poly j = real t.x[j.val]! t.scale) → (∀ j, 0 < M.dev j ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2) →
  Shapes t M.kappa φ ε₁ ε₂ → (times φ)ᵀ = times φ →
  2 • times φ - times φ * (M.matrixᵀ * M.cov₀⁻¹ * M.matrix) * times φ = (times M.kappa)⁻¹ * ((times M.kappa)⁻¹)ᵀ →
  (∀ e < 257, |((g[e]! : ℤ) : ℝ) / 2 ^ 80| ≤ G) →
  let L := 1 - M.matrix * times φ * M.matrixᵀ * M.cov₀⁻¹
  L * M.cov₀ * Lᵀ = M.cov₀ - (M.party c).lift * (M.party c).liftᵀ ∧ ∀ p : Fin ((l + k) * 256),
    |((((centres l k t g n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64 - (M.party c).nonce
      (WithLp.toLp 2 fun e => ((g[e.val]! : ℤ) : ℝ) / 2 ^ 80) (WithLp.toLp 2 (L *ᵥ fun p => real n[p.divNat.val]! 1 p.modNat)) p| ≤
      1 / 2 ^ 55 + (t.scale : ℝ) / 2 ^ 65 + 2 ^ 19 * (G * ε₁ + 2 ^ 8 * ε₂)

end Nonce
end Refine.Glaze

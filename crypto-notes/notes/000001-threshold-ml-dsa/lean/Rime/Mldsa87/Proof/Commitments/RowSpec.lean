import Rime.Mldsa87.Proof.Lemmas.Ring
import Rime.Mldsa87.Proof.Lemmas.Spec
/-! # The step to the gadget, at a row

The types, laws and checks of a commitment at a row of the stamped form. The gadget is any map from the matrix to m
images, and the sampler is any map on uniform coins. The table stays free. Laws are exact, and the images of columns
are shown with no bit dropped, which gives the table more than a Commit shows. -/
open Rime.Mldsa87 Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal NNReal
open Common (Vec Fq)
open Rime.Lemmas.Binding (Ex ind Scheme)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.Ring (Ix blk mulZ)
variable (ρ : Mldsa87.Row) (gad : Mat → Fin ρ.m → Vec 8 Fq)

/-- A commitment of the row for the matrix A: the laws of columns, cores and free parts, the images of columns with or
without the gadget, hints and cells. -/
def scheme (A : Mat) : Binding.Scheme (Fin ρ.m → Pair) (Fin ρ.K → Pair) (Fin ρ.K → Pair) (Fin ρ.K → Digits ρ)
    (Fin ρ.m → Vec 8 Fq) (Fin ρ.K → Bound 13) (Fin ρ.K → Pair) where
  PR := piPMF fun _ => gauss₂ √ρ.vc1 √ρ.vc2
  Px := piPMF fun _ => gauss₂ √(32 * ρ.V) √ρ.V
  Pg := piPMF fun _ => gauss₂ √ρ.vx1 √ρ.vx2
  D b R a := image A (R a) + if b then gad A a else 0
  hint R u g k := (Mldsa87.mix (u k) fun a => (R a).1, Mldsa87.mix (u k) fun a => (R a).2) + g k
  rd0 w k := encode 13 (image A (w.1 k + w.2 k))
  rd1 w u k := encode 13 (image A (w.1 k + w.2 k) - Mldsa87.mix (u k) (gad A))
  rdB x h D u k := encode 13 (image A (x k + h k) - Mldsa87.mix (u k) D)
  rdB_real R u x g := funext fun k => congrArg (encode 13) (cell_real A (u k) R (x k) (g k))
  rdB_gad R u x g := funext fun k => congrArg (encode 13) (cell_gadget A (u k) R (gad A) (x k) (g k))
  mu := piPMF fun _ => cellLaw (encode 13)
  Op _ := PMF.pure default
  ok u := narrow u = true
  strict := true

/-- Variances in one part of a vector: S and P of the two summands of a column, N of the noise on a hint, and Z of the
instance of MLWE for the first summand given the hints. -/
structure Block where (S P N Z : ℝ)
/-- The variance of the first summand given its hint. -/
def Block.a (w : Block) : ℝ := w.S * w.N / (w.S + w.N)
/-- The conditions on these variances, for the variances Vc of a column and Vf of a free part and the bound lam on the
digits. -/
def Block.Fits (w : Block) (Vc Vf lam : ℝ) : Prop := 0 < w.S ∧ 0 < w.P ∧ 0 < w.N ∧ Vc = w.S + w.P ∧ 4 * Vc ≤ w.S * w.P ∧
  4 ≤ w.S - w.a ∧ 9 < Vf ∧ lam * w.N ≤ Vf - 9 ∧ 4 ≤ w.Z ∧ 4 * w.a ≤ w.Z * (w.a - w.Z)
/-- The variances in both parts, with the conditions on them and on the row. -/
structure Widths where
  (one two : Block)
  fits : one.Fits ρ.vc1 ρ.vx1 (lamPlus ρ) ∧ two.Fits ρ.vc2 ρ.vx2 (lamPlus ρ)
  row : 7000000 ≤ ρ.V ∧ ρ.lam < 2 ^ 19 ∧ ρ.K ≤ 256 ∧ ρ.m ≤ 256
  lib : Tokens.Wd (Ix 8 7)
  same : lib.sR = blk 8 7 √ρ.vc1 √ρ.vc2 ∧ lib.sS = blk 8 7 √one.S √two.S ∧ lib.sP = blk 8 7 √one.P √two.P ∧
    lib.sf = blk 8 7 √ρ.vx1 √ρ.vx2 ∧ lib.sh = blk 8 7 √one.N √two.N ∧ lib.a = blk 8 7 √one.a √two.a
/-- At a row within the ranges of Widths, blocks that fit give widths, so the record lib adds no condition. -/
def Given : Prop := ∀ (ρ : Mldsa87.Row) (one two : Block), one.Fits ρ.vc1 ρ.vx1 (lamPlus ρ) → two.Fits ρ.vc2 ρ.vx2 (lamPlus ρ) →
  7000000 ≤ ρ.V ∧ ρ.lam < 2 ^ 19 ∧ ρ.K ≤ 256 ∧ ρ.m ≤ 256 → ∃ w : Widths ρ, w.one = one ∧ w.two = two
variable {ρ} (w : Widths ρ) {n : ℕ}
/-- The challenge that a solver builds from m samples y, with the gadget added if b holds. It draws Gaussians on the reals
and rounds them. -/
def lift (b : Bool) (A : Mat) (y : Fin ρ.m → Vec 8 Fq) :
    Challenge n (Fin ρ.m → Pair) (Fin ρ.K → Digits ρ) (Fin ρ.m → Vec 8 Fq) (Fin ρ.K → Pair) := fun q =>
  (Lat.challenge (vq.symm.toAddMonoidHom.comp (abar A)) w.lib (blk 8 7 √w.one.Z √w.two.Z)
    (fun (u : Digits ρ) a => mulZ 8 7 (u.poly a)) (fun u => narrow u = true) (if b then gad A else 0) y
    fun θ => (fun a => ix ((q θ).1 a), (q θ).2)).map fun p => (p.1, fun θ k => ix.symm (p.2 θ k))
/-- The challenge on real samples of MLWE. -/
def sampled (b : Bool) (A : Mat) :
    Challenge n (Fin ρ.m → Pair) (Fin ρ.K → Digits ρ) (Fin ρ.m → Vec 8 Fq) (Fin ρ.K → Pair) := fun q =>
  (piPMF fun _ => gauss₂ √w.one.Z √w.two.Z).bind fun r => lift gad w b A (fun a => image A (r a)) q

variable {Y Cn M : Type} [Fintype Y] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype M]
/-- What a game adds: the test on the rest, the sampler for one attempt, the table and two chances. -/
structure Play (ρ : Mldsa87.Row) (n : ℕ) (Y Cn M : Type) [Fintype Y] where
  pass : Y → Prop
  passes : (Finset.univ.filter pass).Nonempty
  op : Mat → Bound 13 → Cn → Digits ρ × Option (Pair × Pair)
  serves : Bound 13 → Prop
  V : Mat → Table n M (Fin ρ.K → Digits ρ) Y (Fin ρ.K → Pair) (Fin ρ.K → Pair) (Fin ρ.m → Vec 8 Fq) (Fin ρ.K → Bound 13)
  (η₁ φ : ℝ)
variable (p : Play ρ n Y Cn M)
/-- The data of the step at a row. -/
def hop : Hop Mat (Fin ρ.m → Pair) (Fin ρ.K → Pair) (Fin ρ.K → Pair) (Fin ρ.K → Digits ρ) Y (Fin ρ.K → Cn)
    (Fin ρ.m → Vec 8 Fq) (Fin ρ.K → Bound 13) (Fin ρ.K → Pair) M n where
  ν := unif Mat
  Good := Lat.Good ρ.V
  S := scheme ρ gad
  PS _ := piPMF fun _ => gauss₂ √w.one.S √w.two.S
  PP _ := piPMF fun _ => gauss₂ √w.one.P √w.two.P
  D_add A b R R' := funext fun a => by cases b <;> simp [scheme, image_add]; abel
  pass := p.pass
  passes := p.passes
  op A d c := let s := stack fun k => p.op A (d k) (c k); (s.1, s.2.map fun r => (fun k => (r k).1, fun k => (r k).2))
  serves _ d := ∀ k, p.serves (d k)
  V := p.V
  η₁ := p.η₁
  η₂ := 1 - (1 - p.φ) ^ ρ.K
/-- The distance of the sampler from its law for one attempt, on good matrices and served cells. -/
def farOne : ℝ≥0∞ := ⨆ (A) (d) (_ : Lat.Good ρ.V A ∧ p.serves d), Rime.tv
  (late (prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2))
    (fun r u => encode 13 (image A (r.1 + r.2) - Mldsa87.mix u (gad A))) p.φ d) ((unif Cn).map (p.op A d))
/-- The chance that one cell is not served. -/
def lostOne : ℝ := (Ex (cellLaw (encode 13)) fun d => ind (¬ p.serves d)).toReal
def cellFactor (ρ : Mldsa87.Row) : ℝ≥0 := (Renyi.Resp.e1 (2 ^ (-400 : ℤ))).toNNReal ^ ρ.K
def sumFactor (ρ : Mldsa87.Row) : ℝ≥0 := (Real.exp (ρ.m * 2 ^ (-98.5 : ℝ))).toNNReal
def hintFactor (ρ : Mldsa87.Row) : ℝ≥0 := (Real.exp (ρ.m / 2 ^ 98 + ρ.K / 2 ^ 238)).toNNReal
/-- The constant that fixes the law of types for n commitments. -/
def step (ρ : Mldsa87.Row) (n : ℕ) : ℝ :=
  (1 + 1 / (2 ^ 10 * n)) * Real.exp (7 * ρ.m / 2 ^ 99 + ρ.K / 2 ^ 98 + ρ.K * (n + 1) / 2 ^ 397)
/-- The logarithm of the factor of the step, for n commitments. -/
def kap (ρ : Mldsa87.Row) (n : ℕ) : ℝ := (n + 2) * (ρ.m / 2 ^ 96 + ρ.K / 2 ^ 97 + ρ.K * n / 2 ^ 396) + 1 / 2 ^ 9
/-- The sum of the gaps of a test of m columns, read as tests of one sample of MLWE. -/
def gaps (V₁ V₂ : ℝ) (test : Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞) : ℝ :=
  ∑ i, gapOne (unif Mat) (gauss₂ √V₁ √V₂) image (atColumn (gauss₂ √V₁ √V₂) image test i)
def sizes (V₁ V₂ : ℝ) (test : Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞) : ℝ :=
  ∑ i, |gapOne (unif Mat) (gauss₂ √V₁ √V₂) image (atColumn (gauss₂ √V₁ √V₂) image test i)|

/-- The lattice lemmas give the premises of the theorem at a row. -/
def Facts : Prop := ∀ (ρ : Mldsa87.Row) gad (w : Widths ρ) (n : ℕ) (Y Cn M : Type) [Fintype Y] [Nonempty Y] [Fintype Cn]
  [Nonempty Cn] [Fintype M] (p : Play ρ n Y Cn M), let H := hop gad w p
  H.Smooth (cellFactor ρ) ∧ H.Splits (sumFactor ρ) ∧ H.Hinted (sampled gad w) (hintFactor ρ) ∧
  (∀ A q, ((unif _).bind fun y => lift (n := n) gad w true A y q) = (unif _).bind fun y => lift gad w false A y q) ∧
  H.bad ≤ 1 / 2 ^ 3799 ∧ H.lost ≤ ρ.K * lostOne p ∧ (0 ≤ p.φ → p.φ ≤ 1 → H.far ≤ ρ.K * farOne gad p)
def Share : Prop := ∀ wb ≤ 32,
  ((Finset.univ.filter fun ct : Rime.Dig => low wb ct = true).card : ℝ) / Fintype.card Rime.Dig = 1 / 2 ^ wb
/-- The theorem at a row, for up to 2^68 commitments, with signed sums of gaps and with sums of their sizes. -/
def Token : Prop := ∀ (ρ : Mldsa87.Row) gad (w : Widths ρ) (n : ℕ) (Y Cn M ι : Type) [Fintype Y] [Nonempty Y] [Fintype Cn]
  [Nonempty Cn] [Fintype M] (p : Play ρ n Y Cn M) (c x e err : ℝ) (I : Finset ι) (z u : ι → ℝ),
  1 ≤ n → n ≤ 2 ^ 68 → 0 < p.η₁ → p.η₁ ≤ 1 → 0 ≤ p.φ → p.φ ≤ 1 → 0 ≤ e →
  (∀ A, Sound (narrow · = true) p.pass (p.V A)) →
  (∀ A, Lat.Good ρ.V A → Entries (p.V A) (ρ.K * farOne gad p) x e ∧ Marks (p.V A) c) →
  Mark.Nodes c I z u err → (∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1) →
  let H := hop gad w p
  let drawn := Ex (kinds (step ρ n) n)
  let testA := fun j b A y => drawn fun κ => H.testA A (z j) κ (lift gad w b A y)
  let testS := fun b θ θ' A D => drawn fun κ => H.testS A b θ θ' κ D
  let testN := fun b θ A D => drawn fun κ => H.testN A b θ κ D
  let bound := fun a s nv un : ℝ => Real.exp (kap ρ n) * (H.after +
    (1 - p.η₁) * (H.share / p.η₁ * (a + (∑ j ∈ I, |u j|) / 2 ^ 3799 + err) + p.η₁ * s + nv +
      2 * n * ((2 ^ 10 * n + 1) * x ^ 2 + e + ρ.K * lostOne p)) + p.η₁ * un + (3 * n + 1) / 2 ^ 3799)
  H.before ≤ bound
    (max 0 (∑ j ∈ I, u j * (gaps w.one.Z w.two.Z (testA j false) - gaps w.one.Z w.two.Z (testA j true))))
    (max 0 (-∑ θ, ∑ θ', gaps w.one.P w.two.P (testS false θ θ')) + max 0 (∑ θ, ∑ θ', gaps w.one.P w.two.P (testS true θ θ')))
    (max 0 (∑ θ, (gaps ρ.vc1 ρ.vc2 (testN false θ) - gaps ρ.vc1 ρ.vc2 (testN true θ))))
    (max 0 (∑ θ, gaps ρ.vc1 ρ.vc2 fun A => H.testU A θ)) ∧
  H.before ≤ bound (∑ j ∈ I, |u j| * ∑ b, sizes w.one.Z w.two.Z (testA j b))
    (∑ b, ∑ θ, ∑ θ', sizes w.one.P w.two.P (testS b θ θ')) (∑ b, ∑ θ, sizes ρ.vc1 ρ.vc2 (testN b θ))
    (∑ θ, sizes ρ.vc1 ρ.vc2 fun A => H.testU A θ)
end Rime.Lemmas.OneRound.Tok

import Pingo.Statement.Stock
import Common.Tools.GaussTheta

/-! # Pingo: the key on a ramp

The ten main rows deal their key on a ramp. Each set `V` of `T' - 1` parties names a *piece*, a Gaussian vector on the grid `2⁻¹⁰ ℤ` that
the `g = N - T' + 1` parties outside `V` hold. Each group of `s` parties holds an *estimate*: the pieces that all its members hold, plus a
noise. The integer part of the sum of all pieces is the key, and its fraction is public. A rest is a share less a rounded
combination of estimates. All values of pieces, noises and estimates are counted in steps of the grid.

Fix a set `U` of `f` parties around the corrupt ones. The proof hands out all pieces that a party of `U` holds, all estimates and the
fraction. Given these, the sum of the other pieces is nearly a discrete Gaussian of a known centre and of variance `ϱ²`
(`HiddenSum`). So a sample of MLWE with a rounded continuous secret can be planted in the key (`RampKey`).

**Model.** One dealer draws exactly, with no seeds. The store of a party lists, beside its parts, the pieces and estimates
that it holds, so a corrupt party shows them. The rule for `κ` is any function of the rest.

**Beside `proofs/pingo-keys.md`.** The proof of its Lemma 3 adds a real normal value and rounds by a Gaussian of variance 4. Here one discrete Gaussian
does both, with all the variance that is left, so the problem may be read at the widths 7.2 and 1.475 themselves. The solver for
SelfTargetMSIS takes the fraction from a deal of its own, as in that proof. The problem `mlweR` is the normal form of the premise in section 5.4 of `proofs/rime-wider.md`.
`Statement/Continuous` restates the bound at that premise, and `Ramp.NormalForm` relates the two problems. Its distinguisher is the chance that a program accepts which reads real numbers exactly,
so precision and work are not priced. The problem is an assumption of its own at these widths, and no claim
here relates it to the MLWE instance of ML-DSA-65. The factor `R` has no bound here. `Rate.RampRate` bounds it for the program Shape. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Common.Threshold Coin JointTest
open scoped ENNReal

/-- The numbers of a key on a ramp: the size of the groups, the variances of a piece and of a noise in the two parts, and the
weights `β` in units of `2⁻²⁰`. -/
structure Ramp where (s : ℕ) (piece noise : ℕ × ℕ) (beta : List ℕ)
/-- Table 2 of specs/pingo.md, by `N` and `T'`. -/
def ramps : List ((ℕ × ℕ) × Ramp) := [
  ((5, 3), ⟨2, (198298641, 8322213), (224716716, 9430928), [356553, 133444]⟩),
  ((7, 3), ⟨3, (291359844, 12227812), (668605613, 28060091), [133696, 37547, 47482]⟩),
  ((7, 5), ⟨2, (6914361, 290183), (228847938, 9604308), [75614, 47349]⟩),
  ((9, 3), ⟨4, (331530539, 13913699), (2275976990, 95518373), [41236, 10624, 12182, 0]⟩),
  ((10, 4), ⟨4, (359144495, 15072604), (2242274919, 94103962), [41652, 10773, 12274, 9964]⟩),
  ((10, 7), ⟨3, (9143046, 383717), (29940486, 1256545), [231703, 112519, 77815]⟩),
  ((13, 7), ⟨3, (9110431, 382348), (950724566, 39900080), [36569, 13656, 9643]⟩),
  ((13, 9), ⟨3, (3477837, 145959), (73927125, 3102580), [102366, 48275, 33213]⟩),
  ((19, 13), ⟨3, (376105, 15785), (254287566, 10671960), [33002, 14348, 9865]⟩),
  ((25, 17), ⟨3, (31224, 1311), (607724451, 25505026), [14840, 5904, 4183]⟩)]
/-- The numbers for a row. -/
def rampOf (ρ : Row) : Ramp := (ramps.lookup (ρ.N, ρ.active)).getD ⟨0, 0, 0, []⟩
/-- A rule that gives `κ` for a rest. -/
abbrev Shape := (Fin 11 → Fin 256 → ℝ) → Fin 128 → ℤ
/-- A vector, written into the place of a rest, and read back. -/
def Part.holding (x : Pair) : Part := ⟨0, fun p k => Pieces.coeff x p k, 0⟩
def Part.held (x : Part) : Pair := (fun i => ⌊x.pair.1 i⌋, fun i => ⌊x.pair.2 i⌋)

namespace Ramp
variable (K : Ramp) (ρ : Row)
/-- `g`, the number of holders of a piece. -/
def holders : ℕ := ρ.N - ρ.active + 1
/-- `L`, the least common multiple of the numbers of holders that a piece can have in an active set. -/
def scale : ℕ := (Icc 1 (min (holders ρ) ρ.active)).lcm id
/-- The integer part and the fraction of a vector on the grid. -/
def int (x : Pair) : Pair := (fun i => x.1 i / 1024, fun i => x.2 i / 1024)
def frac (x : Pair) : Pair := (fun i => x.1 i % 1024, fun i => x.2 i % 1024)

/-! ## The dealer -/
/-- The pieces and the estimates. -/
structure Draw where (piece : Sets ρ.N (ρ.active - 1) → Pair) (est : Sets ρ.N K.s → Pair)
/-- A Gaussian pair with the variances `x`. -/
def wide (x : ℕ × ℕ) : PMF Pair := gauss₂ √x.1 √x.2
def draw : PMF (K.Draw ρ) := do
  let s ← indep fun _ => wide K.piece
  pure ⟨s, ← indep fun G => (∑ V with Disjoint V.1 G.1, s V + ·) <$> wide K.noise⟩
variable {K ρ} (shape : Shape) (d : K.Draw ρ)
def Draw.total : Pair := ∑ V, d.piece V
/-- The part of `i` in `A`. The share splits each held piece among its holders in `A`, and the rest subtracts the weighted estimates,
rounded to the grid of the share as the specification rounds them. -/
def Draw.part (i : Fin ρ.N) (A : Finset (Fin ρ.N)) : Part :=
  let cut := ∑ G with i ∈ G.1, K.beta.getD (#(G.1 ∩ A) - 1) 0 • d.est G
  let x : Fin 11 → Fin 256 → ℝ := fun p k => (∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) -
    ((scale ρ * Pieces.coeff cut p k + 2 ^ 19) / 2 ^ 20 : ℤ) / scale ρ) / 1024
  ⟨fun c => ∑ V with i ∉ V.1, ((d.piece V).1 c : Fq) * (1024 * #(A \ V.1) : Fq)⁻¹, x, shape x⟩
/-- The store of `i`: its part at each set with `i`, and at a set without `i` the piece of this set or the estimate of its complement. -/
def Draw.store (i : Fin ρ.N) (W : Finset (Fin ρ.N)) : Part :=
  if i ∈ W then d.part shape i W else if h : #W = ρ.active - 1 then .holding (d.piece ⟨W, h⟩)
  else if h : #Wᶜ = K.s then .holding (d.est ⟨Wᶜ, h⟩) else .holding 0
variable (K ρ) in
/-- One deal: the fraction, the stores and the key. -/
def deal : PMF ((Pair × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair) :=
  (fun d => ((frac d.total, d.store shape), int d.total)) <$> K.draw ρ

/-! ## What the proof hands out -/
variable (K) (U : Finset (Fin ρ.N))
/-- The pieces that a party of `U` holds, all estimates and the fraction, read from the stores. -/
def seen (d : Pair × (Fin ρ.N → Finset (Fin ρ.N) → Part)) : K.Draw ρ × Pair :=
  (⟨fun V => if h : ∃ i ∈ U, i ∉ V.1 then (d.2 h.choose V.1).held else 0,
    fun G => if h : ∃ i, i ∈ G.1 then (d.2 h.choose G.1ᶜ).held else 0⟩, d.1)
/-- What the proof hands out when the parties in `C ⊆ U` are corrupt. -/
def handed (C : Finset (Fin ρ.N)) {h tw deal} : Handed (design ρ h tw Pair deal) where
  Open := K.Draw ρ × Pair
  seen := K.seen U
  more o := o.2
  part o := o.1.store shape
  rests o A := ∑ i ∈ A.1 \ C, (o.1.part shape i A.1).pair + (1024 : ℝ)⁻¹ • real (o.2 - o.1.total)
  shares o A := ∑ i ∈ A.1 \ C, (o.1.part shape i A.1).share + (1024 : Fq)⁻¹ • modq (o.2 - o.1.total).1

/-! ## The hidden sum -/
/-- `ϱ²`, for `H` hidden pieces of variance `v` and `M` groups with noises of variance `w`, where `c` groups hold each piece. -/
def spread (H M c : ℕ) (v w : ℝ) : ℝ := (1 / (H * v) + c ^ 2 / (M * w))⁻¹
/-- The centre `m(y)` is this number times the sum of the bare estimates. -/
def gain (H M c : ℕ) (v w : ℝ) : ℝ := spread H M c v w * c / (M * w)
variable (ρ) in
/-- A function of these numbers on a row, in both parts. The hidden pieces and the groups are those of the `N - f` parties outside `U`. -/
def onRow (F : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : ℝ × ℝ :=
  let G := F ((ρ.N - ρ.f).choose (holders ρ)) ((ρ.N - ρ.f).choose K.s) ((holders ρ).choose K.s)
  (G K.piece.1 K.noise.1, G K.piece.2 K.noise.2)
variable (ρ) in
/-- The premises on the numbers, for an MLWE secret of the widths `a`: the groups are smaller than the holder sets, the hidden sum is
wider than the secret, and the least variance `v₀` of a piece given all else is at least 18. -/
structure Keeps (a : ℝ × ℝ) : Prop where
  size : 0 < K.s ∧ K.s < holders ρ
  pos : 0 < a.1 ∧ 0 < a.2 ∧ 0 < K.piece.1 ∧ 0 < K.piece.2 ∧ 0 < K.noise.1 ∧ 0 < K.noise.2
  room : (1024 * a.1) ^ 2 + 9 ≤ (K.onRow ρ spread).1 ∧ (1024 * a.2) ^ 2 + 9 ≤ (K.onRow ρ spread).2
  least : let x := K.onRow ρ fun _ _ c v w => 1 / v + c / w; x.1 ≤ 1 / 18 ∧ x.2 ≤ 1 / 18

/-! ## The reduction -/
variable (a : ℝ × ℝ)
/-- From the fraction `f` of the MLWE secret alone, the open values and a shift of the key. It deals, and forgets the pieces that no
party of `U` holds. It draws `z` around `2¹⁰ f` plus the centre, and `z` plus `2¹⁰` times the integer secret takes the place of the hidden sum. -/
def lift (f : RealPair) : PMF ((K.Draw ρ × Pair) × Pair) := do
  let d ← K.draw ρ
  let o : K.Draw ρ := ⟨fun V => if U ⊆ V.1 then 0 else d.piece V, d.est⟩
  let y := real (∑ G with Disjoint G.1 U, (o.est G - ∑ V with Disjoint V.1 G.1, o.piece V))
  let ϱ := K.onRow ρ spread; let γ := K.onRow ρ gain
  let z ← around (√(ϱ.1 - (1024 * a.1) ^ 2), √(ϱ.2 - (1024 * a.2) ^ 2)) ((1024 : ℝ) • f + (γ.1 • y.1, γ.2 • y.2))
  pure ((o, frac (z + o.total)), int (z + o.total))
/-- The distinguisher for `mlweR`. It runs `D` once, on the open values and on the sample plus the image of the shift. -/
def rounded (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) (A : Mat) (f : RealPair) (b : Vec 6 Fq) : ℝ≥0∞ :=
  .ofReal (Pr do let r ← sample (unif Rho); let o ← sample (K.lift U a f); D o.1 (r, A) (b + image A o.2))
end Ramp
open Ramp

/-- **The hidden sum given all estimates** (Lemma 2), for one coefficient and any family in which each piece lies in `c` groups and
all groups hold equally many pieces. The pair of the bare estimates and the sum of the pieces lies within the factor
`exp(3 H ϑ(v₀/2))`, in both orders, of the bare estimates with a discrete Gaussian of variance `ϱ²` and centre `m(y)`. -/
def HiddenSum : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι] (holds : κ → ι → Prop) (c r : ℕ) (v w : ℝ),
  (∀ V, #{G | holds G V} = c) → (∀ G, #{V | holds G V} = r) → 0 < v → 0 < w →
  let H := Fintype.card ι; let M := Fintype.card κ; let ϑ := Gauss.delta √((1 / v + c / w)⁻¹ / 2)
  let joint : PMF ((κ → ℤ) × ℤ) := do
    let p ← indep fun _ : ι => gauss √v
    pure (← indep fun G => (∑ V with holds G V, p V + ·) <$> gauss √w, ∑ V, p V)
  let model : PMF ((κ → ℤ) × ℤ) := do
    let y := (← joint).1
    pure (y, ← gauss √(spread H M c v w) (gain H M c v w * ∑ G, y G))
  ϑ ≤ 1 / 10 → RatioLe (.ofReal (exp (3 * H * ϑ))) joint model ∧ RatioLe (.ofReal (exp (3 * H * ϑ))) model joint

/-- **The rows.** Each row on a ramp has numbers in the table, with one weight for each count of further signers in a group. They meet
the premises at all widths up to 7.2 and 1.475, and `ϱ²` lies between 1.00005 and 1.0007 times these widths squared. The scales
`L` are the printed ones. -/
def RampRows : Prop := (∀ ρ ∈ rows, ρ.key = .ramp → let K := rampOf ρ; let ϱ := K.onRow ρ spread
    ((ρ.N, ρ.active), K) ∈ ramps ∧ K.beta.length = K.s ∧
    (∀ a : ℝ × ℝ, 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 → K.Keeps ρ a) ∧
    ϱ.1 / (1024 * 7.2) ^ 2 ∈ Set.Icc 1.00005 1.0007 ∧ ϱ.2 / (1024 * 1.475) ^ 2 ∈ Set.Icc 1.00005 1.0007) ∧
  (rows.take 10).map scale = [6, 6, 6, 6, 12, 12, 420, 60, 420, 2520] ∧ ∀ ρ ∈ rows.take 10, ρ.key = .ramp

/-- **A key on a ramp.** Let the numbers meet the premises, and let `U` be a set of `f` parties that holds `C`. Then the design with a
dealer who deals until all parts pass is proper. Key-only forgery, given what the proof hands out, is bounded by MLWE with a
rounded secret and ML-DSA-65's SelfTargetMSIS. The distinguisher is measurable and at most 1, as `mlweR` asks. Each set of at most `f`
parties lies in such a set `U`. -/
def RampKey : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Ramp) (shape : Shape) (C : Finset (Fin ρ.N)) (a : ℝ × ℝ),
  ρ ∈ rows → K.Keeps ρ a → (#C ≤ ρ.f → ∃ U, C ⊆ U ∧ #U = ρ.f) ∧ ∀ U, C ⊆ U → #U = ρ.f →
    (tw.Fit → (∃ d ∈ (K.deal ρ shape).support, AllPass ρ d) →
      (design ρ h tw Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)).Proper C (K.handed shape U C)
        (given (K.deal ρ shape) (AllPass ρ))) ∧
    ∀ B, let shown := (K.deal ρ shape).map fun d => (K.seen U d.1, d.2); let D := K.rounded U a (accepting B)
      keyOnly shown B ≤ (1 + 2⁻¹ ^ 200) * (mlweR a.1 a.2 D + World.rom.stmsis65 (solving (shown.map (·.1)) B)) ∧
      (∀ A b, Measurable (D A · b)) ∧ ∀ A f b, D A f b ≤ 1

/-- **Forgery under a key on a ramp reduces to MLWE with a rounded secret and SelfTargetMSIS**, on the ten rows with the numbers
of the table. -/
def UnforgeableRamp : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (shape : Shape) (C U : Finset (Fin ρ.N)) (a : ℝ × ℝ)
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → tw.Fit → 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
  ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h tw Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ A : Adversary (scheme Γ) (Forgery (types Γ)), N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (K.handed shape U C) some A N L
  forgery Γ C A ≤ N.bound ρ R Z t α α' L ((1 + 2⁻¹ ^ 200) * (mlweR a.1 a.2 (K.rounded U a (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
end Pingo

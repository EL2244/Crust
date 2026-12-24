import Ogive.Proof.Plan.Forms
import Rime.Proof.Figures.Bridge
/-! # One attempt: cosets, counts, and the frame that carries a bound at each challenge to a stake -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec eps onCoset RealPair ix)
open AllLive (wt shift Filter)
open RimeCapped (coin sure)

/-! ## Cosets -/
/-- The normal density of covariance h Σ around m. -/
def bell (h V : ℕ) (m : RealPair) (y : Pair) : ℝ :=
  Rime.Lemmas.Hybrids.Nd (Rime.Lemmas.Ring.blk 6 5 √(h * (32 * V)) √(h * V)) fun i => ((ix y i : ℤ) : ℝ) - ix m i
/-- The centre - c X / 3. -/
def third (c : Challenge) (X : Pair) : RealPair := (fun e => -(scale c X.1 e : ℤ) / 3, fun e => -(scale c X.2 e : ℤ) / 3)
/-- The law of the value of an exact nonce. -/
def Row.valueLaw (ρ : Row) (A : Mat) : PMF ρ.Value := (fun y => ρ.value (image A y)) <$> ρ.exactNonce A
/-- The count n° of a padded score that is exactly normal. -/
def Row.single (ρ : Row) : PMF ℤ := rounded ρ.g ((ρ.Λ / 3 + ρ.B ^ 2 / 2) / ρ.u₁) (ρ.B / ρ.u₁)
/-- Values name the points of the grid. -/
def Points : Prop := ∀ ρ : Row, ρ.Gridded →
  (∀ v, ρ.OnGrid (ρ.point v) ∧ ρ.value (ρ.point v) = v) ∧ ∀ w, ρ.OnGrid w → ρ.point (ρ.value w) = w
/-- An exact nonce lies on the grid, and its mass is at most its density over the least mass of the grid. -/
def NonceMass : Prop := ∀ (ρ : Row) A y, 1183 ^ 2 < ρ.V → ρ.Gridded → Good A → (ρ.exactNonce A y ≠ 0 → ρ.OnGrid (image A y)) ∧
  ρ.exactNonce A y ≤ .ofReal (bell 1 ρ.V 0 y) * (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ * .ofReal (q ^ 1536 / (1 - eps))
/-- An exact nonce is a value, and then a vector on its coset. -/
def Splits : Prop := ∀ (ρ : Row) A, 0 < ρ.V → ρ.Gridded → (fun y => (ρ.value (image A y), y)) <$> ρ.exactNonce A =
  (ρ.valueLaw A).bind fun v => (v, ·) <$> onCoset A (wide 1 ρ.V 0) (ρ.point v)
/-- At a pass: the mass of a nonce times e^θ is nearly that of a uniform value and a vector on its coset around - c X / 3. -/
def Tilts : Prop := ∀ (ρ : Row) A c X y, 1183 ^ 2 < ρ.V → ρ.Gridded → Good A →
  ρ.exactNonce A y * .ofReal (exp (-(wt y (shift c X) / (96 * ρ.V) + wt (shift c X) (shift c X) / (576 * ρ.V)))) ≤
    .ofReal ec * (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ * onCoset A (wide 1 ρ.V (third c X)) (image A y) y
/-- An integer shift moves centre and coset together. -/
def Moves : Prop := ∀ A (h V : ℕ) (m : RealPair) (x : Pair) w, 0 < h → 0 < V → (· + x) <$> onCoset A (wide h V m) w =
  onCoset A (wide h V (m + (fun e => (x.1 e : ℝ), fun e => (x.2 e : ℝ)))) (w + image A x)

/-! ## Counts -/
/-- A share that passes the key check has a short shift. -/
def Shorts : Prop := ∀ (ρ : Row) X o, 0 < ρ.V → ρ.Passes X → Filter (sampleInBall o) →
  wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) / (288 * ρ.V) ≤ (1 - ρ.ζ) * ρ.B ^ 2
/-- At a miss: value and count are nearly a uniform value and an independent n°. -/
def Joints : Prop := ∀ (ρ : Row) A c X v n, 1183 ^ 2 < ρ.V → ρ.Gridded → Good A → 0 < ρ.B →
  wt (shift c X) (shift c X) / (288 * ρ.V) ≤ (1 - ρ.ζ) * ρ.B ^ 2 →
  mean (ρ.exactNonce A) (fun y => ind (ρ.value (image A y) = v) * ρ.exactCount y c X n) ≤
    .ofReal ec * (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ * ρ.single n
/-- The dither as a mean. -/
def DitherMean : Prop := ∀ (ρ : Row) (m σ : ℝ), mean (rounded ρ.g m σ) (fun n => .ofReal (ρ.ϱ ^ n)) = .ofReal (ρ.ϱ ^ m * exp ((σ * ρ.u₁) ^ 2 / 2))
/-- The weight, the mass of a miss and the rate. -/
def Weights : Prop := ∀ (ρ : Row) (h : ℕ), Antitone (ρ.weight h) ∧ Antitone (ρ.rate h) ∧ ∀ n', ρ.pass h n' + ρ.miss h n' = ρ.weight h n' ∧
  0 < ρ.pass h n' ∧ 0 ≤ ρ.miss h n' ∧ 1 ≤ ρ.weight h n' ∧ 0 < ρ.rate h n' ∧ ρ.rate h n' ≤ 1 ∧
  mean (ρ.normalCount h) (fun n => .ofReal (1 - ρ.ϱ ^ (n' + n))) = .ofReal (ρ.miss h n')
/-- Sums of copies of n°. -/
def Sums : Prop := ∀ (ρ : Row) (F : ℤ → ℝ≥0∞), ρ.normalCount 1 = ρ.single ∧
  mean (ρ.normalCount 2) F = (mean ρ.single fun a => mean ρ.single fun b => F (a + b)) ∧
  mean (ρ.normalCount 3) F = mean (ρ.normalCount 2) fun a => mean (ρ.normalCount 1) fun b => F (a + b)
/-- The chances of both verdicts of a kit, for a total in the range. -/
def Kits : Prop := ∀ (ρ : Row) (kit : PMF ℕ) (εE : ℝ) (n : ℤ), ρ.lo < ρ.G → 0 ≤ εE → (∀ k, kit k ≤ .ofReal ((1 + εE) * ρ.idealKit k)) →
  -(ρ.lo : ℤ) ≤ n → n ≤ ρ.hi → mean kit (fun E => ind (ρ.verdict E 0 (n + ρ.lo) = 1)) ≤ .ofReal ((1 + εE) * ρ.ϱ ^ n) ∧
    mean kit (fun E => ind (ρ.verdict E 0 (n + ρ.lo) ≠ 1)) ≤ .ofReal (1 + εE) * .ofReal (1 - ρ.ϱ ^ n)

/-! ## The frame -/
namespace Core
variable {ρ : Row} {M : Model ρ}
/-- What an attempt shows at a given challenge: the values, and the response if it passes. -/
abbrev Shown (ρ : Row) := (Fin 3 → ρ.Value) × Option (Vec 5 ℤ)
section
variable (Λ : Laws M) (A : Mat) (g : Table) (r : M.Rest) (s : Pair) (star t : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap) (c : Challenge)
def nonces : PMF (Fin 3 → Pair) := each 3 fun i => if i ∈ M.hidden k then Λ.nonce A else pure 0
def valuesOf (y : Fin 3 → Pair) : Fin 3 → ρ.Value := fun i => if i ∈ M.hidden k then ρ.value (image A (y i)) else 0
def realPart : PMF (Shown ρ) := do
  let y ← nonces Λ A k; let b ← Λ.verdict A r s k x c y
  pure (valuesOf A k y, if b then some ((∑ i, y i).1 + scale c s.1) else none)
def idealPart : PMF (Shown ρ) := do
  let v ← Sim.values (M.hidden k); let b ← coin (M.rate A r k x c)
  let z ← onCoset A (wide #(M.hidden k) ρ.V (M.centre r k c)) (scale c star + ∑ i ∈ M.hidden k, ρ.point (v i))
  pure (v, if b then some z.1 else none)
/-- The pick at the opened sum w. -/
def pickFrom (shift : PMF (Option (Vec 5 ℤ))) (f : Form) (w : Vec 6 Fq) : PMF (Option Pick) := do
  let u ← shift; let o ← unif (Fin 8 → Out)
  pure (u.bind fun u => pickAt (ρ := ρ) f g t (Sim.cellsAt (ρ := ρ) A w u) o)
/-- The pick on uniform values. -/
def pickLaw : PMF (Option Pick) := (Sim.values (M.hidden k)).bind fun v => pickFrom (ρ := ρ) A g t M.shift M.f (M.sum A k x off v)
end
/-- A stake at each value, relative to the law ν of values. -/
def Local (α : ℝ) (P Q : PMF (Shown ρ)) (ν : PMF (Fin 3 → ρ.Value)) (cut gain : ℝ≥0∞) : Prop :=
  ∃ w : Shown ρ → ℝ≥0∞, (∀ b, w b ≤ P b) ∧ ∀ v, P.map Prod.fst v ≤ ∑' z, w (v, z) + ν v * cut ∧
    ∑' z, w (v, z) ^ α * Q (v, z) ^ (1 - α) ≤ ν v * gain
/-- Stakes at each challenge give a stake of the attempt, in the mean over the pick. -/
def Frames : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) A g r s k x off (α : ℝ) (K : ℝ≥0∞) (cut gain : Challenge → ℝ≥0∞), 1 < α →
  RatioLe K (valuesOf A k <$> nonces Λ A k) (Sim.values (M.hidden k)) →
  (∀ c, Picked ρ M.f c → Local α (realPart Λ A r s k x c) (idealPart A r (image A s) k x c) (Sim.values (M.hidden k)) (cut c) (gain c)) →
  Stake α (realPlan Λ A g r s k x off) (idealPlan A g r (image A s) k x off)
    (mean (pickLaw A g (vector A s r) k x off) (·.elim 0 (cut ·.c))) (mean (pickLaw A g (vector A s r) k x off) (·.elim (K ^ α) (gain ·.c)))
theorem Stake.mono {β : Type} {α : ℝ} {P Q : PMF β} {c c' g g' : ℝ≥0∞} (h : Stake α P Q c g) (hc : c ≤ c') (hg : g ≤ g') : Stake α P Q c' g' :=
  let ⟨w, a, b, d⟩ := h; ⟨w, a, b.trans (add_le_add_right hc _), d.trans hg⟩
theorem picked_of {A g t shift f w p} (h : some p ∈ (pickFrom (ρ := ρ) A g t shift f w).support) : Picked ρ f p.c := by
  simp only [pickFrom, PMF.mem_support_bind_iff, bind, pure, PMF.mem_support_pure_iff] at h
  obtain ⟨u, -, o, -, e⟩ := h
  obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e.symm
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨t, _, fun j => g fun i => o j (i.castLE (by norm_num)), j, hj, by simp only [Table.at]⟩
end Core
end Ogive

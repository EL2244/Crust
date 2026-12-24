import Ogive.Proof.Plan.Attempt
import Ogive.Proof.Join
/-! # One attempt in the two forms: the steps, and their join -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec onCoset EvenTable)
open AllLive (Filter)
open AllLive.Proof (Balanced)
open Core (Stake Local Picked realPart idealPart realPlan idealPlan passes)

/-! ## Three signers -/
namespace Three
theorem Fit.wide {ρ : Row} {κ : Choice} (F : Fit ρ κ) : 1183 ^ 2 < ρ.V := by have := F.sizes.2.2.1; omega
theorem Fit.B_pos {ρ : Row} {κ : Choice} (F : Fit ρ κ) : 0 < ρ.B := by
  refine lt_of_le_of_ne (by unfold Row.B; positivity) fun e => ?_
  have := F.pad
  rw [← e] at this; nlinarith [sq_nonneg Row.D₂]
/-- One group is hidden or all are, known shares do not read the hidden piece, and hidden shares sum to it and the spare part. -/
def Shapes : Prop := ∀ (Γ : Setting) (k : Kind Γ), last k.1 ∈ hiddenSet k.1 ∧ (hiddenSet k.1 = {last k.1} ∨ hiddenSet k.1 = univ) ∧
  ∀ r s, (∀ g, ¬ Hidden k.1 g → triple (update r Γ.u 0) k.1 g = triple (update r Γ.u s) k.1 g) ∧
    ∑ g ∈ hiddenSet k.1, triple (update r Γ.u s) k.1 g = spare r k.1 + 3 • s
/-- On uniform values the sum that opens has masses of at most 1.207 times uniform ones, under any shift. -/
def Cells : Prop := ∀ (Γ : Setting) A (k : Kind Γ) x off,
  RatioLe (.ofReal 1.207) ((fun v => off + (model Γ).mix A k x v) <$> Core.Sim.values (hiddenSet k.1)) (unif Γ.ρ.Wrap)
section
variable (ρ : Row) (κ : Choice) (h : ℕ) (n' : ℤ)
/-- The chance of a cut for exact scores, and the excess of the weight where the known counts are not cut. -/
def cutAt : ℝ≥0∞ := if h = 1 ∧ n' < κ.cut then 1 else mean (ρ.normalCount h) fun n => ind ¬ (κ.low ≤ n' + n ∧ n' + n ≤ κ.high)
def excess : ℝ := if h = 1 ∧ n' < κ.cut then 0 else ρ.weight h n' ^ κ.α - 1
end
/-- Lemma 4 at a picked challenge, with one summed response. -/
def Locals : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ A r s (k : Kind Γ), Good A → Checked (update r Γ.u s) →
  RatioLe (.ofReal (ec ^ 3)) (Core.valuesOf (M := model Γ) A k <$> Core.nonces (exact Γ) A k) (Core.Sim.values (hiddenSet k.1)) ∧
  ∀ x c, Picked Γ.ρ .three c → let h := #(hiddenSet k.1); let n' := knownCount A r k.1 x c
    Local κ.α (realPart (exact Γ) A r s k x c) (idealPart (M := model Γ) A r (image A s) k x c) (Core.Sim.values (hiddenSet k.1))
      (.ofReal (ec ^ 3) * if Sound A k.1 x then cutAt Γ.ρ κ h n' else 0)
      (.ofReal (((1 + δ.kit) * ec ^ 6) ^ κ.α * (1 + if Sound A k.1 x then excess Γ.ρ κ h n' else 0)))
/-- From exact scores to the streams of the two known groups. -/
def Streams : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ A r s (k : Kind Γ) o (f : ℤ → ℝ≥0∞) (m : ℝ), Good A →
  Checked (update r Γ.u s) → #(hiddenSet k.1) = 1 → Filter (sampleInBall o) → (∀ n, f n ≤ .ofReal (2 ^ 200 * m)) →
  mean (Γ.ρ.normalCount 2) f ≤ .ofReal m →
  mean (model Γ).known (fun x => if Sound A k.1 x then f (knownCount A r k.1 x (sampleInBall o)) else 0) ≤ .ofReal (1.01 * m)
/-- Lemma 6: the stakes. -/
def Stakes : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ A g r s (k : Kind Γ), Good A → Checked (update r Γ.u s) →
  ∃ (cut : Known Γ → ℝ≥0∞) (gain : Known Γ → ℝ), (∀ x, 1 ≤ gain x) ∧ mean (model Γ).known cut ≤ .ofReal (4 / 2 ^ 200) ∧
    mean (model Γ).known (fun x => .ofReal (gain x)) ≤ .ofReal (((1 + δ.kit) * ec ^ 6) ^ κ.α * (1 + 1.21 * (1.01 * Γ.ρ.omega κ.α κ.cut))) ∧
    ∀ x off, Stake κ.α (realPlan (exact Γ) A g r s k x off) (idealPlan (M := model Γ) A g r (image A s) k x off) (cut x) (.ofReal (gain x))
/-- Lemma 7: the loop ends. -/
def Ends : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ A g r s (k : Kind Γ), Good A → Balanced g → Checked (update r Γ.u s) →
  ∃ r₀ : Known Γ → ℝ, (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
    (∀ x off u, passes (M := model Γ) A g r (image A s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ passes (M := model Γ) A g r (image A s) k x off u) ∧
    mean (model Γ).known (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ (model Γ).trials)) ≤ .ofReal (1 / 2 ^ 197)
theorem sounds_of (sh : Shapes) (w : Weights) (st : Stakes) (en : Ends) : Sounds := by
  intro Γ κ δ F N
  have e1 : 1 ≤ ec := one_le_ec
  have k0 : 0 ≤ δ.kit := N.2.1.kit.1
  have o0 : 0 ≤ Γ.ρ.omega κ.α κ.cut := le_trans (by positivity) F.weights.2.le
  have α2 := F.sizes.2.2.2
  refine ⟨⟨F.wide, F.grid⟩, ⟨_, rfl⟩, fun k => (sh Γ k).1, fun A r k x c => ?_, ⟨by linarith, by positivity, ?_, by positivity⟩,
    fun A g r s k hA _ ck => st Γ κ δ F N A g r s k hA ck, fun A g r s k hA hg ck => en Γ κ δ F N A g r s k hA hg ck⟩
  · dsimp only [model]
    split_ifs
    · exact ⟨((w _ _).2.2 _).2.2.2.2.1.le, ((w _ _).2.2 _).2.2.2.2.2.1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ e1)) (by linarith))
      (le_add_of_nonneg_right (by positivity))
end Three

/-! ## Two pairs -/
namespace Pairs
/-- The grids of the rows are laws that keep a draw often enough. -/
def Grids : Prop := ∀ x ∈ rows, x.1.Gridded
/-- The accept test, refused where its exponent passes 2^58. -/
def flag (ρ : Row) (s : Pair) (c : Challenge) (y : Pair) : PMF Bool := (fun u => ρ.accept s c y u &&
  decide (2 * Rime.cross c (Rime.scaled s) y + Rime.energy c (Rime.scaled s) + ρ.lnMZ < 2 ^ 58)) <$> unif _
/-- Exact draws with this test. -/
def cutLaws (slots : Bool) (Γ : Setting) : Core.Laws (model slots Γ) :=
  ⟨some <$> Γ.ρ.dist.exact, Γ.ρ.exactNonce, fun _ _ s _ _ c y => flag Γ.ρ s c (y 0)⟩
def Stakes : Prop := ∀ slots (Γ : Setting) K (α : ℝ), (Γ.ρ, K) ∈ rows → 2 ≤ α → ∀ A g r s k x off, Good A → EvenTable g → Γ.ρ.Checked s →
  Stake α (realPlan (cutLaws slots Γ) A g r s k x off) (idealPlan (M := model slots Γ) A g r (image A s) k x off) 0
    (.ofReal (ec ^ α * exp (loss Γ.ρ α 1)))
def Ends : Prop := ∀ slots (Γ : Setting) K, (Γ.ρ, K) ∈ rows → ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ ≤ 1 ∧ (1 - r₀ / (8 * ec)) ^ (model slots Γ).trials ≤ 1 / 2 ^ 401 ∧
  ∀ A g r star k x off u, EvenTable g → .ofReal r₀ ≤ passes (M := model slots Γ) A g r star k x off u
def Nears : Prop := ∀ slots (Γ : Setting) K δp δn, (Γ.ρ, K) ∈ rows → Γ.D.Near Γ.ρ δp δn →
  Core.Nearby (sampled slots Γ) (cutLaws slots Γ) Γ.ρ.dist.exact 1 δp δn 0
/-- The signs that the rows give. -/
def Signs : Prop := ∀ x ∈ rows, 1183 ^ 2 < x.1.V ∧ ∀ α : ℝ, 2 ≤ α → 0 ≤ loss x.1 α 1
theorem sounds_of (gr : Grids) (sg : Signs) (st : Stakes) (en : Ends) (ne : Nears) : Sounds := by
  intro slots Γ K α row α2
  have e1 : 1 ≤ ec := one_le_ec
  have G1 : 1 ≤ ec ^ α * exp (loss Γ.ρ α 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow e1 (by linarith)) (one_le_exp ((sg _ row).2 α α2))
  have M1 : 1 ≤ M Γ.ρ := one_le_exp (by positivity)
  obtain ⟨r₀, a, b, c, d⟩ := en slots Γ K row
  refine ⟨cutLaws slots Γ, ⟨⟨(sg _ row).1, gr _ row⟩, ⟨_, rfl⟩, fun _ => mem_singleton_self _, fun _ _ _ _ _ => ?_,
    ⟨by linarith, le_rfl, G1, one_div_nonneg.2 (pow_nonneg zero_le_two _)⟩, fun A g r s k hA hg ck => ?_, fun A g r s k hA hg ck => ?_⟩,
    fun δp δn => ne slots Γ K δp δn row⟩
  · exact ⟨one_div_nonneg.2 (zero_le_one.trans M1), (div_le_one (zero_lt_one.trans_le M1)).2 M1⟩
  · refine ⟨fun _ => 0, fun _ => ec ^ α * exp (loss Γ.ρ α 1), fun _ => G1, (mean_const ..).trans_le zero_le, (mean_const ..).le, fun x off => ?_⟩
    exact st slots Γ K α row α2 A g r s k x off hA hg ck.2
  · exact ⟨fun _ => r₀, fun _ => ⟨a, b⟩, fun x off u _ => d A g r _ k x off u hg, (mean_const ..).trans_le (ENNReal.ofReal_le_ofReal c)⟩
end Pairs
end Ogive

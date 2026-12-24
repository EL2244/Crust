import Graupel.Proof.Delivery.TieLaws
import Graupel.Proof.Top.RowOpening
import Graupel.Proof.Top.RowSplit
import Graupel.Statement.Delivery.Rows
open Graupel.Proof Graupel.Proof.Hops Graupel.Seed
/-! # Graupel: an experiment on the dealer's draws, and on a uniform seed with uniform rows -/
noncomputable section
namespace Graupel.Luck.Rows
open Classical Finset Function Common Graupel.Live Graupel.Seed
open Common (avg avg_bind avg_pure)
open Common.Hop (avg_const avg_map avg_le_avg bind_true)
open Graupel.Luck.Tie (avg_add avg_le avg_le_add avg_along avg_same avg_near avg_swap)
open Graupel.Luck.Ideal (lawBy lawBy_bind lawBy_call lawBy_sample lawBy_pure lazy_served calls_sample_bind)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk

abbrev Value := GeneratorSeed → Pair → Gamma → TableRows → ℝ≥0∞
/-- The mean over the key and Γ. -/
def keyed (G : Pair → Gamma → ℝ≥0∞) : ℝ≥0∞ := avg testedKey fun s => avg (roundedGamma (gammaCentre s)) (G s)
/-- Real rows under sk, and rows under ok that are real or uniform. -/
def opened (b : Bool) (f : Value) : ℝ≥0∞ := keyed fun s Γ => avg (each 5 fun _ => lockSecret) fun g =>
  avg rowsSk.secret fun sk => avg (Rows.samples rowsSk true sk (payloadSk sk s Γ)) fun r => avg rowsOk.secret fun ok =>
    avg (Rows.samples rowsOk b ok (payloadOk sk s.1 g ok)) fun r' => f (seedOf sk) s Γ (r, r')
/-- For the seed values w: rows under sk that are real or uniform, and uniform rows under ok. -/
def seeded (b : Bool) (f : Value) (w : Fin 3 → Parts) : ℝ≥0∞ := keyed fun s Γ => avg (partsOf sparseTernary) fun S =>
  avg (Rows.samples rowsSk b (S, w) (payloadSk (S, w) s Γ)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' =>
    f (seedOf (S, w)) s Γ (r, r')
/-- Uniform rows, for a seed of the law p. -/
def plain (p : PMF GeneratorSeed) (f : Value) : ℝ≥0∞ := avg p fun K => keyed fun s Γ => avg (unif TableRows) (f K s Γ)

theorem avg_samples (T : Rows) (x m) (φ : T.R × T.R → ℝ≥0∞) :
    avg (Rows.samples T true x m) φ = avg (unif T.R) fun a => avg (T.body a x m) fun b => φ (a, b) :=
  avg_along fun _ => avg_map ..
/-- The dealer draws the matrix apart from the key, Γ, sk and the rows. -/
theorem avg_table (G : Mat → Value) : avg keyGenDist (fun κ => G κ.table.A (seedOf κ.sk) κ.s κ.Γ (rowsOf κ.table)) =
    avg (unif Mat) fun A => opened true (G A) := by
  unfold keyGenDist keyGen
  rw [lazy_sample]
  refine avg_same fun ρ => ?_
  rw [lazy_sample]
  refine avg_same fun seed => ?_
  refine (congrArg (avg · _) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).trans (avg_along fun A => ?_)
  refine Eq.trans (b := avg (unif rowsSk.R) fun h => avg (unif rowsOk.R) fun h' => keyed fun s Γ =>
    avg (each 5 fun _ => lockSecret) fun g => avg rowsSk.secret fun sk => avg rowsOk.secret fun ok =>
      avg (rowsSk.body h sk (payloadSk sk s Γ)) fun b => avg (rowsOk.body h' ok (payloadOk sk s.1 g ok)) fun b' =>
        G A (seedOf sk) s Γ ((h, b), h', b')) (avg_along fun h => avg_along fun h' => ?_) ?_
  · iterate 7 (rw [lazy_sample]; refine avg_along fun _ => ?_)
    exact avg_pure ..
  · simp only [opened, keyed, avg_swap (unif rowsOk.R), avg_swap (unif rowsSk.R)]
    iterate 4 refine congrArg _ (funext fun _ => ?_)
    refine Eq.trans ?_ (avg_samples rowsSk _ _ _).symm
    exact (avg_swap ..).trans (congrArg _ (funext fun h => (avg_swap ..).trans (congrArg _ (funext fun b =>
      congrArg _ (funext fun ok => (avg_samples rowsOk _ _ fun r' => G A _ _ _ ((h, b), r')).symm)))))
theorem samples_moved (T : Rows) (b : Bool) (x : T.Sec) (m d : T.R) :
    Rows.samples T b x (m + d * T.into x) = (Rows.samples T b x m).map fun y => (y.1 + d, y.2) := by
  cases b
  · exact (Hops.unif_map_equiv ((Equiv.addRight d).prodCongr (Equiv.refl _))).symm
  · unfold Rows.samples Rows.body
    simp only [if_true, PMF.map_bind, PMF.map_comp]
    rw [← Hops.unif_map_equiv (Equiv.addRight d), PMF.bind_map]
    conv_rhs => rw [Hops.unif_map_equiv]
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun e => Prod.ext rfl ?_))
    show -((a + d) * T.into x) + e + (m + d * T.into x) = -(a * T.into x) + e + m
    ring
variable (φ : Trial)
def value : Value := fun K s Γ R => φ K s Γ R true
theorem value_le (K s Γ R) : value φ K s Γ R ≤ 1 := PMF.coe_le_one _ _
theorem chance_asked {S X : Type} [Nonempty X] (secret : PMF S) (answer : S → PMF X) {n} {D : Prog Unit (fun _ : Unit => X) Bool}
    (h : Asks D n) : (oracleGame n secret fun s _ => answer s).chance (fun _ => D) =
      (avg secret fun s => lawBy (fun _ => answer s) D true).toReal := by
  rw [Graupel.capped_chance _ _ h, Sign.asked, Hop.chance_on]
  exact congrArg _ (Eq.trans (bind_true ..) (congrArg _ (funext fun s => congrArg (· true) (lazy_served _ _ _ s _))))
theorem opening_eq (b : Bool) : (openingLwe b).chance (fun _ => toOpeningOn φ) = (opened b (value φ)).toReal := by
  have asks : Asks (toOpeningOn φ) 1 := fun _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
  refine (chance_asked _ _ asks).trans (congrArg _ ?_)
  simp only [toOpeningOn, lawBy_bind, lawBy_call, lawBy_sample, bind_true, opened, keyed, avg_swap openingRows.secret]
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun ok => Eq.symm ((congrArg (avg · _) ((samples_moved rowsOk b ok _ _).trans
    (congrArg (PMF.map _) (arrange_samples b ok _).symm))).trans ((avg_map ..).trans (avg_map ..))))
theorem circular_eq (b : Bool) : (circular b).chance (fun _ => toCircularOn φ) = (avg summed (seeded b (value φ))).toReal := by
  have asks : Asks (toCircularOn φ) 1 := fun _ _ _ _ _ _ => ⟨le_rfl, fun _ _ _ _ _ => trivial⟩
  refine (chance_asked _ _ asks).trans (congrArg _ ?_)
  simp only [toCircularOn, lawBy_bind, lawBy_call, lawBy_sample, bind_true]
  refine Eq.trans ?_ (avg_along (p := seedRest) fun v => avg_map narrow (joined v) (seeded b (value φ))).symm
  simp only [comp_def, seeded, keyed, avg_swap narrow]
  simp only [avg_swap seedRest testedKey, avg_swap seedRest (roundedGamma _), avg_swap (partsOf sparseTernary) testedKey,
    avg_swap (partsOf sparseTernary) (roundedGamma _), avg_swap (partsOf sparseTernary) seedRest]
  refine congrArg _ (funext fun s => congrArg _ (funext fun Γ => congrArg _ (funext fun v => congrArg _ (funext fun S => ?_))))
  refine Eq.symm (Eq.trans (b := avg narrow fun e => avg (Rows.samples rowsSk b (S, joined v e) (payloadSk (S, joined v e) s Γ))
    fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => value φ (seedOf (0, v)) s Γ (r, r')) ?_ ?_)
  · exact congrArg _ (funext fun e => congrArg _ (funext fun r => congrArg _ (funext fun r' =>
      congrArg (value φ · s Γ (r, r')) (key_joined S v e))))
  · exact (avg_bind ..).symm.trans ((congrArg (avg · _) (rows_split b S v s Γ)).trans (avg_map ..))
theorem avg_secret (F : rowsSk.Sec → ℝ≥0∞) :
    avg rowsSk.secret F = avg (partsOf sparseTernary) fun S => avg Seed.dealt fun w => F (S, w) :=
  avg_along fun _ => avg_along fun _ => avg_pure ..
variable (f : Value)
theorem opened_false : opened false f = avg Seed.dealt (seeded true f) := by
  refine Eq.trans (b := keyed fun s Γ => avg (partsOf sparseTernary) fun S => avg Seed.dealt fun w =>
    avg (Rows.samples rowsSk true (S, w) (payloadSk (S, w) s Γ)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' =>
      f (seedOf (S, w)) s Γ (r, r')) ?_ ?_
  · refine congrArg keyed (funext fun s => funext fun Γ => ?_)
    refine Eq.trans (congrArg _ (funext fun g => ?_)) (avg_const (each 5 fun _ => lockSecret) _)
    refine Eq.trans ?_ (avg_secret fun sk => avg (Rows.samples rowsSk true sk (payloadSk sk s Γ)) fun r =>
      avg (unif (rowsOk.R × rowsOk.R)) fun r' => f (seedOf sk) s Γ (r, r'))
    exact congrArg _ (funext fun sk => congrArg _ (funext fun r => avg_const rowsOk.secret
      (avg (unif (rowsOk.R × rowsOk.R)) fun r' => f (seedOf sk) s Γ (r, r'))))
  · unfold seeded keyed
    simp only [avg_swap Seed.dealt]
theorem seeded_false : avg Seed.dealt (seeded false f) = plain (rowsSk.secret.map seedOf) f := by
  rw [plain, avg_map, avg_secret, avg_swap]
  refine congrArg _ (funext fun w => ?_)
  unfold seeded keyed
  simp only [comp_def, avg_swap (partsOf sparseTernary) testedKey, avg_swap (partsOf sparseTernary) (roundedGamma _)]
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  exact (Sign.Table.avg_prod ..).symm
variable {f} (le : ∀ K s Γ R, f K s Γ R ≤ 1)
include le
theorem seeded_le (b w) : seeded b f w ≤ 1 :=
  avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => le ..
theorem ratio_near {p p' : PMF (Fin 3 → Parts)} (h : RatioLe (.ofReal (1 + 1 / 2 ^ 126)) p p') (b : Bool) :
    (avg p (seeded b f)).toReal ≤ (avg p' (seeded b f)).toReal + 1 / 2 ^ 126 := by
  have one : avg p' (seeded b f) ≤ 1 := avg_le _ (seeded_le le b)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top one))
    (show avg p (seeded b f) ≤ .ofReal (1 + 1 / 2 ^ 126) * avg p' (seeded b f) from mean_law_le h _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have u := ENNReal.toReal_le_of_le_ofReal zero_le_one (one.trans_eq ENNReal.ofReal_one.symm)
  nlinarith [show (0 : ℝ) ≤ 1 / 2 ^ 126 by positivity]
theorem plain_near {p p' : PMF GeneratorSeed} {ε : ℝ} (pos : 0 ≤ ε)
    (h : ∀ s : Set GeneratorSeed, p.toOuterMeasure s ≤ p'.toOuterMeasure s + .ofReal ε) :
    |(plain p f).toReal - (plain p' f).toReal| ≤ ε := by
  have inner (K) : (keyed fun s Γ => avg (unif TableRows) (f K s Γ)) ≤ 1 :=
    avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => le ..
  have fin (r) : plain r f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le _ inner)
  have back (s : Set GeneratorSeed) : p'.toOuterMeasure s ≤ p.toOuterMeasure s + .ofReal ε := by
    have := avg_near h (φ := fun K => if K ∈ s then 1 else 0) fun K => by split_ifs <;> simp
    rwa [Tie.avg_event, Tie.avg_event] at this
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin p, ENNReal.ofReal_ne_top⟩) (avg_near h inner)
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin p', ENNReal.ofReal_ne_top⟩) (avg_near back inner)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos] at a b
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 b, sub_le_iff_le_add'.2 a⟩
omit le
theorem onDealt_eq : onDealt φ = (opened true (value φ)).toReal :=
  congrArg _ ((bind_true ..).trans ((avg_table fun _ => value φ).trans (avg_const ..)))
theorem onUniform_eq : onUniform φ = (plain (unif GeneratorSeed) (value φ)).toReal := by
  refine congrArg _ (Eq.trans (b := keyed fun s Γ => avg (unif GeneratorSeed) fun K => avg (unif TableRows) (value φ K s Γ)) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun s => (bind_true ..).trans (congrArg _ (funext fun Γ =>
      (bind_true ..).trans (congrArg _ (funext fun K => bind_true ..))))))
  · unfold plain keyed
    simp only [avg_swap (unif GeneratorSeed) testedKey, avg_swap (unif GeneratorSeed) (roundedGamma _)]
theorem chain {o d s s' p u x y : ℝ} (a : d ≤ s + y) (a' : s ≤ d + y) (b : p ≤ s' + y) (b' : s' ≤ p + y) (c : |p - u| ≤ x) :
    |o - u| ≤ |o - d| + |s - s'| + (2 * y + x) := by
  have := abs_le.1 c
  have := abs_le.1 (le_refl |o - d|)
  have := abs_le.1 (le_refl |s - s'|)
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- The hop, with its small terms. -/
theorem hop : |onDealt φ - onUniform φ| ≤ advTable φ + (2 * (1 / 2 ^ 126) + 2 ^ (-1480 : ℝ)) := by
  have le := value_le φ
  have b := ratio_near le ratio.1 false
  have b' := ratio_near le ratio.2 false
  rw [onDealt_eq, onUniform_eq, advTable, advantage, advantage, opening_eq, opening_eq, circular_eq, circular_eq, opened_false]
  rw [seeded_false] at b b'
  exact chain (ratio_near le ratio.1 true) (ratio_near le ratio.2 true) b b'
    (plain_near le (by positivity) fun s => Rows.near_held (· ∈ s))
theorem tiny : (2 : ℝ) ^ (-1480 : ℝ) ≤ 1 / 2 ^ 126 :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-1480 : ℝ) ≤ -((126 : ℕ) : ℝ) by norm_num)).trans_eq (by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
theorem tableHop : TableHop := fun φ => (hop φ).trans (by
  have e : (2 : ℝ) ^ (-124 : ℝ) = 1 / 2 ^ 124 := by
    rw [show (-124 : ℝ) = -((124 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have := tiny
  rw [e]
  generalize (2 : ℝ) ^ (-1480 : ℝ) = x at this ⊢
  linarith)
end Graupel.Luck.Rows

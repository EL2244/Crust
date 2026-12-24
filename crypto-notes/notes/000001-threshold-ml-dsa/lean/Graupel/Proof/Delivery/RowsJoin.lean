import Graupel.Proof.Delivery.Join
import Graupel.Proof.Delivery.Keeps
import Graupel.Proof.Delivery.Passing
import Graupel.Proof.Delivery.QuietTop
import Graupel.Proof.Delivery.RowsHop
import Graupel.Proof.Delivery.TieCloseAll
import Graupel.Proof.Delivery.TieFresh
import Graupel.Proof.Delivery.TieRun
import Graupel.Proof.Delivery.TieSpread
import Graupel.Proof.Delivery.Uniform
open Graupel.Luck.Tie
/-! # Graupel: the bound on delivery for a test on the rows -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Common Graupel.Live Graupel.Control
/-- The evaluator passes each block whose rows and streams meet Q. -/
def Tests (E : Evaluator) (Q : TableRows → Streams → Prop) : Prop := ∀ T α, Q (rowsOf T) α → E.passes (E.eval T α)
/-- The bound with the chance that the batch meets Q on uniform rows as the factor. -/
def SignsOnRows (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := Honestly fun E F T N C t I msg =>
  ∀ ε Q a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → Tests E Q →
    0.965 * ((rate - loss t.signers a.position) * onUniform (batchTrial Q t) - ε - 2 ^ (-35 : ℝ) -
      advTable (attemptTrial Q t a)) - advPrf F T N C t I msg a - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F T N C t I msg
end Graupel.Luck
namespace Graupel.Luck.Rows
open Classical Finset Function Common Graupel.Live Graupel.Control
open Common (avg avg_pure)
open Common.Hop (avg_const avg_map avg_le_avg bind_true)
open Graupel.Luck.Tie
open Graupel.Luck.Ideal (lawBy lawBy_bind lawBy_sample asks_toGenerator)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {Q : TableRows → Streams → Prop} {t : Task} {a : Attempt}

variable (E) in
theorem value_attempt (K s Γ R) : value (attemptTrial Q t a) K s Γ R =
    avg (unif Mat) fun A => clear (tester E (Q R)) t a anyTable K s Γ A := by
  unfold value attemptTrial clear
  iterate 6 refine (bind_true ..).trans (congrArg _ (funext fun _ => ?_))
  exact pure_decide Iff.rfl
/-- On the dealer's draws, the experiment is at most the event in the clear with the evaluator's own test. -/
theorem dealt_le (tests : Tests E Q) : opened true (value (attemptTrial Q t a)) ≤
    avg keyGenDist fun κ => clear E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A := by
  refine le_of_eq_of_le (b := avg keyGenDist fun κ => clear (tester E (Q (rowsOf κ.table))) t a anyTable (seedOf κ.sk) κ.s κ.Γ
    κ.table.A) ?_ (avg_le_avg fun κ _ => (clear_tester κ.table ..).trans_eq ?_)
  · rw [avg_table fun A K s Γ R => clear (tester E (Q R)) t a anyTable K s Γ A]
    simp only [opened, keyed, value_attempt E, avg_swap (unif Mat)]
  · refine (congrArg _ (Eq.trans (congrArg _ (funext fun α => if_neg fun ⟨k, _, yes, no⟩ => no (tests _ _ yes)))
      (avg_const ..))).trans (add_zero _)

/-- A program in the generator's games that draws uniform rows, and runs toGeneratorOn with the test Q on these rows. -/
def toGeneratorRows (Q : TableRows → Streams → Prop) (t : Task) (a : Attempt) :
    Prog Unit (fun _ : Unit => Streams × PlainBlock) Bool := sample (unif TableRows) >>= fun R => toGeneratorOn (Q R) t a
/-- The answer of the generator's games for the seed K. -/
def answer (b : Bool) (K : GeneratorSeed) : PMF (Streams × PlainBlock) := (unif Streams).bind fun α =>
  (if b then pure (generate K α) else (unif Residues).map fun φ j t π => stepMaps π (φ j t π)).map (α, ·)
def gen (b : Bool) (P : Streams → Prop) (t : Task) (a : Attempt) : ℝ≥0∞ :=
  avg (unif GeneratorSeed) fun K => lawBy (fun _ => answer b K) (toGeneratorOn P t a) true
theorem gen_ne {b P} : gen b P t a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le _ fun _ => PMF.coe_le_one _ _)
variable (E) in
theorem gen_on (b P) : (generator b).chance (fun _ => toGenerator (E := tester E P) t a) = (gen b P t a).toReal :=
  chance_asked _ (answer b) (asks_toGenerator t a)
theorem gen_rows (E : Evaluator) (b) : (generator b).chance (fun _ => toGeneratorRows Q t a) =
    (avg (unif TableRows) fun R => gen b (Q R) t a).toReal := by
  have asks : Asks (toGeneratorRows Q t a) (2 ^ 64) := fun R _ => asks_toGenerator (E := tester E (Q R)) t a
  refine (chance_asked _ (answer b) asks).trans (congrArg _ (Eq.trans (congrArg _ (funext fun K => ?_)) (avg_swap ..)))
  simp only [toGeneratorRows, lawBy_bind, lawBy_sample, bind_true]
theorem uniform_attempt (E : Evaluator) : onUniform (attemptTrial Q t a) = (generator true).chance fun _ => toGeneratorRows Q t a := by
  rw [onUniform_eq, gen_rows E]
  refine congrArg _ (Eq.symm (Eq.trans (congrArg _ (funext fun R => (ENNReal.toReal_eq_toReal_iff' gen_ne
    (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ =>
      clear_le_one ..))).1 ((gen_on E true (Q R)).symm.trans (genReal_eq (E := tester E (Q R)) t a)))) ?_))
  unfold plain keyed
  simp only [avg_swap (unif Mat), avg_swap (unif GeneratorSeed) testedKey,
    avg_swap (unif GeneratorSeed) (roundedGamma _), avg_swap (unif TableRows) testedKey, avg_swap (unif TableRows) (roundedGamma _),
    avg_swap (unif TableRows) (unif GeneratorSeed)]
  iterate 4 refine congrArg _ (funext fun _ => ?_)
  exact (value_attempt E ..).symm
/-- The chance that uniform streams meet Q on the rows R. -/
def share (Q : TableRows → Streams → Prop) (R : TableRows) : ℝ≥0∞ := (unif Streams).toOuterMeasure {α | Q R α}
theorem share_ne (R) : share Q R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one ..)
theorem value_batch (K s Γ R) : value (batchTrial Q t) K s Γ R = share Q R ^ (t.extra.val + 1) := by
  have count : #{k : Fin 8 | k.val ≤ t.extra.val} = t.extra.val + 1 :=
    (show ∀ e : Fin 8, #{k : Fin 8 | k.val ≤ e.val} = e.val + 1 by decide) t.extra
  let c (k : Fin 8) (α : Streams) : ℝ≥0∞ := if k.val ≤ t.extra.val then (if Q R α then 1 else 0) else 1
  refine Eq.trans (b := avg (unif (Fin 8 → Streams)) fun α => ∏ k, c k (α k)) ?_ ((Proof.Figures.avg_prod c).trans ?_)
  · refine (bind_true ..).trans (congrArg _ (funext fun α => (@pure_decide _ _ _ (propDecidable _) Iff.rfl).trans ?_))
    split_ifs with all
    · refine (prod_eq_one fun k _ => ?_).symm
      by_cases le : k.val ≤ t.extra.val
      exacts [(if_pos le).trans (if_pos (all k le)), if_neg le]
    · obtain ⟨k, no⟩ := not_forall.1 all
      exact (prod_eq_zero (f := fun k => c k (α k)) (mem_univ k) ((if_pos (Classical.not_imp.1 no).1).trans (if_neg (Classical.not_imp.1 no).2))).symm
  · rw [← count, ← prod_const, prod_filter]
    refine prod_congr rfl fun k _ => ?_
    by_cases le : k.val ≤ t.extra.val
    · simp only [c, if_pos le]; exact avg_event ..
    · simp only [c, if_neg le]; exact avg_const ..
theorem uniform_batch : onUniform (batchTrial Q t) = (avg (unif TableRows) fun R => share Q R ^ (t.extra.val + 1)).toReal := by
  rw [onUniform_eq]
  have e : value (batchTrial Q t) = fun _ _ _ R => share Q R ^ (t.extra.val + 1) := by
    funext K s Γ R; exact value_batch K s Γ R
  simp only [e, plain, keyed, avg_const]

theorem avg_scale {β : Type} (p : PMF β) (c : ℝ≥0∞) (φ : β → ℝ≥0∞) : avg p (fun b => c * φ b) = c * avg p φ := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem ideal_rows (E : Evaluator) {n rate loss} (ideal : IdealLess n rate loss) (ne : t.signers.Nonempty) (few : #t.signers ≤ n) (has : t.Has a) :
    (rate - loss t.signers a.position) * onUniform (batchTrial Q t) ≤ (generator false).chance fun _ => toGeneratorRows Q t a := by
  rw [gen_rows E, uniform_batch]
  rcases le_total (rate - loss t.signers a.position) 0 with neg | pos
  · exact (mul_nonpos_of_nonpos_of_nonneg neg ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le _ fun _ => avg_le _ fun _ => PMF.coe_le_one _ _))
    (le_of_eq_of_le (b := avg (unif TableRows) fun R => .ofReal (rate - loss t.signers a.position) *
      share Q R ^ (t.extra.val + 1)) ?_ (avg_le_avg fun R _ => ?_))
  · exact (avg_scale ..).symm
  · have one := ideal (tester E (Q R)) t (share Q R).toReal a ne few has
      ⟨ENNReal.toReal_nonneg, fun _ _ _ => Iff.rfl, fun _ => (ENNReal.ofReal_toReal (share_ne R)).le⟩
    rw [genIdeal, gen_on E] at one
    refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (share_ne R))) gen_ne).1 ?_
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos, ENNReal.toReal_pow]
theorem signsOnRows_of {n rate rate' loss} (ideal : IdealLess n rate loss) (le : rate' ≤ rate) : SignsOnRows n rate' loss := by
  intro E F T N C t I msg few many good any has ε Q a most small mem pos correct alike tests
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have k := Keep.keeps E F T N C t I msg few many good any has a most mem
  have s := Quiet.soundX E F T N C t I msg few many good any has a most card mem
  have d := delivers E F T N C t I msg few many good any has ε most pos correct alike
  have e₁ : rfLuck F T N C t I msg a - advPrf F T N C t I msg a ≤ _ := below_of_abs (le_refl (advPrf F T N C t I msg a))
  have id := ideal_rows E (Q := Q) ideal (card_pos.1 (by omega)) small (has a mem)
  have e₂ : _ ≤ (generator true).chance fun _ => toGeneratorRows Q t a :=
    below_of_abs ((Uniform.oneBlockDrawn _ (unif TableRows) Q t a).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (-3100 : ℝ) ≤ -1480 by norm_num)).trans tiny))
  have table := (abs_le.1 (hop (attemptTrial Q t a))).1
  have all := (dealt_le (t := t) (a := a) tests).trans ((table_le_drawn (F := F) spread Close.close correct (by omega) many most
    (fun j m => (good j m).1) (has a mem)).trans (add_le_add_left (add_le_add_left (add_le_add_left
      (fresh E F T N t msg a) _) _) _))
  have last := Tie.runs E F T N C t I msg few many good any has a most mem
  generalize hx : lazy Tie.laws (shortRun F T N t msg a) (fun _ => none) true = x at all last
  have fin : x ≠ ⊤ := hx ▸ PMF.apply_ne_top _ _
  have real := ENNReal.toReal_mono (by finiteness) all
  rw [← onDealt_eq, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_ofReal pos] at real
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at real
  have less : (1 : ℝ) / 2 ^ 370 ≤ 1 / 2 ^ 39 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have tin := tiny
  have r : (rate' - loss t.signers a.position) * onUniform (batchTrial Q t) ≤
      (rate - loss t.signers a.position) * onUniform (batchTrial Q t) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right le _) ENNReal.toReal_nonneg
  have two : (2 : ℝ) ^ (-35 : ℝ) = 1 / 2 ^ 35 := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have chain : (rate' - loss t.signers a.position) * onUniform (batchTrial Q t) - ε - 1 / 2 ^ 35 -
      advTable (attemptTrial Q t a) ≤ rfPlain F T N C t I msg a - 0 := by
    rw [uniform_attempt E] at table
    generalize (1 : ℝ) / 2 ^ 370 = y at real less
    generalize (2 : ℝ) ^ (-1480 : ℝ) = z at table tin
    have id' : _ ≤ (generator false).chance fun _ => toGeneratorRows Q t a := id
    have e₃ : ((generator false).chance fun _ => toGeneratorRows Q t a) - 1 / 2 ^ 126 ≤ _ := e₂
    linarith
  have scaled := (mul_le_mul_of_nonneg_left chain (show (0 : ℝ) ≤ 1 - 0.035 by norm_num)).trans s
  rw [two, show (0.965 : ℝ) = 1 - 0.035 by norm_num]
  exact (sub_le_sub_right ((sub_le_sub_right scaled _).trans (e₁.trans k)) _).trans d
end Graupel.Luck.Rows

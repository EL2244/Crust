import Graupel.Proof.Delivery.Splits
import Graupel.Proof.Delivery.UniformRank
import Graupel.Proof.Top.RowSeed
import Graupel.Statement.Delivery.OneBlock
open Common.Hop Graupel.Proof Graupel.Proof.Figures Moulin.Base
/-! # Graupel: the reduction to the generator has a negligible advantage -/
set_option exponentiation.threshold 7000
set_option synthInstance.maxSize 1024
noncomputable section
namespace Graupel.Luck.Uniform
open Classical Finset Function Common Graupel.Live Graupel.Luck.Ideal
open Common (mean)
open scoped ENNReal BigOperators
variable {P : Streams → Prop} {t : Task} {a : Attempt}

abbrev Asker := Prog Unit (fun _ : Unit => Streams × PlainBlock) Bool
def plain (φ : Residues) : PlainBlock := fun j t π => stepMaps π (φ j t π)
/-- The answer of the generator's game for the seed K. -/
def answer (real : Bool) (K : GeneratorSeed) : PMF (Streams × PlainBlock) := (unif Streams).bind fun α =>
  (if real then pure (generate K α) else (unif Residues).map fun φ j t π => stepMaps π (φ j t π)).map (α, ·)
def worth (real : Bool) (D : Asker) : ℝ≥0∞ := mean (unif GeneratorSeed) fun K => lawBy (fun _ => answer real K) D true
theorem chance_eq (real : Bool) {D : Asker} (h : Asks D (2 ^ 64)) :
    (generator real).chance (fun _ => D) = (worth real D).toReal := by
  unfold generator
  rw [Graupel.capped_chance _ _ h, Sign.asked, chance_on]
  exact congrArg _ ((bind_true ..).trans (congrArg _ (funext fun K => congrArg (· true)
    (lazy_served (fun e : Empty => e.elim) (fun K _ => answer real K) D K _))))
theorem asks_on : Asks (toGeneratorOn P t a) (2 ^ 64) := by
  refine Law.calls_mono (n := 8 * 1 + 0) ?_ (by norm_num)
  unfold toGeneratorOn
  refine Quantum.calls_bind_add (Quantum.calls_each fun _ => ⟨by simp, fun _ => trivial⟩) fun blocks => ?_
  iterate 7 refine calls_sample_bind _ _ fun _ => ?_
  trivial
/-- The streams of the batch meet the test. -/
def meets (P : Streams → Prop) (t : Task) (α : Fin 8 → Streams) : ℝ≥0∞ :=
  if ∀ k : Fin 8, k.val ≤ t.extra.val → P (α k) then 1 else 0
theorem lawBy_on (ans : PMF (Streams × PlainBlock)) : lawBy (fun _ => ans) (toGeneratorOn P t a) true =
    mean (each 8 fun _ => ans) fun bl => meets P t (fun k => (bl k).1) * goodRest t a (bl (home a)).2 := by
  rw [← mean_point']
  simp only [toGeneratorOn, lawBy_bind, lawBy_each, lawBy_call, lawBy_sample, lawBy_pure, mean_bind'', mean_pure'']
  refine mean_congr' _ fun bl _ => ?_
  by_cases hA : ∀ k : Fin 8, k.val ≤ t.extra.val → P (bl k).1
  · simp only [meets, if_true, one_mul, decide_eq_true_eq, goodRest, home, eq_true hA, true_and]
    congr!
  · simp only [meets, if_false, zero_mul, eq_false hA, false_and, decide_false, Bool.false_eq_true, mean_const']
theorem worth_real : worth true (toGeneratorOn P t a) = mean (unif GeneratorSeed) fun K =>
    mean (unif (Fin 8 → Streams)) fun α => meets P t α * goodRest t a (plain (residues K (α (home a)))) := by
  unfold worth
  refine congrArg (mean (unif GeneratorSeed)) (funext fun K => ?_)
  have blocks : (each 8 fun _ => answer true K) = (unif (Fin 8 → Streams)).map fun α k => (α k, generate K (α k)) := by
    have := Weights.each_push (fun _ : Fin 8 => unif Streams) fun α => (α, generate K α)
    rw [Weights.each_unif] at this
    exact (congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))).trans this
  rw [lawBy_on, blocks, mean_map'']
  rfl
theorem worth_ideal : worth false (toGeneratorOn P t a) =
    mean (unif (Fin 8 → Streams)) (meets P t) * mean (unif Residues) fun φ => goodRest t a (plain φ) := by
  have blocks (K) : (each 8 fun _ => answer false K) = (unif (Fin 8 → Streams)).bind fun α =>
      ((unif (Fin 8 → Residues)).map fun φ k => plain (φ k)).map fun b k => (α k, b k) := by
    have := Seed.each_zip (n := 8) (unif Streams) ((unif Residues).map plain) Prod.mk
    rwa [Weights.each_push, Weights.each_unif, Weights.each_unif] at this
  have coord : (mean (unif (Fin 8 → Residues)) fun φ => goodRest t a (plain (φ (home a)))) =
      mean (unif Residues) fun φ => goodRest t a (plain φ) := avg_coord (home a) fun φ => goodRest t a (plain φ)
  simp only [worth, lawBy_on, blocks, mean_const', mean_bind'', mean_map'', mean_mul', coord]
  rw [mul_comm, ← mean_mul']
  exact mean_congr' _ fun _ _ => mul_comm ..
theorem mean_le {X : Type} (p : PMF X) {φ : X → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, φ x ≤ c) : mean p φ ≤ c :=
  (avg_mono h).trans_eq (mean_const' p c)
theorem meets_le (α) : meets P t α ≤ 1 := by unfold meets; split_ifs <;> simp
theorem goodRest_le (b) : goodRest t a b ≤ 1 := by
  unfold goodRest
  iterate 7 refine mean_le _ fun _ => ?_
  split_ifs <;> simp
theorem fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
theorem real_le {x : ℝ≥0∞} (h : x ≤ 1) : x.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
theorem figure : (256 * 769 ^ 120 / 769 ^ 768 : ℝ) ≤ (2 ^ (-3100 : ℝ)) ^ 2 := by
  have : (256 * 769 ^ 120 * (2 ^ 3100) ^ 2 : ℕ) ≤ 769 ^ 768 := by decide +kernel
  rw [show (-3100 : ℝ) = -((3100 : ℕ) : ℝ) by norm_num only, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast this
theorem near : |(worth true (toGeneratorOn P t a)).toReal - (worth false (toGeneratorOn P t a)).toReal| ≤ 2 ^ (-3100 : ℝ) := by
  have key := product_near (A := Fin 8 → Streams) (fun (K : GeneratorSeed) α => residues K (α (home a))) Tied
    (fun κ free => expect_onto_pair ((both κ).comp (Pi.evalAddMonoidHom (fun _ : Fin 8 => Streams) (home a)))
      ((both_onto free).comp (surjective_eval (β := fun _ : Fin 8 => Streams) (home a))))
    (P := fun α => (meets P t α).toReal) (fun α => (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (real_le (meets_le α)))
    (f := fun φ => (goodRest t a (plain φ)).toReal) (fun _ => ENNReal.toReal_nonneg) fun _ => real_le (goodRest_le _)
  have both_le (α b) : meets P t α * goodRest t a b ≤ 1 := mul_le_one' (meets_le α) (goodRest_le b)
  rw [worth_real, worth_ideal, ENNReal.toReal_mul]
  refine le_of_eq_of_le (congrArg _ (congrArg₂ (· - ·) ((toReal_avg fun K => fin (mean_le _ fun _ => both_le ..)).trans
    (expect_congr rfl fun K _ => (toReal_avg fun _ => fin (both_le ..)).trans (expect_congr rfl fun _ _ => ENNReal.toReal_mul)))
    (congrArg₂ (· * ·) (toReal_avg fun α => fin (meets_le α)) (toReal_avg fun _ => fin (goodRest_le _)))))
    (abs_le_of_sq_le_sq ((key.trans tied_le).trans figure) (by positivity))
theorem worth_le (real : Bool) (D : Asker) : worth real D ≤ 1 := mean_le _ fun _ => PMF.coe_le_one ..
theorem le_add_of_abs {x y : ℝ≥0∞} {d : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (h : x.toReal - y.toReal ≤ d) : x ≤ y + .ofReal d := by
  rw [← ENNReal.ofReal_toReal (fin hx), ← ENNReal.ofReal_toReal (fin hy)]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
theorem oneBlock : OneBlock := fun P t a => by
  rw [advGeneratorOn, advantage, chance_eq _ asks_on, chance_eq _ asks_on]
  exact near
theorem oneBlockDrawn : OneBlockDrawn := fun X ρ Q t a => by
  have asks : Asks (sample ρ >>= fun x => toGeneratorOn (Q x) t a) (2 ^ 64) := calls_sample_bind _ _ fun _ => asks_on
  have split (real : Bool) : worth real (sample ρ >>= fun x => toGeneratorOn (Q x) t a) =
      mean ρ fun x => worth real (toGeneratorOn (Q x) t a) := by
    simp only [worth, lawBy_bind, lawBy_sample, PMF.bind_apply, mean, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm.trans (tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..)
  have one (b b' : Bool) (h : ∀ x, (worth b (toGeneratorOn (Q x) t a)).toReal - (worth b' (toGeneratorOn (Q x) t a)).toReal ≤
      2 ^ (-3100 : ℝ)) : (worth b (sample ρ >>= fun x => toGeneratorOn (Q x) t a)).toReal -
        (worth b' (sample ρ >>= fun x => toGeneratorOn (Q x) t a)).toReal ≤ 2 ^ (-3100 : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin (worth_le b' (sample ρ >>= fun x => toGeneratorOn (Q x) t a)),
      ENNReal.ofReal_ne_top⟩) (show worth b (sample ρ >>= fun x => toGeneratorOn (Q x) t a) ≤ _ + .ofReal (2 ^ (-3100 : ℝ)) by
        rw [split, split, ← mean_const' ρ (.ofReal _)]
        exact (avg_mono fun x => le_add_of_abs (worth_le ..) (worth_le ..) (h x)).trans_eq (avg_add ..))
    rw [ENNReal.toReal_add (fin (worth_le ..)) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  rw [advantage, chance_eq _ asks, chance_eq _ asks, abs_sub_le_iff]
  exact ⟨one true false fun _ => (abs_sub_le_iff.1 near).1, one false true fun _ => (abs_sub_le_iff.1 near).2⟩
end Graupel.Luck.Uniform

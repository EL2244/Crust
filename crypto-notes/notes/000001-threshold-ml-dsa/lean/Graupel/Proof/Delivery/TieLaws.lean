import Graupel.Proof.Delivery.Share
import Graupel.Proof.Delivery.SplitsLaw
import Graupel.Proof.Delivery.TiePads
open Graupel.Proof
/-! # Graupel: the laws of the dealer's draws, of the seed and of the generator's real game -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Graupel.Live
open Common (avg avg_bind avg_pure)
open Common.Hop (avg_const avg_map avg_le_avg bind_true)
open Graupel.Luck.Ideal (lawBy lawBy_bind lawBy_each lawBy_call lawBy_sample lawBy_pure lazy_served asks_toGenerator)
open scoped ENNReal
variable {α : Type} {E : Evaluator}

theorem avg_add (p : PMF α) (φ ψ : α → ℝ≥0∞) : avg p (fun a => φ a + ψ a) = avg p φ + avg p ψ := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_le (p : PMF α) {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, φ a ≤ c) : avg p φ ≤ c :=
  (avg_le_avg fun a _ => h a).trans_eq (avg_const ..)
theorem avg_le_add {p : PMF α} {φ ψ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ ψ a + c) : avg p φ ≤ avg p ψ + c :=
  (avg_le_avg h).trans_eq ((avg_add ..).trans (by rw [avg_const]))
theorem avg_along {β : Type} {p : PMF α} {f : α → PMF β} {φ : β → ℝ≥0∞} {ψ : α → ℝ≥0∞} (h : ∀ a, avg (f a) φ = ψ a) :
    avg (p.bind f) φ = avg p ψ := (avg_bind ..).trans (tsum_congr fun a => congrArg _ (h a))
theorem avg_same {β : Type} {p : PMF α} {f : α → PMF β} {φ : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, avg (f a) φ = c) :
    avg (p.bind f) φ = c := (avg_along h).trans (avg_const ..)
theorem pure_decide {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} (h : P ↔ P') :
    PMF.pure (decide P) true = if P' then 1 else 0 := by
  by_cases u : P' <;> simp [h, u]
theorem avg_event (p : PMF α) (P : α → Prop) {_ : DecidablePred P} :
    avg p (fun a => if P a then 1 else 0) = p.toOuterMeasure {a | P a} := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun a => by by_cases h : P a <;> simp [Set.indicator, h]
/-- A bound on all events from one side bounds the means of functions below 1 from the other. -/
theorem avg_near {p p' : PMF α} {ε : ℝ≥0∞} (h : ∀ s : Set α, p.toOuterMeasure s ≤ p'.toOuterMeasure s + ε) {φ : α → ℝ≥0∞}
    (le : ∀ a, φ a ≤ 1) : avg p' φ ≤ avg p φ + ε := by
  let B := {a | p a < p' a}
  have fin (r : PMF α) (s) : r.toOuterMeasure s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one r s)
  have more : p'.toOuterMeasure B ≤ p.toOuterMeasure B + ε := by
    have := h Bᶜ
    rw [outer_compl, outer_compl, tsub_le_iff_right, add_right_comm] at this
    refine ENNReal.le_of_add_le_add_left (a := 1 - p'.toOuterMeasure B) (ENNReal.sub_ne_top ENNReal.one_ne_top) ?_
    rw [tsub_add_cancel_of_le (outer_le_one p' B), ← add_assoc]
    exact this
  have gap : ∑' a, B.indicator (fun a => p' a - p a) a + p.toOuterMeasure B = p'.toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases m : a ∈ B
    · simp only [Set.indicator_of_mem m]; exact tsub_add_cancel_of_le (le_of_lt m)
    · simp only [Set.indicator_of_notMem m, add_zero]
  rw [← gap, add_comm (p.toOuterMeasure B)] at more
  refine le_trans ?_ (add_le_add_right (ENNReal.le_of_add_le_add_right (fin p B) more) _)
  rw [avg, avg, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases m : a ∈ B
  · rw [Set.indicator_of_mem m]
    calc p' a * φ a = p a * φ a + (p' a - p a) * φ a := by rw [← add_mul, add_tsub_cancel_of_le (le_of_lt m)]
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (le a)) _
  · exact (mul_le_mul_left (not_lt.1 m) _).trans le_self_add

/-- The dealer's seed is within 2 ^ (-1480) of uniform. -/
theorem seed_near {φ : GeneratorSeed → ℝ≥0∞} (le : ∀ K, φ K ≤ 1) :
    avg (unif GeneratorSeed) φ ≤ avg rowsSk.secret (fun sk => φ (seedOf sk)) + .ofReal (2 ^ (-1480 : ℝ)) :=
  (avg_near (fun s => Rows.near_held (· ∈ s)) le).trans_eq (congrArg (· + _) (avg_map ..))
/-- The dealer draws the matrix, the key, Γ and sk independently, but for Γ, which follows the key. -/
theorem avg_keys (G : Mat → Pair → Gamma → rowsSk.Sec → ℝ≥0∞) : avg keyGenDist (fun κ => G κ.table.A κ.s κ.Γ κ.sk) =
    avg (unif Mat) fun A => avg testedKey fun s => avg (roundedGamma (gammaCentre s)) fun Γ => avg rowsSk.secret (G A s Γ) := by
  unfold keyGenDist keyGen
  rw [lazy_sample]
  refine avg_same fun ρ => ?_
  rw [lazy_sample]
  refine avg_same fun seed => ?_
  refine (congrArg (avg · _) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).trans ?_
  refine avg_along fun A => avg_same fun h => avg_same fun h' => ?_
  rw [lazy_sample]
  refine avg_along fun s => ?_
  rw [lazy_sample]
  refine avg_along fun Γ => ?_
  rw [lazy_sample]
  refine avg_same fun g => ?_
  rw [lazy_sample]
  refine avg_along fun sk => ?_
  iterate 3 (rw [lazy_sample]; refine avg_same fun _ => ?_)
  exact avg_pure ..

variable (E) in
/-- The event of the reduction to the generator, for the table, the seed, the key, Γ and the matrix. -/
def clear (t : Task) (a : Attempt) (table : Table) (K : GeneratorSeed) (s : Pair) (Γ : Gamma) (A : Mat) : ℝ≥0∞ :=
  avg (unif (Fin 8 → Streams)) fun α => avg (unif (Party → Use.Coins .wideNoise)) fun u =>
  avg (unif (Party → Use.Coins .narrowNoise)) fun u' => avg (unif (Party → Vec 6 Fq)) fun P => avg challengeDraw fun pick =>
    if Good E t a table K s Γ A α (sharesClear t.signers (nonce (generate K (α ⟨a.val / 7, by omega⟩)) a.position) u u') P pick
    then 1 else 0
theorem clear_le_one (t a table K s Γ A) : clear E t a table K s Γ A ≤ 1 :=
  avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => avg_le _ fun _ => by split_ifs <;> simp
theorem genReal_eq (t : Task) (a : Attempt) : genReal E t a = (avg (unif Mat) fun A => avg testedKey fun s =>
    avg (roundedGamma (gammaCentre s)) fun Γ => avg (unif GeneratorSeed) fun K => clear E t a anyTable K s Γ A).toReal := by
  unfold genReal generator
  rw [Graupel.capped_chance _ _ (asks_toGenerator t a), Sign.asked, Hop.chance_on]
  simp only [if_true]
  refine congrArg _ ?_
  have blocks (K : GeneratorSeed) : (each 8 fun _ => (unif Streams).bind fun α => (pure (generate K α) : PMF _).map (α, ·)) =
      (unif (Fin 8 → Streams)).map fun α k => (α k, generate K (α k)) := by
    have := Weights.each_push (fun _ : Fin 8 => unif Streams) fun α => (α, generate K α)
    rw [Weights.each_unif] at this
    exact (congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))).trans this
  have one (K : GeneratorSeed) : lawBy (fun _ : Unit => (unif Streams).bind fun α => (pure (generate K α) : PMF _).map (α, ·))
      (toGenerator (E := E) t a) true = avg (unif Mat) fun A => avg testedKey fun s =>
        avg (roundedGamma (gammaCentre s)) fun Γ => clear E t a anyTable K s Γ A := by
    simp only [toGenerator, lawBy_bind, lawBy_each, lawBy_call, lawBy_sample, lawBy_pure, blocks, bind_true, avg_map, comp_def, clear]
    rw [avg_swap (unif Mat)]
    simp only [avg_swap (unif Mat) (roundedGamma _), avg_swap (unif (Fin 8 → Streams))]
    refine congrArg _ (funext fun s => congrArg _ (funext fun Γ => congrArg _ (funext fun A => ?_)))
    simp only [avg_swap challengeDraw (unif (Party → Use.Coins .wideNoise)),
      avg_swap challengeDraw (unif (Party → Use.Coins .narrowNoise)), avg_swap challengeDraw (unif (Party → Vec 6 Fq))]
    iterate 5 refine congrArg _ (funext fun _ => ?_)
    exact pure_decide Iff.rfl
  refine Eq.trans (bind_true ..) (Eq.trans (congrArg _ (funext fun K => (congrArg (· true) (lazy_served _ _ _ K _)).trans (one K))) ?_)
  rw [avg_swap]
  refine congrArg _ (funext fun A => ?_)
  rw [avg_swap]
  exact congrArg _ (funext fun s => avg_swap ..)
end Graupel.Luck.Tie

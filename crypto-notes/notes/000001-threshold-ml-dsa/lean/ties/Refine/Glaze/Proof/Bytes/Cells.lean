import Refine.Glaze.Proof.Bytes.Base
import Refine.Glaze.Proof.Game.Laws.Core
import Refine.Glaze.Proof.Carried.Top.Mean
/-! # A cell from the events that fix a value -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open scoped ENNReal
variable {Y : Setup}

instance : IsProbabilityMeasure streams := by unfold streams; infer_instance
theorem measurable_prefix (z : Y.Point) (x) : MeasurableSet {h | prefixes z h = x} := by
  unfold prefixes
  generalize spots z = l
  induction l generalizing x with
  | nil => exact MeasurableSet.const ([] = x)
  | cons y l ih =>
    cases x with
    | nil => simp
    | cons a x =>
      simp only [List.map_cons, List.cons.injEq, Set.setOf_and]
      refine MeasurableSet.inter ?_ (ih x)
      have : Measurable fun h : Spot → Flow => string Y.L (h y) 0 :=
        Measurable.of_eval fun m => (measurable_pi_apply (0 + m.val)).comp (measurable_pi_apply y)
      exact this (MeasurableSet.of_discrete (s := {a}))

/-- The event Exact fixes a value up to its rest r, whose mass is B. -/
theorem Cell.of (z : Y.Point) (bias : biased z = Streams.oracles Y.N z) {ρ : Type} (r : Streams.Hashes₅ Y.N z → ρ) (B : ρ → ℝ≥0∞)
    (near : ∀ h h' v, (∀ y ∈ spots z, h y = h' y) → Exact h z v → Exact h' z v) (meas : ∀ v, MeasurableSet {h | Exact h z v})
    (one : ∀ h v v', Exact h z v → Exact h z v' → r v = r v' → v = v') (all : ∀ᵐ h ∂streams, ∀ w, ∃ v, Exact h z v ∧ r v = r w)
    (mass : ∀ v, Streams.oracles Y.N z v = streams {h | Exact h z v} * B (r v))
    (gives : ∀ h v, Exact h z v → ∀ (X : Outer) n, Gives (X.over h) n z v)
    (own : ∀ h (g : Y.Tables), Point.Argues z → (anyOf fun v => Exact h z v ∧ r v = r (g z)).getD (g z) = reread h g z) : Nonempty (Cell z) := by
  let rd (h : Spot → Flow) (w) := if c : ∃ v, Exact h z v ∧ r v = r w then c.choose else w
  have hit {h w} (c : ∃ v, Exact h z v ∧ r v = r w) (v) : rd h w = v ↔ Exact h z v ∧ r v = r w := by
    simp only [rd, dif_pos c]
    exact ⟨fun e => e ▸ c.choose_spec, fun e => one h _ _ c.choose_spec.1 e.1 (c.choose_spec.2.trans e.2.symm)⟩
  have good (w) : MeasurableSet {h | ∃ v, Exact h z v ∧ r v = r w} := by
    rw [Set.setOf_exists]
    exact .iUnion fun v => (meas v).inter (.const _)
  have same (w v) (F : Set (Spot → Flow)) : streams ({h | rd h w = v} ∩ F) = if r v = r w then streams ({h | Exact h z v} ∩ F) else 0 := by
    have : ({h | rd h w = v} ∩ F : Set _) =ᵐ[streams] ({h | Exact h z v ∧ r v = r w} ∩ F : Set _) :=
      all.mono fun h c => propext (and_congr_left' (hit (c w) v))
    rw [measure_congr this]
    split <;> simp [*]
  have fibre (v) : ∑' w, (if r v = r w then streams {h | Exact h z w} else 0) = 1 := by
    have e (w) : (if r v = r w then streams {h | Exact h z w} else 0) = streams {h | Exact h z w ∧ r w = r v} := by
      split
      · simp [*]
      · rename_i c; simp [Ne.symm c]
    simp only [e]
    rw [← measure_iUnion (f := fun w => {h | Exact h z w ∧ r w = r v})
      (fun a b n => Set.disjoint_left.2 fun h x y => n (one h _ _ x.1 y.1 (x.2.trans y.2.symm)))
      fun w => (meas w).inter (.const _), ← Set.setOf_exists, prob_compl_eq_zero_iff (good v) |>.1]
    exact all.mono fun h c => c v
  have null : ∀ᵐ h ∂streams, ∀ v, Exact h z v → streams {h | Exact h z v} ≠ 0 := ae_all_iff.2 fun v => by
    by_cases c : streams {h | Exact h z v} = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 c).mono fun h a b => (a b).elim
    · exact .of_forall fun _ _ => c
  refine ⟨⟨rd, fun h h' w e => ?_, fun w v => ?_, (all.and null).mono fun h ⟨c, n⟩ w hw => ?_, fun h g c => ?_, fun v x => ?_⟩⟩
  · have : (fun v => Exact h z v ∧ r v = r w) = fun v => Exact h' z v ∧ r v = r w := funext fun v =>
      propext (and_congr_left' ⟨near h h' v e, near h' h v fun y hy => (e y hy).symm⟩)
    simp only [rd, this]
  · have : {h | rd h w = v} = {h | Exact h z v ∧ r v = r w} ∪ ({h | ∃ v, Exact h z v ∧ r v = r w}ᶜ ∩ {_h | w = v}) := by
      ext h
      by_cases c : ∃ v, Exact h z v ∧ r v = r w
      · simp only [Set.mem_setOf_eq, hit c, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, c, not_true, false_and, or_false]
      · simp only [Set.mem_setOf_eq, rd, dif_neg c, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, c, not_false_iff, true_and]
        exact (or_iff_right fun e => c ⟨v, e⟩).symm
    rw [this]
    exact ((meas v).inter (.const _)).union ((good w).compl.inter (.const _))
  · obtain ⟨a, b⟩ := (hit (c w) _).1 rfl
    refine ⟨?_, gives h _ a⟩
    rw [PMF.mem_support_iff, mass] at hw ⊢
    exact mul_ne_zero (n _ a) (b ▸ right_ne_zero_of_mul hw)
  · rw [← own h g c, anyOf]
    simp only [rd]
    split <;> rfl
  · have l (w) : Streams.oracles Y.N z w * streams {h | rd h w = v ∧ prefixes z h = x} =
        (if r v = r w then streams {h | Exact h z w} else 0) * (B (r v) * streams ({h | Exact h z v} ∩ {h | prefixes z h = x})) := by
      rw [Set.setOf_and, same, mass]
      split
      · rename_i c; rw [c, mul_assoc]
      · simp
    simp only [l]
    rw [ENNReal.tsum_mul_right, fibre, one_mul, bias, mass]
    by_cases c : streams {h | Exact h z v} = 0
    · rw [measure_mono_null Set.inter_subset_left c, c]; simp
    have sum : HasSum (fun x => streams ({h | Exact h z v} ∩ {h | prefixes z h = x}) / streams {h | Exact h z v}) 1 := by
      refine ENNReal.summable.hasSum_iff.2 ?_
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← measure_iUnion (f := fun x => {h | Exact h z v} ∩ {h | prefixes z h = x}) (fun a b n => Set.disjoint_left.2 fun h p q => n (p.2.symm.trans q.2))
        fun x => (meas v).inter (measurable_prefix z x), ← Set.inter_iUnion, ← Set.setOf_exists]
      simp [ENNReal.mul_inv_cancel c (measure_ne_top _ _)]
    have : behind z v x = streams ({h | Exact h z v} ∩ {h | prefixes z h = x}) / streams {h | Exact h z v} := by
      unfold behind
      exact congrFun (congrArg Subtype.val (dif_pos sum)) x
    rw [this, mul_comm (streams _) (B _), mul_assoc, ENNReal.mul_div_cancel c (measure_ne_top _ _)]

end Refine.Glaze.Play

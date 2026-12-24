import Graupel.Flat.Proof.Fit.Rare
import Graupel.Flat.Tamper.Proof.Draws
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.Delivery.Share
/-! # Flat Graupel after a choice and a change: keys that are not sound after some change are rare -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Two.Actual
open Graupel.Proof.Two.Up.Held (error)
open Graupel.Tamper (Change Short ShortBy exact_short)
open scoped ENNReal
set_option maxRecDepth 100000
namespace Ranging

/-- The dealer's draws that the bounds on phases read besides the errors: the key passes the test, and the lock secrets
and the opening key are in the support of their laws, with light lock secrets. -/
def Good (κ : Keys) : Prop := Two.Actual.Drawn κ.below ∧ ∀ k, ∑ i, κ.g k i ^ 2 ≤ 729
theorem good_put {κ : Keys} (h : Good κ) (d : Change) (y : Values) : Good (d.moved (put κ y)) := h
/-- The centred coefficients of a lock row with a short error are short. -/
theorem locks_short {x : rowsOk.R} {r} (h : ShortBy LockRing.element (x.2.2.2 r)) :
    ∑ i, Two.Rows.locks x r i ^ 2 ≤ 42200 ^ 2 := by
  obtain ⟨v, hv, e⟩ := h
  refine le_trans (sum_le_sum fun k _ => ?_) hv
  have w : ((invFun LockRing.element (x.2.2.2 r) k : ℤ) : ZMod lockModulus) = v k :=
    (Two.Rows.cut8_iff _ _).1 ((invFun_eq ⟨v, e.symm⟩).trans e) k
  exact Int.natAbs_le_iff_sq_le.1 (ZMod.natAbs_min_of_le_div_two lockModulus _ _ ((ZMod.coe_valMinAbs _).trans w)
    (ZMod.natAbs_valMinAbs_le ((invFun LockRing.element (x.2.2.2 r) k : ℤ) : ZMod lockModulus)))
/-- Keys with short errors are sound where the evaluator is right. -/
theorem sound {E : Evaluator} {κ : Keys} (h : Good κ) (short : Short κ) (right : E.Right κ) : Sound E κ :=
  ⟨right, fun i β => exact_short (H := (E.build i β).host) (t := 0) (n := 0) (bad := ∅) (κ := κ.below) h.1 short.2.2.2.1 h.2
    (fun r => locks_short (short.2.2.2.2.2 r)) (right.base i β).promises (right.base i β).products⟩
theorem few : keyGenDist.toOuterMeasure {κ | ¬ Good κ} ≤ .ofReal (2 ^ (-195 : ℝ)) := by
  have none {α : Type} (p : PMF α) : Reshare.Range.chance p (fun _ => False) = 0 := by simp [Reshare.Range.chance]
  have := keys_le (E := engine) (B := fun κ => ¬ (Two.Actual.Drawn κ ∧ ∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729)) (B' := fun _ => False)
    (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun _ => False) fun κ d b => .inr (.inl fun l => b ⟨d, l⟩)
  rw [none, none, zero_add, add_zero, ← keyGenLaw_below, Weights.chance_map] at this
  exact this.trans lanes_long
variable {E : Evaluator}
/-- Some change passes the test on keys that are not sound. -/
def Bad (E : Evaluator) (κ : Keys) : Prop := ∃ d : Change, Short (d.moved κ) ∧ ¬ Sound E (d.moved κ)
theorem bad_right {κ : Keys} (g : Good κ) (b : Bad E κ) : ∃ d : Change, Short (d.moved κ) ∧ ¬ E.Right (d.moved κ) :=
  let ⟨d, s, n⟩ := b; ⟨d, s, fun r => n (sound (good_put (y := (((κ.table.bodiesSk, κ.table.bodiesOk)), κ.Γ, κ.sk.2)) g d) s r)⟩
theorem chance_union {p : PMF Keys} {A B : Set Keys} {a b : ℝ≥0∞} (h : p.toOuterMeasure A ≤ a) (h' : p.toOuterMeasure B ≤ b) (S : Set Keys)
    (sub : S ⊆ A ∪ B) : p.toOuterMeasure S ≤ a + b :=
  (MeasureTheory.measure_mono sub).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add h h'))
end Ranging
open Ranging
theorem ranged_holds : Ranged := fun E ε pos => by
  have total : ENNReal.ofReal ε + .ofReal (2 ^ (-195 : ℝ)) ≤ .ofReal (ε + 2 ^ (-193 : ℝ)) := by
    rw [← ENNReal.ofReal_add pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_le_rpow_of_exponent_le one_le_two (show (-195 : ℝ) ≤ -193 by norm_num)])
  refine ⟨fun right => ?_, fun right => ?_⟩
  · refine le_trans (le_of_eq ?_) ((chance_union right few {κ | Bad E κ} fun κ b => ?_).trans total)
    · refine Eq.trans ?_ (congrArg (fun p : PMF Keys => p.toOuterMeasure {κ | Bad E κ}) dealt_law)
      rw [PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun κ => congrArg (keyGenDist κ * ·) ?_
      show (⨆ c : Unit, _) = _
      rw [iSup_unique, PMF.toOuterMeasure_map_apply]
      rfl
    · by_cases g : Good κ
      exacts [.inl (bad_right g b), .inr g]
  · let S := {κ | ∃ y : Values, ∑ k, (y.2.1 k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ Short (put κ y) ∧ ¬ E.Right (put κ y)}
    let U := {κ | ¬ Good κ}
    have ind (A : Set Keys) : avg keyGenDist (A.indicator 1) = keyGenDist.toOuterMeasure A := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun κ => by by_cases h : κ ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
    refine le_trans (Common.Hop.avg_le_avg (F' := fun κ => S.indicator 1 κ + U.indicator 1 κ) fun κ _ => iSup_le fun c => ?_) ?_
    · by_cases g : Good κ
      swap; · exact (Graupel.Luck.outer_le_one ..).trans (le_add_left (by simp [U, Set.indicator_of_mem (show κ ∈ U from g)]))
      by_cases s : κ ∈ S
      · exact (Graupel.Luck.outer_le_one ..).trans (le_add_right (by simp [Set.indicator_of_mem s]))
      refine le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 ?_) zero_le
      rw [Set.disjoint_left]
      intro y m ⟨d, short, n⟩
      obtain ⟨Γ, near, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨w, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨b', -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      refine s ⟨((b + d.sk, b' + d.ok), Γ + d.gamma.1, w + d.seed), ?_, short, fun r => n (sound g short r)⟩
      exact_mod_cast IdealKeygen.moved_near near d.gamma
    · rw [Graupel.Proof.Hops.Tool.Hyb.avg_add, ind, ind]
      exact (add_le_add right few).trans total
end Graupel.Flat.Tamper

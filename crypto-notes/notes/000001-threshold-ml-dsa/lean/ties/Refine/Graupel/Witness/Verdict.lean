import Refine.Graupel.Witness.Won
import Graupel.Witness.Release.Rates
/-! # Paths at one table, and keys with a given verdict of the rejection test -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Common Common.Threshold _root_.Graupel Finset Function
theorem holds_of {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P} (h : Control.Sure g p P) :
    ∀ a ∈ (Common.fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b hb => (PMF.mem_support_pure_iff _ _).1 hb ▸ h
  | draw q k ih =>
    intro b hb
    rw [Common.Threshold.Witness.fixed_draw, PMF.mem_support_bind_iff] at hb
    obtain ⟨c, hc, hb⟩ := hb
    exact ih c (h c hc) b hb
  | ask z k ih => exact ih _ h
theorem strict {p : PMF (Prop × Prop)} (le : ∀ x ∈ p.support, x.1 → x.2) {x} (m : x ∈ p.support) (no : ¬ x.1) (yes : x.2) :
    (mean p fun x => ind x.1).toReal < (mean p fun x => ind x.2).toReal := by
  have top (f : Prop × Prop → Prop) : (mean p fun x => ind (f x)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind_le_one ..)
  refine ENNReal.toReal_strict_mono (top _) (ENNReal.tsum_lt_tsum (i := x) (top _) (fun a => ?_) ?_)
  · by_cases u : a ∈ p.support
    · exact mul_le_mul_right (ind_mono (le a u)) _
    · simp [(p.apply_eq_zero_iff a).2 u]
  · show p x * ind x.1 < p x * ind x.2
    rw [ind_neg no, ind_pos yes, mul_zero, mul_one]; exact pos_iff_ne_zero.2 m
theorem sure_of_not_may {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P} (h : ¬ Control.May g p P) :
    Control.Sure g p fun a => ¬ P a := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b fun u => h ⟨b, m, u⟩
  | ask z k ih => exact ih _ h
theorem mem_of_may {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {a} (h : Control.May g p (· = a)) :
    a ∈ (Common.fixed g p).support := by
  induction p with
  | ret b => exact (PMF.mem_support_pure_iff ..).2 (Eq.symm h)
  | draw q k ih =>
    rw [show Common.fixed g (.draw q k) = q.bind fun b => Common.fixed g (k b) from Common.Threshold.Witness.fixed_draw .., PMF.mem_support_bind_iff]
    exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
set_option exponentiation.threshold 4000 in
/-- The dealer may draw a key for which the evaluator is right and the rejection test gives the verdict b on some block. -/
theorem some_verdict {E : Evaluator} (right : E.Correct (2 ^ (-990 : ℝ))) (b : Bool) : ∃ g κ α o, Control.May g keyGen (· = κ) ∧ E.Right κ ∧
    GoodChallenge (sampleInBall o) ∧ let x := rejectionTest (generate (seedOf κ.sk) α) 0 (sampleInBall o) κ.s κ.Γ; x.2 (rangeOf x.1) = b := by
  by_contra no
  have none : ∀ κ ∈ keyGenDist.support, E.Right κ → ∀ α, Control.meets κ.s κ.Γ 0 b (residues (seedOf κ.sk) α) = 0 := fun κ m =>
    Control.law_sure (P := fun κ => E.Right κ → ∀ α, Control.meets κ.s κ.Γ 0 b (residues (seedOf κ.sk) α) = 0) Oracle.dist
      (fun g => (sure_of_not_may (P := fun κ => E.Right κ ∧ ∃ α o, GoodChallenge (sampleInBall o) ∧
          let x := rejectionTest (generate (seedOf κ.sk) α) 0 (sampleInBall o) κ.s κ.Γ; x.2 (rangeOf x.1) = b) fun u =>
          let ⟨κ, ⟨r, α, o, v⟩, m⟩ := u.exists; no ⟨g, κ, α, o, m, r, v⟩).mono fun κ u r α => ENNReal.tsum_eq_zero.2 fun c => by
        refine mul_eq_zero_of_right _ (if_neg ?_)
        rintro ⟨j, first, v⟩
        have good := Live.firstGood_good first
        obtain ⟨o, e⟩ := good.1
        exact u ⟨r, α, o, e ▸ good, e ▸ v⟩) κ (Out.law_random Oracle.dist keyGen ▸ m)
  have low := (Control.meets_dealt 0 b).trans (add_le_add_left (le_trans (b := keyGenDist.toOuterMeasure {κ | ¬ E.Right κ}) (by
    rw [PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun κ => ?_
    by_cases m : κ ∈ keyGenDist.support
    swap; · simp [(keyGenDist.apply_eq_zero_iff κ).2 m]
    by_cases r : E.Right κ
    · simp [none κ m r, avg]
    · rw [Set.indicator_of_mem (show κ ∈ {κ | ¬ E.Right κ} from r)]
      exact mul_le_of_le_one_right' ((ENNReal.tsum_le_tsum fun α => mul_le_of_le_one_right' (Control.meets_le ..)).trans_eq (PMF.tsum_coe _))) right) _)
  have real := ENNReal.toReal_mono (by finiteness) low
  have rate : 0.43 ≤ Control.rateOf b := by unfold Control.rateOf; split_ifs <;> norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_ofReal (by positivity)] at real
  have small {e : ℝ} (h : e ≤ -10) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 10 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by rw [Real.rpow_neg zero_le_two]; norm_num)
  have := small (e := -990) (by norm_num); have := small (e := -1480) (by norm_num); have := small (e := -3100) (by norm_num)
  have := mul_le_mul rate Builds.Value.found_ge (by norm_num) (by linarith)
  generalize (2 : ℝ) ^ (-990 : ℝ) = x at *
  generalize (2 : ℝ) ^ (-1480 : ℝ) = y at *
  generalize (2 : ℝ) ^ (-3100 : ℝ) = z at *
  norm_num at *
  linarith
end Refine.Graupel.Witness

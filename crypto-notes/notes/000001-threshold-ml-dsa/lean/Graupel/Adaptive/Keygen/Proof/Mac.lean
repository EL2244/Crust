import Graupel.Adaptive.Keygen.Proof.Unread
import Graupel.Keygen.Whole.Proof.Mac
/-! # The game with one party: the MAC check passes on a false row with chance one in the size of the field -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Unread
open Graupel.Keygen.Whole (Names View Coin Lead Others Point handed rowGap)
open Graupel.Keygen.Whole.Late (late_seen)
open Graupel.Keygen.Whole.Mac (RowKeys check_whole check_add rare mean_keyed inv_card)
open scoped ENNReal
namespace Mac
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} (L : Lead) (ω : Fin 4 → Coin) (R : Others)
variable (N h) in
/-- The view v has a false row, and its check passes for the keys c and the named shares n. -/
def Passed (c : RowKeys) (n : Option Names) (v : View) : Prop := (rowGap L ω R v ≠ 0 ∨ v.coin ≠ ω) ∧
  v.check (L.whole ω (Keygen.Whole.Mac.keyed R c)) =
    -(v.check (handed N (others N h) (n.getD 0) 0 h) + (v.commits h + ∑ j with j.val < N ∧ j ≠ h, v.commits j))
theorem passed_rare (n : Option Names) (v : View) :
    mean (unif RowKeys) (fun c => ind (Passed N h L ω R c n v)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  by_cases a : rowGap L ω R v ≠ 0 ∨ v.coin ≠ ω
  · refine (mean_ind_mono _ fun c _ e => (check_whole L ω R c v).symm.trans e.2).trans (rare (a.imp_right fun ne => ?_) _).le
    by_contra all
    refine ne (funext fun k => funext fun r => ?_)
    by_contra e
    exact all ⟨k, r, fun z => e (Moulin.coords.symm.injective (sub_eq_zero.1 z)).symm⟩
  · simp only [Passed, a, false_and, ind_false, mean_const, zero_le]
theorem run_le (H : Orders) (fit : Fit T N h) {c : Count} (B : (solo T N h F c).Adversary) (t : Answers) (y : Party → Point) :
    (mean (unif RowKeys) fun k => mean (outcome T N h F c B t L ω (Keygen.Whole.Mac.keyed R k) y)
      fun r => ind (FalseRow L ω (Keygen.Whole.Mac.keyed R k) r.2)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  simp only [fun k => mean_outcome B t L ω (Keygen.Whole.Mac.keyed R k) y fun s => ind (FalseRow L ω (Keygen.Whole.Mac.keyed R k) s),
    show ∀ k, (Keygen.Whole.Mac.keyed R k).keys = R.keys from fun _ => rfl,
    show ∀ k, (Keygen.Whole.Mac.keyed R k).streams = R.streams from fun _ => rfl]
  refine late_seen (h := fun k => served T N h F (L.whole ω (Keygen.Whole.Mac.keyed R k)) R.keys) (o := fun _ => false)
    (Inv := fun k => Good T N h F (L.whole ω (Keygen.Whole.Mac.keyed R k))) (Op := fun u => Sent 31 u.1) (π := id)
    (Φ := fun _ _ => (Fintype.card Moulin.F : ℝ≥0∞)⁻¹)
    (Ψ := fun k _ u => ind (Passed N h L ω R k u.1.1 (u.1.2.1.at 31))) (fun k => good_step H fit) ?_ ?_ ?_ ?_ ?_
    (Prog.Calls.none (B ()) 0).law (fun k => good_start H fit ..) Bool.noConfusion
  · intro x u hu op k k'
    exact served_seen x u (agree fit (round_lt (hu k) (by omega) op).ne id rfl fun _ _ _ => rfl)
  · exact fun _ _ _ _ _ _ => (mean_const ..).le
  · exact fun _ u _ => passed_rare L ω R _ _
  · intro k p _ u _ hu op
    refine mean_le _ fun r hr => ind_mono fun e => ?_
    obtain ⟨good, later⟩ := later_run H fit p hu r hr
    obtain ⟨names, view, -⟩ := later_fixed later hu op
    have check := (good.order.changed e.1).2
    have last : r.2.1.2.1.view = r.2.1.2.1.at 31 := view_last (last_of_changed good e.1)
    refine (names ▸ view ▸ last ▸ ⟨e.2, ?_⟩ : Passed N h L ω R k u.1.1 (u.1.2.1.at 31))
    rw [eq_neg_iff_add_eq_zero, ← add_assoc, ← check_add, ← handed_eq fit]
    exact check
  · intro a _ u hu op
    refine mean_le _ fun k _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_last H fit (hu k) (last_of_changed (hu k) e.1) (by omega) le_rfl
end Mac

theorem macCheck (H : Orders) : MacCheck := fun T N h E F c B fit => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => mean_le _ fun ω _ => ?_
  rw [mean_keyed, ← inv_card]
  exact mean_le _ fun R _ => Mac.run_le _ ω R H fit B _ _
end Graupel.Adaptive.Keygen

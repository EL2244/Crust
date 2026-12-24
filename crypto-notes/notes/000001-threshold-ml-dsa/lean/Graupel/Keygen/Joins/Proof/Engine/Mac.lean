import Graupel.Keygen.Joins.Proof.Engine.Unread
import Graupel.Keygen.Whole.Proof.Mac
/-! # Key generation before any later game: the MAC check passes on a false row with chance one in the size of the field -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs
open Classical Finset Function Common _root_.Graupel.Keygen.Joins Late Unread Mac
open Checks (P')
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α}
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others)
theorem mac_run (H : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) (t : Answers) (lift : Party → RQ) :
    (mean (unif RowKeys) fun c => mean (outcome T N C loads F A t L ω (Mac.keyed R c) lift)
      fun r => ind (FalseRow N C L ω (Mac.keyed R c) r.2)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  simp only [fun c => mean_outcome (lift := lift) A t L ω (Mac.keyed R c) fun s => ind (FalseRow N C L ω (Mac.keyed R c) s),
    show ∀ c, L.start N C (Mac.keyed R c) = L.start N C R from fun _ => rfl]
  refine late_seen (h := fun c => served T N C loads F (L.whole ω (Mac.keyed R c)) lift) (o := fun _ => false)
    (Inv := fun c => Good T N C loads (L.whole ω (Mac.keyed R c))) (Op := fun u => Sent N C 31 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun _ _ => (Fintype.card Moulin.F : ℝ≥0∞)⁻¹)
    (Ψ := fun c _ y => ind (Passed L ω R N C c y.1.1 (y.1.2.at N C 31))) (fun c => good_step H fit) ?_ ?_ ?_ ?_ ?_
    (Prog.Calls.none (A ()) 0).law (fun c => good_start H fit L R t) (not_sent_start fit L R 31)
  · exact fun x u _ _ c c' => served_seen x u fun i _ ne _ j v => holding_share _ _ j v ne rfl fun _ _ => rfl
  · exact fun _ _ _ _ _ _ => (mean_const ..).le
  · exact fun _ u _ => passed_rare L ω R _ _
  · intro c p _ u _ hu op
    refine mean_le _ fun r hr => ind_mono fun e => ?_
    obtain ⟨good, later⟩ := later_run H fit p hu r hr
    obtain ⟨names, view⟩ := later.fixed fit hu op
    have check := (settled H fit good e.1).check
    refine (names ▸ view ▸ ⟨e.2, ?_⟩ : Passed L ω R N C c u.1.1 (u.1.2.1.at N C 31))
    rw [eq_neg_iff_add_eq_zero, ← add_assoc, ← check_handed fit]
    exact check
  · intro a _ u hu op
    refine mean_le _ fun c _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_settled (settled H fit (hu c) e.1) (by omega) le_rfl
theorem macCheck (H : Orders) : MacCheck := fun T N C loads D α F A fit => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => mean_le _ fun ω _ => ?_
  rw [Mac.mean_keyed, ← Mac.inv_card]
  exact mean_le _ fun R _ => mac_run _ ω R H fit A _ _
end Graupel.Keygen.Whole.Joins.Runs

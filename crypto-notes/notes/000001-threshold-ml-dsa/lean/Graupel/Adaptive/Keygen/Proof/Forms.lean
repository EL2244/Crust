import Graupel.Adaptive.Keygen.Proof.Unread
import Graupel.Keygen.Whole.Proof.Forms
import Graupel.Keygen.Whole.Proof.Items
/-! # The game with one party: false forms cancel under the weights of the last coin with small chance -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Unread
open Graupel.Keygen.Whole (Names Coin Lead Others Point Stream)
open Graupel.Keygen.Whole.Late (late_seen)
open Graupel.Keygen.Whole.Items (one one_eq mean_redraw)
open Graupel.Keygen.Whole.Forms (rare gap_congr)
open scoped ENNReal
namespace Forms
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} (L : Lead) (ω : Fin 4 → Coin) (R : Others)
  (H : Orders) (fit : Fit T N h)
include H fit
/-- After the message of h in round 29, the weights on the last coin are fresh unless they have been read. -/
theorem opened_le {α : Type} (p : Prog _ _ α) (u : Stage T N F × Answers) (hu : Good T N h F (L.whole ω R) u) (op : Sent 29 u.1) :
    mean (lawWith (served T N h F (L.whole ω R) R.keys) p u)
      (fun r => ind (FalseForm L ω R (r.2.1.2.1.holding N h r.2.1.1 (L.whole ω R)))) ≤
      ind (u.2 (.inr (.forms (ω 3))) ≠ none) + (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  refine fresh p u _ (fun s => FalseForm L ω R (s.2.1.holding N h s.1 (L.whole ω R))) fun new => ?_
  refine le_trans (mean_mono _ fun a _ => mean_le _ fun r hr => ind_mono fun e => ?_)
    (rare (Keygen.Whole.gap L ω R (u.1.2.1.at 29)))
  have start := good_put hu new a
  obtain ⟨good, later⟩ := later_run H fit p start r hr
  obtain ⟨changed, coin, row, false⟩ := e
  have S := settled H fit good (last_of_changed good changed)
  obtain ⟨k₁, k₂, k₃, -, k₄, k₅, -⟩ := S.kept 29 (by omega)
  have view : Keygen.Whole.gap L ω R (u.1.2.1.at 29) = Keygen.Whole.gap L ω R r.2.1.2.1.view := (later_fixed later start op).2.1 ▸
    gap_congr L ω R (k₁ (by omega)).1 (k₂ (by omega)) (k₃ (by omega)).2 (k₄ (by omega)).2 (k₅ le_rfl)
  have factors : r.2.1.2.1.view.factors = a := by
    have := S.answers.2.2.2.2.2
    rw [show r.2.1.2.1.view.coin = ω from coin, later.table _ a (written_self ..)] at this
    exact (Option.some.inj this).symm
  rw [view, ← factors]
  exact ⟨row, false⟩
theorem run_le {c : Count} (B : (solo T N h F c).Adversary) {n : ℕ} (hB : Law.Calls (fun _ => true) (B ()) n) (y : Party → Point) :
    (mean (unif Coin) fun d => mean (outcome T N h F c B (fun _ => none) L (update ω 3 d) R y)
      fun r => ind (FalseForm L (update ω 3 d) R r.2)) ≤ n * one + (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  simp only [fun d => mean_outcome B (fun _ => none) L (update ω 3 d) R y fun s => ind (FalseForm L (update ω 3 d) R s)]
  refine le_trans (late_seen (h := fun d => served T N h F (L.whole (update ω 3 d) R) R.keys) (o := fun _ => true)
    (Inv := fun d => Good T N h F (L.whole (update ω 3 d) R)) (Op := fun u => Sent 29 u.1) (π := id)
    (Φ := fun m u => hit .forms u.2 + m * one + (Fintype.card Moulin.F : ℝ≥0∞)⁻¹)
    (Ψ := fun d _ u => ind (u.2 (.inr (.forms (update ω 3 d 3))) ≠ none) + (Fintype.card Moulin.F : ℝ≥0∞)⁻¹)
    (fun d => good_step H fit) ?_ ?_ ?_ (fun d p _ u _ hu op => opened_le L _ R H fit p u hu op) ?_
    hB (fun d => good_start H fit ..) Bool.noConfusion) (by rw [hit_none, zero_add])
  · intro x u hu op d d'
    have lt := round_lt (hu d) (by omega) op
    refine served_seen x u (agree fit (by omega) (by omega) rfl fun k hk ne => ?_)
    have : k ≠ 3 := fun e => by subst e; exact ne hk
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · intro d x u m l _
    rw [mean_add_const]
    exact add_le_add (hit_falls (fun _ _ => Stream.forms.inj) x u l) le_rfl
  · intro m u _
    rw [mean_add_const]
    exact add_le_add le_self_add le_rfl
  · intro a _ u hu op
    refine mean_le _ fun d _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_last H fit (hu d) (last_of_changed (hu d) e.1) (by omega) (by omega)
end Forms

theorem formCheck (H : Orders) : FormCheck := fun T N h E F c B fit n hB => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => (mean_comm ..).le.trans (mean_le _ fun R _ => ?_)
  rw [mean_redraw 3]
  refine mean_le _ fun ω _ => (Forms.run_le _ ω R H fit B hB _).trans (le_of_eq ?_)
  rw [one_eq, Keygen.Whole.Mac.inv_card, ENNReal.ofReal_add (by positivity) (by positivity), add_comm, div_eq_mul_one_div (n : ℝ),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
end Graupel.Adaptive.Keygen

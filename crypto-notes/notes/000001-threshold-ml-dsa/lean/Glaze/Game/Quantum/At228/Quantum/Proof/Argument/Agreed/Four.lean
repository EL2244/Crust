import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.At228.Proof.Argument.Rare
import Glaze.Game.Proof.Argument.Masks
import Glaze.Game.Quantum.At228.Proof.Argument.Degree
import Glaze.Game.Quantum.At228.Proof.Argument.Mixes
import Glaze.Game.Quantum.At228.Proof.Argument.Points
import Glaze.Game.Quantum.Proof.Argument.Agreed.Four
/-! # The board rarely differs: the four oracles of challenges -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds given_unif mean_given mean_some notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Placed)
end Glaze.Game.At228.Quantum.Argument.Agree
namespace Glaze.Game.At228.Quantum.Argument.Agree.Luck
export Glaze.Game.Quantum.Argument.Agree.Luck (half_pow inside inside_law placed_once unif_given)
end Glaze.Game.At228.Quantum.Argument.Agree.Luck
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
namespace Luck
open At228.Argument (mean_some mean_given given_unif degreeTest mixes points places toll toll_le)
variable {Γ : Setting} {α W : Type}

/-! ## Uniform values as values in the support -/
variable [Fintype W] [Nonempty W]
abbrev Six := {e : Fin 7 → Score // Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val}
abbrev Last := {w : Fin 4096 × Finset (Fin 8192) // #w.2 = 32}
theorem six_some : Nonempty Six := ⟨⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), by decide⟩⟩
theorem last_some : Nonempty Last :=
  (exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 32) (by simp)).elim fun S h => ⟨⟨(0, S), h.2⟩⟩

/-! ## The last challenge -/
theorem last_le : (.ofReal (2 ^ (-229.25 : ℝ)) + 2⁻¹ ^ 310 : ℝ≥0∞) ≤ .ofReal (2⁻¹ ^ 229) := by
  have fin : toll ≠ ⊤ := by unfold toll; finiteness
  have le : (.ofReal (2 ^ (-229.25 : ℝ)) + 2⁻¹ ^ 310 : ℝ≥0∞) ≤ toll := le_add_left (le_add_left (le_add_left le_self_add))
  rw [← ENNReal.ofReal_toReal fin] at le
  refine le.trans (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (by positivity)).trans (toll_le.trans ?_)))
  norm_num
theorem finish_rare (t : Start Γ) (q v n lv γ) :
    mean (Ora₃.finish t q v n).law (fun w => ind (Unlucky lv γ (.finish t q v n) w)) ≤ .ofReal (2⁻¹ ^ 229) := by
  set G := spotsIn t.2.2.2.2.2.1 (lv t.1 t.2.2.2.2.1) (γ (.inl (tested t))) (γ (.inl (.points t q))) v
  have one : ∃ P₀, ∀ P, Placed (fun j u => γ (.inr (t.1, j)) = u) P → P = P₀ := by
    by_cases h : ∃ P, Placed (fun j u => γ (.inr (t.1, j)) = u) P
    · exact h.imp fun _ h _ h' => placed_once h' h
    · exact ⟨∅, fun P k => (h ⟨P, k⟩).elim⟩
  obtain ⟨P₀, one⟩ := one
  refine (mean_ind_mono _ (E' := fun w => (#G ≤ 90 ∧ w.1 = 0 ∧ w.2 ⊆ G) ∨ w.1 = 0 ∧ w.2 = P₀) fun w _ h =>
    h.2.imp (fun k => ⟨k.1, h.1, k.2⟩) fun k => ⟨h.1, one _ k⟩).trans ((mean_ind_or_le ..).trans (le_trans ?_ last_le))
  exact add_le_add (mean_given _ _ _ ((places.2.2 Γ t q v n).1 _)) ((places.2.2 Γ t q v n).2 _)

/-! ## The oracles -/
def dareDegree : Dare Γ where
  W := Fin 22 → Rows
  pick | .degree b root => some (inside (Apart.law (.inl (.degree b root))) id (PMF.map_id _)) | _ => none
  ε := 2⁻¹ ^ 242
  sign := by positivity
  kind z h := by cases z <;> first | trivial | exact (h rfl).elim
  law z f h := by cases z <;> first | (cases h; exact inside_law ..) | cases h
  rare z h lv γ := by
    cases z with
    | degree b root => exact (degreeTest _ _).1.trans (half_pow _).le
    | _ => exact (h rfl).elim
  blind z h lv γ γ' w _ _ k := by
    cases z with
    | degree b root => exact k
    | _ => exact (h rfl).elim
def dareMix : Dare Γ where
  W := Fin 6 → Mix
  pick | .mix t => some (inside (Apart.law (.inl (.mix t))) id (PMF.map_id _)) | _ => none
  ε := 2⁻¹ ^ 263
  sign := by positivity
  kind z h := by cases z <;> first | trivial | exact (h rfl).elim
  law z f h := by cases z <;> first | (cases h; exact inside_law ..) | cases h
  rare z h lv γ := by
    cases z with
    | mix t => exact (mean_some _ _ _ fun R => mean_given _ _ _ (mixes Γ t _)).trans (half_pow _).le
    | _ => exact (h rfl).elim
  blind z h lv γ γ' w e _ k := by
    cases z with
    | mix t => simp only [Unlucky] at k ⊢; rwa [← e (tested t) rfl]
    | _ => exact (h rfl).elim
def darePoints : Dare Γ where
  W := Six
  some' := ⟨six_some.some⟩
  pick | .points t q => some (haveI := six_some; inside (Apart.law (.inl (.points t q))) Subtype.val
    (unif_given fun e : Fin 7 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val)) | _ => none
  ε := 2⁻¹ ^ 252
  sign := by positivity
  kind z h := by cases z <;> first | trivial | exact (h rfl).elim
  law z f h := by haveI := six_some; cases z <;> first | (cases h; exact inside_law ..) | cases h
  rare z h lv γ := by
    cases z with
    | points t q => exact (mean_some _ _ _ fun R => mean_given _ _ _ (points Γ t _ _ q).2).trans (half_pow _).le
    | _ => exact (h rfl).elim
  blind z h lv γ γ' w e _ k := by
    cases z with
    | points t q => simp only [Unlucky] at k ⊢; rwa [← e (tested t) rfl, ← e (.mix t) rfl]
    | _ => exact (h rfl).elim
def dareFinish : Dare Γ where
  W := Last
  some' := ⟨last_some.some⟩
  pick | .finish t q v n => some (haveI := last_some; inside (Apart.law (.inl (.finish t q v n))) Subtype.val
    (unif_given fun w : Fin 4096 × Finset (Fin 8192) => #w.2 = 32)) | _ => none
  ε := 2⁻¹ ^ 229
  sign := by positivity
  kind z h := by cases z <;> first | trivial | exact (h rfl).elim
  law z f h := by haveI := last_some; cases z <;> first | (cases h; exact inside_law ..) | cases h
  rare z h lv γ := by
    cases z with
    | finish t q v n => exact finish_rare ..
    | _ => exact (h rfl).elim
  blind z h lv γ γ' w e e' k := by
    cases z with
    | finish t q v n => simp only [Unlucky, e'] at k ⊢; rwa [← e (tested t) rfl, ← e (.points t q) rfl]
    | _ => exact (h rfl).elim

end Luck
open Luck

theorem four : Four' := fun _ => ⟨dareDegree, dareMix, darePoints, dareFinish, rfl, rfl, rfl, rfl, fun z h => by
  cases z with
  | degree => exact .inl nofun
  | mix => exact .inr (.inl nofun)
  | points => exact .inr (.inr (.inl nofun))
  | finish => exact .inr (.inr (.inr nofun))
  | _ => exact h.elim⟩

end Glaze.Game.At228.Quantum.Argument.Agree

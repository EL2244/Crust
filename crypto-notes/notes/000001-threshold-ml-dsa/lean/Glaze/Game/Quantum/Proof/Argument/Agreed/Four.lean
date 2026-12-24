import Glaze.Game.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Proof.Argument.Rare
import Glaze.Game.Proof.Argument.Masks
import Glaze.Game.Proof.Argument.Degree
import Glaze.Game.Proof.Argument.Mixes
import Glaze.Game.Proof.Argument.Points
/-! # The board rarely differs: the four oracles of challenges -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
namespace Luck
open Game.Argument (mean_some mean_given given_unif degreeTest mixes points places toll toll_le)
variable {Γ : Setting} {α W : Type}

/-! ## Uniform values as values in the support -/
theorem subtype_ext {P : α → Prop} {p p' : PMF {a // P a}} (h : p.map Subtype.val = p'.map Subtype.val) : p = p' := ext_mean fun g => by
  have e (p : PMF {a // P a}) : mean p g = mean (p.map Subtype.val) fun a => if k : P a then g ⟨a, k⟩ else 0 := by
    rw [mean_map]; exact mean_congr _ fun a _ => by rw [dif_pos a.2]
  rw [e, e, h]
variable [Fintype W] [Nonempty W]
def inside (p : PMF α) (e : W → α) (h : (Common.unif W).map e = p) (w : W) : {a // a ∈ p.support} :=
  ⟨e w, h ▸ (PMF.mem_support_map_iff ..).2 ⟨w, PMF.mem_support_uniformOfFintype w, rfl⟩⟩
theorem inside_law (p : PMF α) (e : W → α) (h : (Common.unif W).map e = p) : (Common.unif W).map (inside p e h) = tight p :=
  subtype_ext (by rw [tight_map, PMF.map_comp]; exact h)
theorem unif_given [Fintype α] [Nonempty α] (P : α → Prop) [Fintype {a // P a}] [Nonempty {a // P a}] :
    (Common.unif {a // P a}).map Subtype.val = given (Common.unif α) P := by convert (given_unif P).symm
abbrev Six := {e : Fin 6 → Score // Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val}
abbrev Last := {w : Fin 4096 × Finset (Fin 8192) // #w.2 = 27}
theorem six_some : Nonempty Six := ⟨⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), by decide⟩⟩
theorem last_some : Nonempty Last :=
  (exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp)).elim fun S h => ⟨⟨(0, S), h.2⟩⟩

/-! ## The last challenge -/
theorem placed_once {f : ℕ → Fin 4096 × Finset (Fin 8192)} {P P'} (h : Placed (f · = ·) P) (h' : Placed (f · = ·) P') : P = P' := by
  obtain ⟨j, a, b⟩ := h
  obtain ⟨j', a', b'⟩ := h'
  rcases lt_trichotomy j j' with l | rfl | l
  · obtain ⟨w, e, z⟩ := a' j l
    exact (z (by rw [← e, b])).elim
  · exact (Prod.mk.inj (b.symm.trans b')).2
  · obtain ⟨w, e, z⟩ := a j' l
    exact (z (by rw [← e, b'])).elim
theorem last_le : (.ofReal (2 ^ (-198.1 : ℝ)) + 2⁻¹ ^ 269 : ℝ≥0∞) ≤ .ofReal (2⁻¹ ^ 198) := by
  have fin : toll ≠ ⊤ := by unfold toll; finiteness
  have le : (.ofReal (2 ^ (-198.1 : ℝ)) + 2⁻¹ ^ 269 : ℝ≥0∞) ≤ toll := le_add_left (le_add_left (le_add_left le_self_add))
  rw [← ENNReal.ofReal_toReal fin] at le
  refine le.trans (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (by positivity)).trans (toll_le.trans_eq ?_)))
  rw [one_div, inv_pow]
theorem half_pow (n : ℕ) : (2⁻¹ ^ n : ℝ≥0∞) = .ofReal (2⁻¹ ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem finish_rare (t : Start Γ) (q v n lv γ) :
    mean (Ora₃.finish t q v n).law (fun w => ind (Unlucky lv γ (.finish t q v n) w)) ≤ .ofReal (2⁻¹ ^ 198) := by
  set G := spotsIn t.2.2.2.2.2.1 (lv t.1 t.2.2.2.2.1) (γ (.inl (tested t))) (γ (.inl (.points t q))) v
  have one : ∃ P₀, ∀ P, Placed (fun j u => γ (.inr (t.1, j)) = u) P → P = P₀ := by
    by_cases h : ∃ P, Placed (fun j u => γ (.inr (t.1, j)) = u) P
    · exact h.imp fun _ h _ h' => placed_once h' h
    · exact ⟨∅, fun P k => (h ⟨P, k⟩).elim⟩
  obtain ⟨P₀, one⟩ := one
  refine (mean_ind_mono _ (E' := fun w => (#G ≤ 82 ∧ w.1 = 0 ∧ w.2 ⊆ G) ∨ w.1 = 0 ∧ w.2 = P₀) fun w _ h =>
    h.2.imp (fun k => ⟨k.1, h.1, k.2⟩) fun k => ⟨h.1, one _ k⟩).trans ((mean_ind_or_le ..).trans (le_trans ?_ last_le))
  exact add_le_add (mean_given _ _ _ ((places.2.2 Γ t q v n).1 _)) ((places.2.2 Γ t q v n).2 _)

/-! ## The oracles -/
def dareDegree : Dare Γ where
  W := Fin 20 → Rows
  pick | .degree b root => some (inside (Apart.law (.inl (.degree b root))) id (PMF.map_id _)) | _ => none
  ε := 2⁻¹ ^ 206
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
  W := Fin 5 → Mix
  pick | .mix t => some (inside (Apart.law (.inl (.mix t))) id (PMF.map_id _)) | _ => none
  ε := 2⁻¹ ^ 219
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
    (unif_given fun e : Fin 6 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val)) | _ => none
  ε := 2⁻¹ ^ 217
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
    (unif_given fun w : Fin 4096 × Finset (Fin 8192) => #w.2 = 27)) | _ => none
  ε := 2⁻¹ ^ 198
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

end Glaze.Game.Quantum.Argument.Agree

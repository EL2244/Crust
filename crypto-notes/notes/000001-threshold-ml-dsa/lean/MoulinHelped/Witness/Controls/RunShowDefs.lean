import MoulinHelped.Proof.Programs.All
import MoulinHelped.Witness.Controls.RunPlan
open Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def G3 : Setup := ⟨3, 3, 1, 1, 1, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩

def U1 (G : Setup) : Above G where
  σ := Option Fp × Bool
  takes _ _ _ := true
  enter e s := PMF.pure (.quiet, (if s.1.isNone ∧ e.transcript.task.receivers = ∅ then some (e.out .pad 0).1 else s.1, s.2))
  after x s := match x with
    | .ora z => (Ora.law z).map (·, s)
    | .look => PMF.pure (([], [], []), s)
    | .next .. => PMF.pure (.quiet, s)
    | .sign .. => PMF.pure (.quiet, s)
    | .fastSign .. => PMF.pure (.quiet, s)
    | .fastNext .. => PMF.pure (.quiet, s)
    | .peek .. => PMF.pure (.other, s)
  lose s := (s.1, true)
  Lost s := s.2 = true
def pay1 (G : Setup) : Pay (U1 G) Fp := fun a s => if s.2 = false ∧ s.1 = some a then 1 else 0
def s1 : (U1 G3).σ := (none, false)

def ShowHub (mem : Member) (lock : Bool) : Prop := ∃ (ρ : Task G3 → Plan) (A : Prog (Move G3) Move.Reply Fp), Fitting ρ ∧
  worthC mem lock ρ (mode' ρ (U1 G3) true (·.redraw ρ) G3.maxRuns) (pay1 G3) A s1 ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ ∧
  2⁻¹ ≤ worthC mem lock ρ (mode' ρ (U1 G3) false (·.redraw ρ) 0) (pay1 G3) A s1

theorem above1 (G : Setup) : (U1 G).Ok (pay1 G) := by
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s h => ?_, fun e s h r hr => ?_, fun x s h r hr => ?_⟩, fun e o s h => ?_⟩
  · simp only [pay1]; split_ifs <;> simp
  · simp only [U1] at h; simp [pay1, h]
  · simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · cases x with
    | ora z => simp only [U1, PMF.support_map] at hr ⊢; obtain ⟨y, -, rfl⟩ := hr; exact h
    | look => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | next _ _ _ => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | sign _ _ _ => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastSign _ _ _ _ => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastNext _ _ _ => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | peek _ _ => simp only [U1, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · simp only [Kin] at h
    simp only [U1]
    by_cases hn : e.transcript.task.receivers = ∅
    · rw [if_pos hn] at h; rw [h]
    · simp [hn]

theorem mem_G3_on {ρ : ℕ} {j : Party G3} : j ∈ G3.members ρ ↔ ρ = 0 :=
  ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
theorem G3_on_zero : G3.members 0 = univ := by ext j; simp [mem_G3_on]
theorem G3_on_ne {ρ : ℕ} (h : ρ ≠ 0) : G3.members ρ = ∅ := by ext j; simp [mem_G3_on, h]
theorem ok3 : G3.Ok := by
  refine ⟨fun j => ⟨by simp [G3], by have := j.2; simp only [G3] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [G3]; exact Nat.succ_lt_succ hab
  · show #(G3.members ρ ∩ ∅) ≤ _; rw [Finset.inter_empty, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [G3], by rw [G3_on_zero, Finset.card_univ, Fintype.card_fin]; simp [G3, Setup.minBatch], rfl⟩
    · left; exact G3_on_ne hρ

theorem fits3 : Fitting (G := G3) Task.plan := planned G3 ok3

theorem small3 : (Fintype.card Fp : ℝ≥0∞)⁻¹ + (G3.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 2⁻¹ := by
  have hc : (8 : ℝ≥0∞) ≤ Fintype.card Fp := by
    rw [ZMod.card]; exact_mod_cast (by norm_num [Moulin.P] : 8 ≤ Moulin.P)
  have h1 : (Fintype.card Fp : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (8⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simpa using ENNReal.inv_le_inv.2 hc
  have hr : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 16⁻¹ := by
    calc (2 : ℝ) ^ (-329.2 : ℝ) ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-329.2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hn : (G3.maxRuns : ℝ≥0∞) = ENNReal.ofReal 3 := by simp [G3]
  rw [hn, ← ENNReal.ofReal_mul (by norm_num)]
  calc (Fintype.card Fp : ℝ≥0∞)⁻¹ + ENNReal.ofReal (3 * (2 : ℝ) ^ (-329.2 : ℝ))
      ≤ ENNReal.ofReal 8⁻¹ + ENNReal.ofReal (3 * (2 : ℝ) ^ (-329.2 : ℝ)) := add_le_add h1 le_rfl
    _ = ENNReal.ofReal (8⁻¹ + 3 * (2 : ℝ) ^ (-329.2 : ℝ)) := (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
    _ < ENNReal.ofReal 2⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

theorem beats_of_hub {mem : Member} {lock : Bool} (h : ShowHub mem lock) : Beats mem lock := by
  obtain ⟨ρ, A, hρ, hw, hr⟩ := h
  refine ⟨G3, Fp, ρ, U1 G3, pay1 G3, A, s1, ok3, hρ, above1 G3, ?_⟩
  calc _ ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ + (G3.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) := add_le_add hw le_rfl
    _ < 2⁻¹ := small3
    _ ≤ _ := hr
end MoulinHelped.Ablation.Game

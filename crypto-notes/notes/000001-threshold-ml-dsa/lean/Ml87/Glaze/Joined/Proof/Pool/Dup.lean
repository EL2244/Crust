import Ml87.Glaze.Joined.Proof.Pool.LateCount
-- A copy of `Glaze.Joined.Proof.Pool.Dup` at the constants of ML-DSA-87.
/-! # A new commitment seldom meets an accepted string or another commitment -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Glaze.Game.Hybrid (mean_fresh)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {s : SecSt Γ}

/-- The strings that were accepted or put out under a name. -/
def inUse (s : SecSt Γ) (h : Name Γ) : Set Dig := {d | (h, d) ∈ s.accepted ∨ ∃ x, s.table (h, x) = some d}
theorem read_use {z r} (hr : r ∈ (s.read z).support) (h) : inUse r.2 h ⊆ insert r.1 (inUse s h) := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rintro d (b | ⟨x, b⟩)
  · exact .inr (.inl b)
  · dsimp only at b; rw [(mem_ro _ ha).1] at b
    by_cases c : (h, x) = z
    · subst c; exact .inl (by simpa using b.symm)
    · exact .inr (.inr ⟨x, (@update_of_ne _ _ (_) _ _ c _ _).symm.trans b⟩)
theorem use_step {x : SecOp Γ} {r} (hr : r ∈ (secHost x s).support) (h) :
    inUse r.2 h ⊆ inUse s h ∨ 0 < touches x ∧ ∃ t, inUse r.2 h ⊆ insert t (inUse s h) := by
  cases x with
  | ask z => obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨one_pos, _, read_use ha h⟩
  | make g =>
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨one_pos, _, read_use ha h⟩
  | «show» g => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl fun _ b => b
  | seen => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl fun _ b => b
  | accept g d =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    refine .inr ⟨one_pos, d, ?_⟩
    rintro e ((b | b) | b)
    exacts [.inl (congrArg Prod.snd b), .inr (.inl b), .inr (.inr b)]
theorem read_dup {n m : ℕ} (z : Point Γ) (i : (inUse s z.1).encard + n ≤ m) : mean (s.read z) (fun r => ind r.2.dup) ≤ ind s.dup + m / 2 ^ 512 := by
  rw [SecSt.read, mean_map]
  rcases e : s.table z with _ | v
  · rw [ro_none _ e, mean_map]
    exact (mean_ind_mono _ fun v _ b => b.imp_right (·.2)).trans (mean_fresh s.dup i)
  · rw [ro_some _ e, mean_pure]
    exact (ind_mono fun b => b.resolve_right (by simp)).trans le_self_add
theorem dup_step {n m : ℕ} (x : SecOp Γ) (i : ∀ h, (inUse s h).encard + n ≤ m) :
    mean (secHost x s) (fun r => ind r.2.dup) ≤ ind s.dup + touches x * (m / 2 ^ 512) := by
  cases x with
  | ask z => simpa only [secHost, mean_map, touches, Nat.cast_one, one_mul] using read_dup z (i _)
  | make g =>
    simp only [secHost, mean_bind, mean_map, touches, Nat.cast_one, one_mul]
    exact mean_le _ fun a _ => read_dup _ (i _)
  | «show» g => simp only [secHost, mean_map, mean_const]; exact le_self_add
  | seen => exact (mean_pure ..).le.trans le_self_add
  | accept g d => exact (mean_pure ..).le.trans le_self_add
theorem cost_le (N Qa m : ℕ) : (m : ℝ) ≤ calls N Qa m := by unfold calls; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)

end Glaze.Game.Joined.Hybrid.Lazy
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Glaze.Game.Hybrid (Paid budget odds_le)
open Lazy
theorem dup : Dup := fun Γ ν C Qa D m row _ paid => by
  refine odds_le m m 2 512 two_ne_zero ?_ ?_
  · rw [run, mean_bind]
    refine mean_le _ fun K _ => ?_
    rw [mean_apart C true true (h := secHost) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    refine le_trans (Paid.rate (h := secHost) (c := touches) (Φ := fun s => ind s.dup) (δ := m / 2 ^ 512) (n := m)
      (Inv := fun (n : ℕ) s => ∀ h, (inUse s h).encard + (n : ℕ∞) ≤ m) (fun x s n le i r hr h => budget le (i h) (use_step hr h))
      (fun x s n i => dup_step x i) (paid_layers ν C (N_le row) Qa true true true paid _) ?_) ?_
    exacts [by simp [inUse], by simp]
  · have := cost_le Γ.ρ.N Qa m
    rw [← mul_div_assoc, ← sq, Nat.cast_ofNat]
    calc (m : ℝ) ^ 2 / 2 ^ 512 = 2 * m ^ 2 / 2 ^ 513 := by rw [pow_succ' 2 512, mul_div_mul_left _ _ two_ne_zero]
      _ ≤ _ := by gcongr; norm_num

end Glaze.Game.Joined.Hybrid

import MoulinHelped.Witness.PackedControls.GameCoverPlan
open Moulin
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

theorem mem_Gc_on {ρ : ℕ} {j : Party Gc} : j ∈ Gc.members ρ ↔ ρ = 0 :=
  ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
theorem Gc_on_zero : Gc.members 0 = univ := by ext j; simp [mem_Gc_on]
theorem Gc_on_ne {ρ : ℕ} (h : ρ ≠ 0) : Gc.members ρ = ∅ := by ext j; simp [mem_Gc_on, h]
end MoulinHelped.Packed.Ablation.Game.Cover

namespace MoulinHelped.Fast.PkCtl
open Classical Finset MoulinHelped.Packed.Ablation.Game.Cover
theorem mem_holders {j : Party Gc} : j ∈ tc.holders ↔ j.val < 3 := by
  revert j; decide
theorem tc_rounders : tc.rounders = tc.holders := by
  have hc : #tc.holders ≤ 2 * tc.f + 1 := by decide
  unfold Task.rounders
  rw [List.take_of_length_le (by rw [Finset.length_sort]; exact hc), Finset.sort_toFinset]
end MoulinHelped.Fast.PkCtl

namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

theorem okc : Gc.Ok := by
  refine ⟨fun j => ⟨by simp [Gc], by have := j.2; simp only [Gc] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [Gc]; exact Nat.succ_lt_succ hab
  · by_cases hρ : ρ = 0
    · subst hρ; rw [Gc_on_zero, univ_inter]; decide
    · rw [Gc_on_ne hρ, empty_inter, card_empty]; exact Nat.zero_le _
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [Gc], by rw [Gc_on_zero, card_univ, Fintype.card_fin]; simp [Gc, Setup.minBatch], by simp [Gc]⟩
    · left; exact Gc_on_ne hρ

theorem tc_ok : tc.Ok := by
  refine ⟨fun j _ => mem_filter.2 ⟨mem_univ _, rfl⟩, ⟨⟨0, by decide⟩, mem_univ _⟩, ?_, by decide, by decide, by decide, ?_⟩
  · show Gc.minBatch 0 ≤ #(univ : Finset (Party Gc)) ∧ #({1, 2, 3} : Finset ℕ) = Gc.threshold 0 ∧
      ({1, 2, 3} : Finset ℕ) ⊆ univ.image Gc.point
    decide
  · right
    refine ⟨le_rfl, ?_, by decide, ?_⟩
    · show 2 * ((3 - 1) / 2 + 2 - 1) + 1 ≤ #(univ : Finset (Party Gc)); rw [card_univ, Fintype.card_fin]; decide
    · decide

theorem setupOk : SetupOk := ⟨okc, tc_ok, ⟨okc, tc_ok, by decide⟩⟩

theorem two_ne : (2 : Fp) ≠ 0 := by decide

theorem roots : Roots := by
  intro d a a' S c ha ha' hS hsq hc hc0
  have h2 : (a ^ 2).natDegree ≤ 2 * d := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ha)
  have h2' : (a' ^ 2).natDegree ≤ 2 * d := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ha')
  have hdeg : (a ^ 2 - a' ^ 2).natDegree < #S := lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le h2 h2')) hS
  have h0 : a ^ 2 - a' ^ 2 = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx => by rw [eval_sub, hsq x hx, sub_self]) hdeg
  have h1 : (a - a') * (a + a') = 0 := by rw [← h0]; ring
  rcases mul_eq_zero.1 h1 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have e := congrArg (Polynomial.eval c) h
    rw [eval_add, eval_zero, ← hc] at e
    have : (2 : Fp) * a.eval c = 0 := by linear_combination e
    exact hc0 ((mul_eq_zero.1 this).resolve_left two_ne)

theorem aboveOk : AboveOk := by
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s h => ?_, fun e s h r hr => ?_, fun x s h r hr => ?_⟩, fun e o s h => ?_⟩
  · simp only [payc]; split_ifs <;> simp
  · simp only [Uc] at h; simp [payc, h]
  · simp only [Uc, PMF.support_pure, Set.mem_singleton_iff] at hr ⊢; rw [hr]; exact h
  · cases x with
    | ora z => simp only [Uc, PMF.support_map] at hr ⊢; obtain ⟨y, -, rfl⟩ := hr; exact h
    | look => simp only [Uc, PMF.support_pure, Set.mem_singleton_iff] at hr ⊢; rw [hr]; exact h
    | next _ _ _ => simp only [Uc, PMF.support_pure, Set.mem_singleton_iff] at hr ⊢; rw [hr]; exact h
    | sign _ _ _ => simp only [Uc, PMF.support_pure, Set.mem_singleton_iff] at hr ⊢; rw [hr]; exact h
    | fastSign => simp only [Uc, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastNext => simp only [Uc, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | peek => simp only [Uc, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · simp only [Kin] at h
    simp only [Uc]
    by_cases hn : e.transcript.task.receivers = ∅
    · rw [if_pos hn] at h; rw [h]
    · simp [hn]

theorem small : Small := by
  have hc : (8 : ℝ≥0∞) ≤ Fintype.card Fp := by
    rw [ZMod.card]; exact_mod_cast (by norm_num [Moulin.P] : 8 ≤ Moulin.P)
  have h1 : (Fintype.card Fp : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (8⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simpa using ENNReal.inv_le_inv.2 hc
  have hr : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 16⁻¹ := by
    calc (2 : ℝ) ^ (-329.2 : ℝ) ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-329.2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hn : (Gc.maxRuns : ℝ≥0∞) = ENNReal.ofReal 4 := by simp [Gc]
  unfold Small
  rw [hn, ← ENNReal.ofReal_mul (by norm_num)]
  have h4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have h34 : (1 : ℝ≥0∞) - 4⁻¹ = ENNReal.ofReal (3 / 4) := by
    rw [h4, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [h34, h4]
  calc (Fintype.card Fp : ℝ≥0∞)⁻¹ + ENNReal.ofReal 4⁻¹ + ENNReal.ofReal (4 * (2 : ℝ) ^ (-329.2 : ℝ))
      ≤ ENNReal.ofReal 8⁻¹ + ENNReal.ofReal 4⁻¹ + ENNReal.ofReal (4 * (2 : ℝ) ^ (-329.2 : ℝ)) :=
        add_le_add (add_le_add h1 le_rfl) le_rfl
    _ = ENNReal.ofReal (8⁻¹ + 4⁻¹ + 4 * (2 : ℝ) ^ (-329.2 : ℝ)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal (3 / 4) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
end MoulinHelped.Packed.Ablation.Game.Cover

import Common.Tools.Challenge
import Shared.Gauss.Live.Fine
import MoulinMajority.Proof.Correct.Arithmetic
import MoulinMajority.Proof.FlowBase
import MoulinMajority.Witness.Spec.Correct
open Common Shared.Gauss Moulin.Proof
noncomputable section
namespace MoulinMajority.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)

theorem centred_small {x : ℤ} (h : |x| ≤ 100) : (x : Fq).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by rw [abs_le] at h; simp only [q]; constructor <;> push_cast <;> omega⟩
theorem size_small {n : ℕ} {v : Vec n ℤ} (h : ∀ i, |v i| ≤ 100) : size (centred (modq v)) ≤ 100 := Finset.sup_le fun i _ => by
  have := h i
  simp only [centred, modq, centred_small this]; rw [abs_le] at this; omega
theorem high_small {x : ℤ} (h : |x| ≤ 100) : useHint false (x : Fq) = 0 := by
  rw [abs_le] at h
  have hv : ((x : Fq).val : ℤ) = x ∨ ((x : Fq).val : ℤ) = x + 8380417 := by
    by_cases c : 0 ≤ x
    · exact .inl (val_of_int rfl c (by omega))
    · exact .inr (val_of_int (by push_cast; rw [q_zero, add_zero]) (by omega) (by omega))
  have : 0 ≤ ((x : Fq).val : ℤ) ∧ ((x : Fq).val : ℤ) < 8380417 := ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (x : Fq)⟩
  have e : (decompose (x : Fq)).1 = 0 := by (rewrite [decompose_fun]; beta_reduce; unfold modpm); simp only [q, Nat.cast_ofNat]; split_ifs <;> simp only at * <;> omega
  simp only [useHint_form, e, Bool.false_eq_true, if_false, Int.cast_zero]
def A₀ : Mat := fun i j k => if i = 0 ∧ j = 2 ∧ k = 0 then 1 else 0
def s₀ : Pair := (fun i => if i.val = 512 then 1 else 0, 0)
def t₀ : Vec 6 ℤ := fun i => if i.val = 0 then 1 else 0
theorem image_s₀ : Common.image A₀ s₀ = modq t₀ := by
  funext c
  have v (j : Fin 5) (e : Fin 256) : (finProdFinEquiv (j, e)).val = e + 256 * j := rfl
  have := c.2
  simp only [Common.image, Mat.app, ringMul, A₀, s₀, modq, t₀, Pi.add_apply, Pi.zero_apply, Int.cast_zero, add_zero, Fin.sum_univ_five, v]
  rw [sum_eq_zero, sum_eq_zero, sum_eq_single 0, sum_eq_zero, sum_eq_zero]
  · simp only [Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat, Fin.zero_le, if_true, sub_zero]
    by_cases h : c.val = 0
    · simp [h]
    · have : ¬ (c.val / 256 = 0 ∧ c.val % 256 = 0) := by omega
      simp [h]; omega
  all_goals first | (intro e _; simp; done) | (intro e _ he; simp [show e.val ≠ 0 from fun h => he (Fin.ext h)]) | simp
theorem column_A₀ {j : Fin 5} (h : j ≠ 2) : column A₀ j = 0 := funext fun c => by simp [column, A₀, h]
theorem rot_zero (g) : rot g (0 : Vec 6 Fq) = 0 := funext fun c => by simp [rot, scale, ringMul]
set_option maxRecDepth 100000 in
theorem met : Met := by
  let g : Tables := fun | .h _ => Live.fineOut | .a _ => 0 | .tie .. => 0
  let pk : PK := ⟨0, A₀, high (Common.image A₀ s₀)⟩
  let wt := enc' 14 (A₀.app 0 + 0)
  have fil : Moulin.Proof.Filter Live.fineBall := by
    rw [Moulin.Proof.Filter, sides, sum_filter, Fin.sum_univ_def, Live.times_eq, Live.fine_energy]; norm_num
  obtain ⟨p, hp⟩ : ∃ p, Up.Table.pick g Class.c32.row A₀ (Up.Table.mu g pk []) wt = some p := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Up.Table.pick, Option.isSome_map, first, List.find?_isSome]
    exact ⟨0, List.mem_finRange _, decide_eq_true (by simp only [g, Live.fine_ball]; exact fil)⟩
  have hc : p.c = sampleInBall Live.fineOut := (pick_spec hp).2
  have lo : low (Common.image A₀ s₀) = t₀ := funext fun i => by
    simp only [image_s₀, low_form, modq, t₀]; split_ifs <;> decide
  have gp : gap A₀ s₀ p.c 0 = modq (-scale p.c t₀) := by
    rw [gap, lo, ← modq_scale, ← modq_scale]; funext i; simp [modq, s₀, scale, ringMul]
  have small (i) : |(-scale p.c t₀) i| ≤ 100 := by
    rw [Pi.neg_apply, abs_neg, hc]
    exact (abs_scale_challenge _ t₀ 1 (fun i => by unfold t₀; split_ifs <;> simp) i).trans (by norm_num)
  let o : Vec 5 ℤ := fun i => (offset p.k i).valMinAbs
  have ho (i) : |o i| ≤ 1 := by
    have : offset p.k i = 0 ∨ offset p.k i = 1 ∨ offset p.k i = -1 := by unfold offset; dsimp only; split_ifs <;> simp
    rcases this with h | h | h <;> simp only [o, h] <;> decide +kernel
  have hz : (0 : Vec 5 Fq) + offset p.k + scale p.c (modq s₀.1) = modq (o + scale p.c s₀.1) := by
    rw [← modq_scale]; funext i; simp [modq, o]
  refine ⟨g, Class.c32.row, 0, A₀, s₀, [], 0, p, ⟨Finset.sup_le fun i _ => ?_, by simp [size, s₀]⟩, fun h => ?_, rfl, ?_, picked_iff.2 hp,
    ?_, (gp ▸ size_small small).trans (by norm_num), ?_⟩
  · simp only [s₀]; split_ifs <;> simp
  · have := congrFun (image_s₀.symm.trans h) 0
    simp [modq, t₀] at this
  · have e : ∀ c : Chal, c = Live.fineBall → #{k | c k ≠ 0} = 49 := fun c h => by
      rw [← Live.fine_weight, ← h]
    exact e _ (hc.trans Live.fine_ball)
  · refine lt_of_le_of_lt (le_of_eq_of_le (congrArg (size ∘ centred) hz) (size_small fun i => ?_)) (by norm_num)
    have := abs_scale_challenge Live.fineOut s₀.1 1 (fun i => by simp only [s₀]; split_ifs <;> simp) i
    rw [Pi.add_apply, hc]
    exact (abs_add_le ..).trans (by linarith [ho i])
  · have hr := recomputed_eq 0 A₀ s₀ 0 p
    have w : bucket (moved A₀ wt p.k) = 0 := by
      have z : enc' 14 (0 : Vec 6 Fq) = 0 := funext fun i => by simp [enc', q]
      have a : A₀.app 0 + 0 = 0 := funext fun c => by simp [Mat.app, ringMul]
      rw [moved, column_A₀ (by decide), column_A₀ (by decide), rot_zero, rot_zero, show wt = enc' 14 0 from congrArg (enc' 14) a, z]
      funext i; simp only [bucket, Pi.add_apply, Pi.zero_apply, add_zero, zero_add]; rfl
    refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    have e : recomputed pk p.c (0 + offset p.k + scale p.c (modq s₀.1)) i = ((scale p.c t₀ i : ℤ) : Fq) := by
      rw [show recomputed pk p.c (0 + offset p.k + scale p.c (modq s₀.1)) = _ from hr, column_A₀ (by decide), column_A₀ (by decide),
        rot_zero, rot_zero]
      show _ - gap A₀ s₀ p.c 0 i = _
      rw [gp]; simp [modq, Mat.app, ringMul]
    have := small i
    rw [Pi.neg_apply, abs_neg] at this
    simp only [assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) e).trans ((high_small this).trans (congrFun w i).symm)
end MoulinMajority.Correct

import Common.Laws
import Rime.Estimates.Proof.GaussJoin
import Rime.Estimates.Statement.Grid
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open Finset (univ)
open scoped ENNReal
variable {n i vp : ℕ} {U : Fin n → ℕ}

def least (U : Fin n → ℕ) : ℕ := univ.fold min 1024 U
structure Facts (i vp : ℕ) (U : Fin n → ℕ) : Prop where
  vp_pos : 0 < (vp : ℝ)
  one_le : 1 ≤ (least U : ℝ)
  least_le : ∀ k, (least U : ℝ) ≤ U k
  post_pos : 0 < (post i vp U : ℝ)
  post_inv : 1 / (post i vp U : ℝ) = 256 / vp + ∑ k, (i ^ 2 / U k : ℝ)
  gap_pos : 0 < (gap i vp U : ℝ)
  gap_lt : (gap i vp U : ℝ) < post i vp U
  le_gap : ∀ k, (i * post i vp U / U k : ℝ) ^ 2 ≤ gap i vp U
theorem facts (h : ∀ p ∈ terms i vp U, 0 < p.2) : Facts i vp U := by
  simp only [terms, List.forall_mem_cons] at h
  obtain ⟨h1, hv, h3, -, h5, -⟩ := h
  have hg : (1 / 1024 : ℚ) ≤ gap i vp U := (Finset.le_fold_max _).2 (.inl le_rfl)
  have hg0 : 0 < gap i vp U := lt_of_lt_of_le (by norm_num) hg
  have hk (k) : (i * post i vp U / U k : ℚ) ^ 2 ≤ gap i vp U := (Finset.le_fold_max _).2 (.inr ⟨k, Finset.mem_univ _, le_rfl⟩)
  have hlt : gap i vp U < post i vp U := by
    have := (pos_iff_pos_of_mul_pos ((div_pos_iff_of_pos_right hv).1 h1)).2 hg0
    linarith
  have hvp : (0 : ℚ) < vp := by linarith
  have hlo : 0 < least U := by
    have : (0 : ℚ) < least U := by unfold least; linarith
    exact_mod_cast this
  have hle (k) : least U ≤ U k := (Finset.fold_min_le _).2 (.inr ⟨k, Finset.mem_univ _, le_rfl⟩)
  refine ⟨by exact_mod_cast hvp, by exact_mod_cast hlo, fun k => by exact_mod_cast hle k, by exact_mod_cast hv, ?_,
    by exact_mod_cast hg0, by exact_mod_cast hlt, fun k => by exact_mod_cast hk k⟩
  rw [post]; push_cast; rw [one_div, inv_inv]
theorem left_cast : (left i vp U : ℝ) = post i vp U - gap i vp U := by rw [left, Rat.cast_sub]
theorem loss_nonneg : 0 ≤ loss i vp U :=
  List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (Nat.cast_nonneg _) (delta_nonneg _)
theorem keep_sum (t : List (ℕ × ℚ)) :
    .ofReal (1 - (t.map fun p => p.1 * delta √p.2).sum) ≤ (t.map fun p => keep p.2 ^ p.1).prod := by
  induction t with
  | nil => simp
  | cons p t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    refine (one_sub_add (mul_nonneg (Nat.cast_nonneg _) (delta_nonneg _)) (List.sum_nonneg fun x hx => ?_)).trans
      (mul_le_mul' (one_sub_mul (delta_nonneg _) _) ih)
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (Nat.cast_nonneg _) (delta_nonneg _)
theorem keep_loss : let v : ℝ := post i vp U; let g : ℝ := gap i vp U; let lo : ℝ := least U
    .ofReal (1 - loss i vp U) ≤ keep (4096 * (v - g) * g / v) ^ 2 * keep v ^ 3 * keep (g + vp / 256 - v) *
      keep (lo / (lo + 1)) * keep (lo / 2) ^ (2 * n) := by
  refine (keep_sum (terms i vp U)).trans (le_of_eq ?_)
  simp only [terms, least, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one, mul_assoc]
  push_cast
  rfl
theorem joint_apply (y : Fin n → ℤ) (s : ℤ) :
    joint i vp U (y, s) = gauss √(vp / 256) 0 s * ∏ k, gauss √(U k) 0 (y k - i * s) := by
  change ((gauss √(vp / 256) 0).bind fun s => PMF.bind (each n fun k => gauss √(U k) 0) fun z =>
    PMF.pure (fun k => z k + i * s, s)) _ = _
  rw [PMF.bind_apply, tsum_eq_single s, PMF.bind_apply, tsum_eq_single fun k => y k - i * s, PMF.pure_apply,
    if_pos (by simp), mul_one, each_apply]
  · intro z hz
    rw [PMF.pure_apply, if_neg fun h => hz (funext fun k => ?_), mul_zero]
    exact eq_sub_of_add_eq (congrFun (Prod.ext_iff.1 h).1 k).symm
  · intro s' hs
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun z => ?_, mul_zero]
    rw [PMF.pure_apply, if_neg fun h => hs (Prod.ext_iff.1 h).2.symm, mul_zero]
def weight (i vp : ℕ) (U : Fin n → ℕ) (r : ZMod 64) (x : (Fin n → ℤ) × ℤ) : ℝ≥0∞ :=
  (joint i vp U).map (·.1) x.1 * .ofReal (rho √(gap i vp U) (x.2 - r.val / 64 - centre i vp U x.1))
def mapped (i vp : ℕ) (U : Fin n → ℕ) : PMF ((Fin n → ℤ) × ℤ) :=
  (gauss √(4096 * left i vp U)).bind fun e => (step i vp U e).map fun d => (d.1, e / 64 + d.2)
theorem mapped_apply (y : Fin n → ℤ) (s : ℤ) :
    mapped i vp U (y, s) = ∑' e : ℤ, gauss √(4096 * left i vp U) 0 e * step i vp U e (y, s - e / 64) := by
  rw [mapped, PMF.bind_apply]
  refine tsum_congr fun e => congrArg _ ?_
  rw [PMF.map_apply, tsum_eq_single (y, s - e / 64), if_pos (by simp)]
  intro d hd
  refine if_neg fun h => hd ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1.symm (by simp only at h2 ⊢; omega)
end Rime.Estimates.Grid

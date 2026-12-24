import Moulin.Proof.Majority.Check.Top
import MoulinMajority.Proof.Check.Fit
open Common Moulin MoulinMajority.Check
noncomputable section
namespace MoulinMajority.ResharingField
open Classical Finset Moulin.Proof Polynomial
open Common (q Fq)
open Moulin.Engine (nth)
open Common (mean)
open scoped ENNReal
attribute [local irreducible] fintypeP fintypeq

theorem card_KP : Fintype.card KP = Moulin.P ^ 16 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr valsP.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
theorem card_Kq : Fintype.card Kq = q ^ 32 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr valsq.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
theorem mean_coinP {Z : Finset KP} {n : ℕ} (h : #Z ≤ n) :
    mean (unif KP) (fun r => if r ∈ Z then 1 else 0) ≤ (n : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 16 := by
  rw [Check.mean_flat_mem, card_KP, Nat.cast_pow]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
theorem mean_coinq {Z : Finset Kq} {n : ℕ} (h : #Z ≤ n) :
    mean (unif Kq) (fun s => if s ∈ Z then 1 else 0) ≤ (n : ℝ≥0∞) / (q : ℝ≥0∞) ^ 32 := by
  rw [Check.mean_flat_mem, card_Kq, Nat.cast_pow]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 h) _
theorem wide_narrow (x : KP × Kq) : wide (narrow x) = x := by
  simp only [wide, narrow, nth_fin]
  exact Prod.ext (valsP.symm_apply_apply x.1) (valsq.symm_apply_apply x.2)
theorem narrow_wide (v : Vals) : narrow (wide v) = cut (16, 32) v := by
  funext i
  simp only [narrow, wide, cut,  LinearEquiv.apply_symm_apply, nth_eq]
  ext <;> simp only [dite_eq_ite]

def wideAdd : Vals →+ KP × Kq where
  toFun := wide
  map_zero' := by simp only [wide]; exact Prod.ext (map_zero valsP.symm) (map_zero valsq.symm)
  map_add' v w := Prod.ext (map_add valsP.symm (fun c : Fin 16 => (v c).1) (fun c : Fin 16 => (w c).1))
    (map_add valsq.symm (fun c : Fin 32 => (v c).2) (fun c : Fin 32 => (w c).2))
theorem wide_add (v w : Vals) : wide (v + w) = wide v + wide w := wideAdd.map_add v w
theorem wide_zero : wide 0 = 0 := wideAdd.map_zero
theorem wide_sub (v w : Vals) : wide (v - w) = wide v - wide w := wideAdd.map_sub v w
theorem wide_smul (c : Twin) (v : Vals) : wide (c • v) = (c.1 • (wide v).1, c.2 • (wide v).2) :=
  Prod.ext (map_smul valsP.symm c.1 (fun k : Fin 16 => (v k).1)) (map_smul valsq.symm c.2 (fun k : Fin 32 => (v k).2))
def narrowAdd : KP × Kq →+ Vals where
  toFun := narrow
  map_zero' := by funext i; simp [narrow, nth_eq]
  map_add' x y := by funext i; simp only [narrow, Prod.fst_add, Prod.snd_add, map_add, nth_eq, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem narrow_add (x y : KP × Kq) : narrow (x + y) = narrow x + narrow y := narrowAdd.map_add x y
theorem narrow_zero : narrow 0 = 0 := narrowAdd.map_zero
theorem narrow_smul (c : Twin) (x : KP × Kq) : narrow (c.1 • x.1, c.2 • x.2) = c • narrow x := by
  funext i; simp only [narrow, map_smul, nth_eq, Pi.smul_apply]; ext <;> split_ifs <;> simp

theorem cut_narrow {n : ℕ × ℕ} (h1 : 16 ≤ n.1) (h2 : 32 ≤ n.2) (x : KP × Kq) : cut n (narrow x) = narrow x := by
  funext i; simp only [cut, narrow, nth_eq]; ext <;> split_ifs <;> first | rfl | omega
theorem wide_cut {n : ℕ × ℕ} (h1 : 16 ≤ n.1) (h2 : 32 ≤ n.2) (v : Vals) : wide (cut n v) = wide v := by
  have e : ((min (16, 32).1 n.1, min (16, 32).2 n.2) : ℕ × ℕ) = (16, 32) := by simp [h1, h2]
  rw [← wide_narrow (wide (cut n v)), narrow_wide, cut_cut, e, ← narrow_wide, wide_narrow]

def fitSumL (n : ℕ × ℕ) (r : KP × Kq) : Vals →ₗ[Twin] Vals where
  toFun := fitSum n r
  map_add' v w := by
    simp only [fitSum, ← narrow_add]; congr 1
    rw [← skipL_apply, map_add, skipL_apply, skipL_apply, wide_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib] <;> abel
  map_smul' c v := by
    simp only [fitSum, RingHom.id_apply, ← narrow_smul]; congr 1
    rw [← skipL_apply, map_smul, skipL_apply, wide_smul]
    ext <;> simp [smul_add, Finset.smul_sum, mul_smul]
theorem fitSumL_apply (n : ℕ × ℕ) (r : KP × Kq) (v : Vals) : fitSumL n r v = fitSum n r v := rfl
theorem cut_fitSum {m : ℕ × ℕ} (h1 : 16 ≤ m.1) (h2 : 32 ≤ m.2) (n : ℕ × ℕ) (r : KP × Kq) (v : Vals) :
    cut m (fitSum n r v) = fitSum n r v := cut_narrow h1 h2 _

theorem fitSum_fst (n : ℕ × ℕ) (r : KP × Kq) (e : Vals) :
    (wide (fitSum n r e)).1 = valsP.symm (fun c => (e (n.1 + c)).1) + ∑ k ∈ range n.1, (e k).1 • r.1 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.fst_add]
  congr 1
theorem fitSum_snd (n : ℕ × ℕ) (r : KP × Kq) (e : Vals) :
    (wide (fitSum n r e)).2 = valsq.symm (fun c => (e (n.2 + c)).2) + ∑ k ∈ range n.2, (e k).2 • r.2 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.snd_add]
  congr 1
theorem fitSum_roots4 (n : ℕ × ℕ) (s : Kq) (e : Vals) (h : (∃ k < n.1, (e k).1 ≠ 0) ∨ ∃ c < 16, (e (n.1 + c)).1 ≠ 0) :
    #{r : KP | (wide (fitSum n (r, s) e)).1 = 0} ≤ n.1 := by
  simp only [fitSum_fst]
  refine card_fit_roots _ _ _ (h.imp id fun ⟨c, hc, hne⟩ hb => hne ?_)
  have := congrFun (valsP.symm.injective (hb.trans (map_zero valsP.symm).symm)) ⟨c, hc⟩
  simpa using this
theorem fitSum_roots8 (n : ℕ × ℕ) (r : KP) (e : Vals) (h : (∃ k < n.2, (e k).2 ≠ 0) ∨ ∃ c < 32, (e (n.2 + c)).2 ≠ 0) :
    #{s : Kq | (wide (fitSum n (r, s) e)).2 = 0} ≤ n.2 := by
  simp only [fitSum_snd]
  refine card_fit_roots _ _ _ (h.imp id fun ⟨c, hc, hne⟩ hb => hne ?_)
  have := congrFun (valsq.symm.injective (hb.trans (map_zero valsq.symm).symm)) ⟨c, hc⟩
  simpa using this
end MoulinMajority.ResharingField

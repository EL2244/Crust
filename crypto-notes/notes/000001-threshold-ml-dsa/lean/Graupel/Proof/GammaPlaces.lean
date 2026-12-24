import Graupel.Proof.GammaLine
import Graupel.Statement.Rejection
open Common.Hop.Key Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Function Common
open scoped ENNReal
variable {α β : Type} {n : ℕ}

theorem avg_scale (p : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) : avg p (fun a => c * F a) = c * avg p F := by
  unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => mul_left_comm ..
theorem avg_on {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a ≤ F' a) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases e : p a = 0
    · simp [e]
    · exact mul_le_mul_right (h a e) _
theorem avg_each (P : Fin (n + 1) → PMF α) (F : (Fin (n + 1) → α) → ℝ≥0∞) :
    avg (each (n + 1) P) F = avg (P 0) fun a => avg (each n fun i => P i.succ) fun v => F (Fin.cons a v) :=
  (avg_bind' ..).trans (congrArg _ (funext fun _ => (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))))
theorem avg_each_map (P : Fin n → PMF α) (φ : Fin n → α → β) (F : (Fin n → β) → ℝ≥0∞) :
    avg (each n P) (fun v => F fun k => φ k (v k)) = avg (each n fun k => (P k).map (φ k)) F := by
  induction n with
  | zero => exact (avg_pure ..).trans ((congrArg F (Subsingleton.elim ..)).trans (avg_pure ..).symm)
  | succ n ih =>
    rw [avg_each, avg_each, avg_map]
    refine congrArg _ (funext fun a => Eq.trans ?_ (ih _ (fun i => φ i.succ) _))
    exact congrArg _ (funext fun v => congrArg F (funext fun k => k.cases rfl fun _ => rfl))

theorem places {In : α → Prop} {a₀ : α} (h₀ : In a₀) (ν : PMF α) (F : ℝ≥0∞) (μ : Fin n → PMF α) (w : (Fin n → α) → ℝ≥0∞)
    (inside : ∀ k, ∀ t ∈ (μ k).support, In t)
    (one : ∀ y, (∀ k, In (y k)) → ∀ k,
      avg (μ k) (fun t => w (update y k t)) ≤ F * avg ν fun t => if In t then w (update y k t) else 0) :
    avg (each n μ) w ≤ F ^ n * avg (each n fun _ => ν) fun y => if ∀ k, In (y k) then w y else 0 := by
  induction n with
  | zero =>
    simp only [IsEmpty.forall_iff, if_true, pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    have box {t} {y : Fin n → α} (ht : In t) (hy : ∀ k, In (y k)) (k) : In (Fin.cons (α := fun _ => α) t y k) := k.cases ht hy
    rw [avg_each, avg_each]
    refine (avg_on fun t ht => ih _ _ (fun k => inside k.succ) fun y hy k => ?_).trans ?_
    · simpa only [Fin.cons_update] using one _ (box (inside 0 t ht) hy) k.succ
    · rw [avg_scale, avg_comm, pow_succ, mul_assoc, avg_comm ν, ← avg_scale _ F]
      refine mul_le_mul_right (avg_mono _ fun y => ?_) _
      by_cases hy : ∀ k, In (y k)
      · have := one _ (box h₀ hy) 0
        simp only [Fin.update_cons_zero] at this
        simp only [if_pos hy]
        refine this.trans (mul_le_mul_right (avg_mono _ fun t => ?_) _)
        split_ifs with ht all
        exacts [le_rfl, (all (box ht hy)).elim, zero_le, zero_le]
      · simp only [if_neg hy]; exact (avg_const ..).trans_le zero_le

theorem avg_rounding (a : Fin 128 → ℝ) (F) :
    avg ((roundedGamma a).map fun γ k => γ k - a k) F = avg (each 128 fun k => off (a k)) F :=
  (avg_map ..).trans (avg_each_map (fun k => noisyRound (a k)) (fun k z => (z : ℝ) - a k) F)
theorem normal_eq (bits : ℕ) : gridGaussian bits = each 128 fun _ => grid bits :=
  congrArg (each 128) (funext fun _ => PMF.map_comp ..)
theorem off_inside {a t : ℝ} (h : t ∈ (off a).support) : |t| ≤ 27 := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  by_contra far
  rw [PMF.mem_support_iff, cut_apply, kept, if_neg far] at hz
  simp at hz

def Box (y : Fin 128 → ℝ) : Prop := ∀ k, |y k| ≤ 43
theorem Box.update {y} (h : Box y) (k) {t : ℝ} (ht : |t| ≤ 43) : Box (_root_.Function.update y k t) := fun i => by
  by_cases e : i = k
  · rw [e, update_self]; exact ht
  · rw [update_of_ne e]; exact h i
def Curved (H ε : ℝ) (w : (Fin 128 → ℝ) → ℝ≥0∞) : Prop := ∃ f : (Fin 128 → ℝ) → ℝ, ∀ y, Box y →
  w y = .ofReal (f y) ∧ ∀ k, Between (fun t => f (update y k t)) H ε
theorem Curved.ratio {w} (h : Curved 0.13 1.7e-8 w) {bits : ℕ} (hb : 11 ≤ bits) (a : Fin 128 → ℝ) :
    avg ((roundedGamma a).map fun γ k => γ k - a k) w ≤ .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian bits) w := by
  obtain ⟨f, hf⟩ := h
  rw [avg_rounding, normal_eq]
  refine (places (In := fun t : ℝ => |t| ≤ 43) (a₀ := 0) (by norm_num) (grid bits) (.ofReal (1 + 5e-7)) _ w
    (fun k t ht => (off_inside ht).trans (by norm_num)) fun y hy k => ?_).trans (mul_le_mul' ?_ (avg_mono _ fun y => ?_))
  · refine (avg_on fun t ht => (hf _ (Box.update hy k ((off_inside ht).trans (by norm_num)))).1.le).trans
      ((line ((hf y hy).2 k) hb _).trans (mul_le_mul_right (avg_mono _ fun t => ?_) _))
    split_ifs with ht
    exacts [(hf _ (Box.update hy k ht)).1.ge, le_rfl]
  · rw [← ENNReal.ofReal_pow (by norm_num), Real.rpow_def_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by norm_num)
      ((add_comm ..).trans_le (Real.add_one_le_exp 5e-7)) 128).trans ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := Real.log_two_gt_d9
    push_cast; linarith
  · split_ifs
    exacts [le_rfl, zero_le]
end Graupel.Proof.Gamma

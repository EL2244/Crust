import Rejected.Roots
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Ntt
def ev (a : Poly) : Poly := fun s => ∑ t : Fin 256, a t * root s ^ t.val
def syn (d : Poly) : Poly := fun i => synth d i.val

theorem nega_sum (a : Poly) (x : Zq) (hx : x ^ 256 = -1) (j : Fin 256) :
    ∑ i : Fin 256, nega a i j * x ^ i.val = (∑ t : Fin 256, a t * x ^ t.val) * x ^ j.val := by
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight j)]
  refine sum_congr rfl fun t _ => ?_
  have ht := t.isLt; have hj := j.isLt
  show nega a (t + j) j * x ^ (t + j).val = _
  unfold nega
  rw [add_sub_cancel_right]
  have hv : (t + j).val = (t.val + j.val) % 256 := Fin.val_add t j
  split_ifs with h
  · have h' : j.val ≤ (t + j).val := h
    have : (t + j).val = t.val + j.val := by omega
    rw [this, pow_add]; ring
  · have h' : ¬ j.val ≤ (t + j).val := h
    have : t.val + j.val = (t + j).val + 256 := by omega
    rw [mul_assoc (a t), ← pow_add, this, pow_add, hx]; ring

theorem syn_injective : Function.Injective syn := by
  intro d d' h
  have := vandermonde univ root (fun s => d s - d' s) (fun s _ t _ h => root_injective h) (by
    intro t ht
    have ht' : t < 256 := by simpa using ht
    have h1 := congrFun h ⟨t, ht'⟩
    unfold syn synth at h1
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 h1)
  funext s
  exact sub_eq_zero.1 (this s (mem_univ _))

theorem syn_bijective : Function.Bijective syn := Finite.injective_iff_bijective.1 syn_injective

theorem ev_injective : Function.Injective ev := by
  intro a a' h
  have := vandermonde univ (fun t : Fin 256 => zeta ^ (2 * t.val)) (fun t => (a t - a' t) * zeta ^ t.val)
    (fun s _ t _ h => by
      have hs := s.isLt; have ht := t.isLt
      have := Roots.zeta_pow_inj (by omega) (by omega) h
      exact Fin.ext (by omega)) (by
    intro s hs
    have hs' : s < 256 := by simpa using hs
    have h1 := congrFun h ⟨s, hs'⟩
    unfold ev root at h1
    have h2 := sub_eq_zero.2 h1
    rw [← sum_sub_distrib] at h2
    rw [← h2]
    refine sum_congr rfl fun t _ => ?_
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← sub_mul]
    have : t.val + 2 * t.val * s = (2 * s + 1) * t.val := by ring
    rw [this])
  funext t
  have h3 := this t (mem_univ _)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (pow_ne_zero _ Roots.zeta_ne_zero))

def Phi {k : ℕ} (c : Fin k → Poly) : Vec k := fun ri => syn (c ri.1) ri.2

theorem Phi_bijective (k : ℕ) : Function.Bijective (Phi (k := k)) := by
  constructor
  · intro c c' h
    funext r
    apply syn_injective
    funext i
    exact congrFun h (r, i)
  · intro κ
    choose f hf using syn_bijective.2
    exact ⟨fun r => f (fun i => κ (r, i)), by funext ri; unfold Phi; rw [hf]⟩

theorem Phi_zero (k : ℕ) : Phi (0 : Fin k → Poly) = 0 := by
  funext ri; simp [Phi, syn, synth]

def lin {k : ℕ} (c x : Fin k → Poly) : Poly := fun s => ∑ r, x r s * c r s

theorem app_Phi {k l : ℕ} (A : Mat k l) (c : Fin k → Poly) :
    app (fun i j => flat A j i) (Phi c) = Phi (fun col => lin c (fun r => ev (A r col))) := by
  funext cj
  obtain ⟨col, j⟩ := cj
  unfold app flat Phi syn synth lin
  simp only []
  rw [Fintype.sum_prod_type]
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun (s : Fin 256) (r : Fin k) => ev (A r col) s * c r s * root s ^ j.val)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have := nega_sum (A r col) (root s) (root_pow_256 s) j
  calc ∑ i : Fin 256, nega (A r col) i j * (c r s * root s ^ i.val)
      = c r s * ∑ i : Fin 256, nega (A r col) i j * root s ^ i.val := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [this]; unfold ev; ring

def Wp (a : ℝ) (d : Poly) : ℝ := ∏ i : Fin 256, w a (synth d i)

theorem W_Phi {k : ℕ} (a : ℝ) (c : Fin k → Poly) : W a (Phi c) = ∏ r, Wp a (c r) := by
  unfold W Wp
  rw [Fintype.prod_prod_type]; rfl

theorem Wp_nonneg {a : ℝ} (ha : 0 < a) (d : Poly) : 0 ≤ Wp a d := prod_nonneg fun _ _ => w_nonneg ha _
theorem Wp_zero (a : ℝ) : Wp a 0 = 1 := by simp [Wp, synth, w_zero]
end Ntt

end
end Rejected

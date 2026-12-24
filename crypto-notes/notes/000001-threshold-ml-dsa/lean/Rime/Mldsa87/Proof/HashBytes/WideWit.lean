import Rime.Mldsa87.Proof.HashBytes.CtlSpec
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Finset Function Shared.Games Common
theorem zeta_half (i : Fin 256) : zeta i ^ 256 = -1 := by
  have h : (1753 : Fq) ^ 256 = -1 := by decide +kernel
  rw [zeta, ← pow_mul, mul_comm, pow_mul, h, pow_succ, pow_mul]; simp
theorem tied : Tied := by
  refine ⟨by decide +kernel, fun a v => funext fun i => ?_⟩
  simp only [ntt_form, ringMul, Pi.mul_apply, sum_mul]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j e : Fin 256 => a j * zeta i ^ j.val * (v (finProdFinEquiv (0, e)) * zeta i ^ e.val))]
  refine sum_congr rfl fun e _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight e) _ _ fun k => ?_
  simp only [Equiv.subRight_apply]
  split_ifs with h
  · have : k.val = (k - e).val + e.val := by rw [Fin.sub_val_of_le h]; have := Fin.le_def.1 h; omega
    conv_lhs => rw [this, pow_add]
    ring
  · have : (k - e).val + e.val = k.val + 256 := by
      have := Fin.lt_def.1 (not_le.1 h); rw [Fin.sub_def]; simp only; omega
    have z : zeta i ^ (k - e).val * zeta i ^ e.val = -zeta i ^ k.val := by rw [← pow_add, this, pow_add, zeta_half]; ring
    linear_combination -(a (k - e) * v (finProdFinEquiv (0, e))) * z
theorem needed : Needed := by
  have t : taken (fun _ => 255) = [] := by decide +kernel
  refine ⟨⟨fun _ => 255, by rw [t]; decide, (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _), fun h => ?_⟩,
    fun x y h => ?_⟩
  · have f : fill 1 (fun _ => 255) = fun _ => 255 := by
      funext i; simp only [fill]; split_ifs with c
      · exact absurd c.2 (by simp [triple, byte, q])
      all_goals first | rfl | exact absurd c.2 (by simp [triple, byte, q])
    have := congrFun h 0
    rw [f] at this; simp only [rej_form, t] at this
    exact absurd this (by decide +kernel)
  · have : triple x = triple y := funext fun j => by
      have a := h ⟨3 * j + (0 : Fin 3), by omega⟩; have b := h ⟨3 * j + (1 : Fin 3), by omega⟩; have c := h ⟨3 * j + (2 : Fin 3), by omega⟩
      rw [if_neg (by simp)] at a; rw [if_neg (by simp)] at b; rw [if_pos (by simp)] at c
      simp only [triple, byte, a, b, c]
    (rewrite [rej_fun]; beta_reduce; unfold taken); rw [this]
end Rime.Mldsa87.Wide

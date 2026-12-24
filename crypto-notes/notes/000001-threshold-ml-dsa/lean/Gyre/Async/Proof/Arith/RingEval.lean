import Gyre.Async.Statement.Circuit.Base
import Common.Regularity.Proof.Ring
open Common Common.Regularity.Ring

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

variable {n : ℕ}

namespace Ring

theorem ev_ringMul {x : Fq} (hx : x ^ 256 = -1) (a : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) :
    ev x (fun k => ringMul a v j k) = ev x a * ev x (elt v j) := by
  simp only [ev, ringMul, sum_mul, smul_eq_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => a m * x ^ (m : ℕ) * (elt v j e * x ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, elt]
  rw [mul_right_comm, shift_pow hx]
  ring

theorem ev_elt_app {x : Fq} (hx : x ^ 256 = -1) (A : Mat) (v : Vec 5 Fq) (r : Fin 6) :
    ev x (elt (A.app v) r) = ∑ j, ev x (A r j) * ev x (elt v j) := by
  have : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
    funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]
  rw [this, ev_sum]
  exact sum_congr rfl fun j _ => ev_ringMul hx _ v j

theorem ev_elt_scale {x : Fq} (hx : x ^ 256 = -1) (c : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) :
    ev x (elt (scale c v) j) = ev x c * ev x (elt v j) := by
  have : elt (scale c v) j = fun k => ringMul c v j k := by
    funext k; simp only [elt, scale, divNat_pair, modNat_pair]
  rw [this, ev_ringMul hx]

theorem app_scale (A : Mat) (c : Fin 256 → Fq) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_ev fun r i => ?_
  simp only [ev_elt_app (rt_pow i), ev_elt_scale (rt_pow i), mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Ring
end Gyre.Async.Arith

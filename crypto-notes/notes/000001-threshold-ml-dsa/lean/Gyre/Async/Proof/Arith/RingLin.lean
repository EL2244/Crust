import Gyre.Async.Statement.Circuit.Base
open Common

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

variable {S : Type} [AddCommGroup S] [Module Fq S] {n : ℕ}

namespace Ring

def ringMulL (a : Fin 256 → Fq) (j : Fin n) (k : Fin 256) : Vec n S →ₗ[Fq] S where
  toFun v := ringMul a v j k
  map_add' v w := by simp only [ringMul, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' r v := by
    simp only [ringMul, Pi.smul_apply, smul_sum, RingHom.id_apply, smul_smul, mul_comm]

def appL (A : Mat) : Vec 5 S →ₗ[Fq] Vec 6 S where
  toFun v := A.app v
  map_add' v w := by
    funext c; simp only [Mat.app, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (ringMulL (A c.divNat j) j c.modNat).map_add v w
  map_smul' r v := by
    funext c; simp only [Mat.app, Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun j _ => (ringMulL (A c.divNat j) j c.modNat).map_smul r v

def scaleL (c : Fin 256 → Fq) : Vec n S →ₗ[Fq] Vec n S where
  toFun v := scale c v
  map_add' v w := by funext i; exact (ringMulL c i.divNat i.modNat).map_add v w
  map_smul' r v := by funext i; exact (ringMulL c i.divNat i.modNat).map_smul r v

theorem ringMul_left_add (a b : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringMul (a + b) v j k = ringMul a v j k + ringMul b v j k := by
  simp only [ringMul, Pi.add_apply, ← sum_add_distrib, ← add_smul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [add_comm]

theorem ringMul_left_smul (r : Fq) (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringMul (r • a) v j k = r • ringMul a v j k := by
  simp only [ringMul, Pi.smul_apply, smul_sum, smul_smul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [smul_eq_mul]

def appLeftL (v : Vec 5 S) : Mat →ₗ[Fq] Vec 6 S where
  toFun A := A.app v
  map_add' A B := by
    funext c; simp only [Mat.app, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => ringMul_left_add _ _ v j c.modNat
  map_smul' r A := by
    funext c; simp only [Mat.app, Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun j _ => ringMul_left_smul r _ v j c.modNat

end Ring

open Gyre.Async.Arith.Ring

@[simp] theorem app_add (A : Mat) (v w : Vec 5 S) : A.app (v + w) = A.app v + A.app w := (appL A).map_add v w
@[simp] theorem app_sub (A : Mat) (v w : Vec 5 S) : A.app (v - w) = A.app v - A.app w := (appL A).map_sub v w
@[simp] theorem app_zero (A : Mat) : A.app (0 : Vec 5 S) = 0 := (appL A).map_zero

@[simp] theorem zero_app (v : Vec 5 S) : Mat.app 0 v = 0 := (appLeftL v).map_zero

@[simp] theorem scale_add (c : Fin 256 → Fq) (v w : Vec n S) : scale c (v + w) = scale c v + scale c w :=
  (scaleL c).map_add v w
@[simp] theorem scale_sub (c : Fin 256 → Fq) (v w : Vec n S) : scale c (v - w) = scale c v - scale c w :=
  (scaleL c).map_sub v w

end Gyre.Async.Arith

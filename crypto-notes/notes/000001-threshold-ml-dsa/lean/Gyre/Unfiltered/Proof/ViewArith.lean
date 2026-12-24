import Gyre.Unfiltered.Proof.Base1
open Common

noncomputable section
namespace Gyre.Unfiltered.Views
open Classical Finset

variable {n : ℕ}

theorem ringMul_add (a : Fin 256 → Fq) (v w : Vec n Fq) (j : Fin n) (k : Fin 256) :
    ringMul a (v + w) j k = ringMul a v j k + ringMul a w j k := by
  simp only [ringMul, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem scale_add (c : Fin 256 → Fq) (v w : Vec n Fq) : scale c (v + w) = scale c v + scale c w :=
  funext fun _ => ringMul_add ..

theorem scale_zero (c : Fin 256 → Fq) : scale c (0 : Vec n Fq) = 0 := by
  funext i
  simp only [scale, ringMul, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

theorem app_add (A : Mat) (v w : Vec 5 Fq) : A.app (v + w) = A.app v + A.app w := by
  funext c
  simp only [Mat.app, ringMul_add, Finset.sum_add_distrib, Pi.add_apply]

theorem size_le {v : Fin n → Fq} {β : ℕ} (h : infNorm v ≤ β) (i : Fin n) : (v i).valMinAbs.natAbs ≤ β :=
  (Finset.le_sup (f := fun i => (v i).valMinAbs.natAbs) (Finset.mem_univ i)).trans h

theorem infNorm_box {v : Vec n Fq} (h : Leaf (box n (-4) 8) v) : infNorm v ≤ 4 := by
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨m, h1, h2, h3⟩ := leaf_box h i
  have : (v i).valMinAbs = m := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨h3, ?_⟩
    simp only [Set.mem_Ioc, q]
    omega
  omega

theorem dvd_of_cast {a b : ℤ} (h : (a : Fq) = b) : (8380417 : ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h

def PsiStep (β : ℕ) : Prop := ∀ xi v : Fq, v.valMinAbs.natAbs ≤ 196 →
  8 * β ≤ (xi + 8 • v).val → (xi + 8 • v).val < q - 8 * β →
  (((xi + 8 • v).val / 8 : ℕ) : Fq) = ((xi.val / 8 : ℕ) : Fq) + v

theorem psiStep : PsiStep 196 := by
  intro xi v hv h1 h2
  have hx : xi.val < 8380417 := ZMod.val_lt xi
  have hc : ((((xi + 8 • v).val : ℕ) : ℤ) : Fq) = ((xi.val + 8 * v.valMinAbs : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  obtain ⟨k, hk⟩ := dvd_of_cast hc
  have he : (((xi + 8 • v).val / 8 : ℕ) : ℤ) = (xi.val / 8 : ℕ) + v.valMinAbs := by
    simp only [q] at h2
    omega
  have := congrArg (Int.cast : ℤ → Fq) he
  rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.coe_valMinAbs] at this

theorem lift_cast (d x : Fq) : ((lift d x : ℤ) : Fq) = x := by
  rw [lift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]

theorem lift_add (d x w : Fq) (m : ℤ) (hm : (m : Fq) = w) (h1 : off d ≤ lift d x + m) (h2 : lift d x + m < off d + q) :
    lift d (x + w) = lift d x + m := by
  have hb : (x + w - off d : Fq).val < 8380417 := ZMod.val_lt _
  have hc : ((lift d (x + w) : ℤ) : Fq) = ((lift d x + m : ℤ) : Fq) := by
    rw [Int.cast_add, lift_cast, lift_cast, hm]
  obtain ⟨k, hk⟩ := dvd_of_cast hc
  simp only [lift, q] at *
  omega

def LiftStep (β : ℕ) : Prop := ∀ d psi' v : Fq, v.valMinAbs.natAbs ≤ 196 →
  off d + 16 * β ≤ lift d psi' → lift d psi' < off d + q - 16 * β →
  (lift d (psi' + 16 • v) : ZMod 16) = lift d psi'

theorem liftStep : LiftStep 196 := by
  intro d psi' v hv h1 h2
  rw [lift_add d psi' (16 • v) (16 * v.valMinAbs) (by push_cast; simp) (by omega) (by omega)]
  push_cast
  have : (16 : ZMod 16) = 0 := rfl
  rw [this, zero_mul, add_zero]

end Gyre.Unfiltered.Views

import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Box.GateTry
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games
open Shared.Gauss (Chal)
variable {ι : Type} {P : Finset ι} {n : ℕ}

theorem sum_val_lt (hP : #P ≤ 128) (v : ι → ZMod (2 ^ 14)) : ∑ j ∈ P, (v j).val < 2 ^ 21 := by
  have b : ∑ j ∈ P, (v j).val ≤ #P * (2 ^ 14 - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (ZMod.val_lt _)
  have := Nat.mul_le_mul_right (2 ^ 14 - 1) hP
  omega
theorem unpack_sum (hP : #P ≤ 128) (v : ι → Digits) : unpack (∑ j ∈ P, pack (v j)) = ∑ j ∈ P, v j := by
  funext k
  have hk := k.2
  set a := ∑ j ∈ P, (v j ⟨2 * (k / 2), by omega⟩).val with ha
  set b := ∑ j ∈ P, (v j ⟨2 * (k / 2) + 1, by omega⟩).val with hb
  have la : a < 2 ^ 21 := sum_val_lt hP _
  have lb : b < 2 ^ 21 := sum_val_lt hP _
  have e : ((∑ j ∈ P, pack (v j)) ⟨k / 2, by omega⟩).val = a + 2 ^ 21 * b := by
    rw [← ZMod.val_cast_of_lt (n := Moulin.P) (a := a + 2 ^ 21 * b) (by unfold Moulin.P; omega)]
    simp only [ha, hb, Finset.sum_apply, pack, sum_add_distrib, ← mul_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_pow, Nat.cast_ofNat]
  have back (i : Fin (6 * 256)) : ((∑ j ∈ P, (v j i).val : ℕ) : ZMod (2 ^ 14)) = (∑ j ∈ P, v j) i := by
    rw [Nat.cast_sum, Finset.sum_apply]; exact sum_congr rfl fun j _ => ZMod.natCast_zmod_val _
  simp only [unpack, e]
  split_ifs with u
  · have z : ((2 ^ 21 : ℕ) : ZMod (2 ^ 14)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 2 (by norm_num))
    rw [Nat.cast_add, Nat.cast_mul, z, zero_mul, add_zero, ha, back]
    exact congrArg _ (Fin.ext (by simp only; omega))
  · rw [show (a + 2 ^ 21 * b) / 2 ^ 21 = b by omega, hb, back]
    exact congrArg _ (Fin.ext (by simp only; omega))

def lifted (r : Proof.Row) (x : Both Fp) : Both Fp := (-((q : Fp) * r.lift1) • x.1, -((q : Fp) * r.lift2) • x.2)
theorem modP_add (x y : Pair) : modP (x + y) = modP x + modP y :=
  Prod.ext (funext fun _ => Int.cast_add _ _) (funext fun _ => Int.cast_add _ _)
theorem modP_sum (y : ι → Pair) : modP (∑ j ∈ P, y j) = ∑ j ∈ P, modP (y j) :=
  map_sum (AddMonoidHom.mk' modP modP_add) y P
theorem modP_part (r : Proof.Row) (x : Both Fp) (d : Pair) : modP (d + residue r x d) = lifted r x :=
  Prod.ext (funext fun k => by simp [modP, residue, lifted]) (funext fun k => by simp [modP, residue, lifted])
theorem modP_residue (r : Proof.Row) (x : Both Fp) : modP (residue r x 0) = lifted r x := by
  rw [← modP_part r x 0, zero_add]
theorem lifted_add (r : Proof.Row) (x y : Both Fp) : lifted r (x + y) = lifted r x + lifted r y :=
  Prod.ext (smul_add _ _ _) (smul_add _ _ _)
theorem nonce_add (a b : TestMask → Fp) : nonce (a + b) = nonce a + nonce b := by
  rw [← sub_eq_iff_eq_add, ← Gate.nonce_sub, add_sub_cancel_right]
theorem parts_sum {r : Proof.Row} {mask : ι → TestMask → Fp} {tie : TestMask → Fp} {m x gn gr}
    (e : ∑ j ∈ P, mask j + tie = gateOn r m x gn gr) (d : ι → Pair) :
    modP (∑ j ∈ P, (d j + residue r (nonce (mask j)) (d j)) + residue r (nonce tie) 0) = modP (residue r (modP x) 0) := by
  let L : (TestMask → Fp) →+ Both Fp := .mk' (fun a => lifted r (nonce a)) fun a b => by rw [nonce_add, lifted_add]
  rw [modP_add, modP_sum, modP_residue, modP_residue, ← Gate.nonce_gateOn inverts r m x gn gr, ← e]
  simp only [modP_part]
  exact ((map_add L _ _).trans (congrArg (· + _) (map_sum L mask P))).symm

theorem scale_sum {F : Type} [CommRing F] (c : Chal) (v : ι → Vec n F) : scale c (∑ j ∈ P, v j) = ∑ j ∈ P, scale c (v j) :=
  map_sum (AddMonoidHom.mk' (scale c) (scale_add c)) v P
theorem sum_answered (hP : #P ≤ 128) (y1 ks : ι → Vec 5 Fq) (c : Chal) :
    (fun i => (((∑ j ∈ P, answered (y1 j) (ks j) c) i).val : Fq)) = ∑ j ∈ P, y1 j + scale c (∑ j ∈ P, ks j) := by
  funext i
  have b : ∑ j ∈ P, ((y1 j + scale c (ks j)) i).val < Moulin.P :=
    (sum_le_card_nsmul _ _ q fun j _ => (ZMod.val_lt _).le).trans_lt ((Nat.mul_le_mul_right q hP).trans_lt (by norm_num))
  simp only [answered, Finset.sum_apply, ← Nat.cast_sum]
  rw [ZMod.val_cast_of_lt b, scale_sum, ← sum_add_distrib, Finset.sum_apply, Nat.cast_sum]
  exact sum_congr rfl fun j _ => ZMod.natCast_zmod_val _
theorem modq_add (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := funext fun _ => Int.cast_add _ _
theorem modq_sum (v : ι → Vec n ℤ) : modq (∑ j ∈ P, v j) = ∑ j ∈ P, modq (v j) :=
  map_sum (AddMonoidHom.mk' modq modq_add) v P
theorem z_equation (A : Mat) (k Y : Pair) (c : Chal) (y' : Vec 5 Fq) :
    A.app (modq Y.1 + scale c (modq k.1) + y') - scale c (Common.image A k) =
      Common.image A Y + A.app y' - modq Y.2 - scale c (modq k.2) := by
  unfold Common.image
  rw [app_add, app_add, app_scale, scale_add]
  abel
end MoulinUnaided.Box.Calm

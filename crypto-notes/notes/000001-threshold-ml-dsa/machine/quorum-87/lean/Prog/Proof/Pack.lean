import Prog.Proof.Arith
import Prog.Code.Pack
import Prog.Math.Pack
import Prog.Math.Big
/-! Contracts of packing. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem two_pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
theorem shift_lt {x y a b : Nat} (hx : x < 2 ^ a) (hy : y ≤ b) : x * 2 ^ y < 2 ^ (a + b) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)) (Nat.mul_le_mul_left _ (two_pow_le hy))
theorem next_byte {x B p : Nat} (h : x = B / 2 ^ (8 * p)) : x / 2 ^ 8 = B / 2 ^ (8 * (p + 1)) := by
  rw [h, Pm.div_step]; rfl

theorem pack.spec (o a : Vec) (c : Nat) (hc : c ≤ 32) (hn : a.size ≤ 3840) (hs : 8 * o.size = c * a.size) (ha : Bnd a (2 ^ c)) :
    Code.pack.Does O [c] [o, a] fun _ out => (out 0).toList = Spec.pack c a.size (rd a) := by
  have e8 : (2 : Nat) ^ 3 = 8 := rfl
  vc_start
  vc
  vc_for acc = Pm.big c (rd a) i / 2 ^ (8 * (i * c / 8)) ∧
    ∀ t, t < i * c / 8 → rd o t = Pm.big c (rd a) a.size / 2 ^ (8 * t) % 256
  · exact ⟨by simp [*, Pm.big], fun t ht => by omega⟩
  · have e1 : (i + 1) * c = i * c + c := Nat.succ_mul ..
    have e2 : (i + 1) * c ≤ c * a.size := by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_right _ hi_i
    have b0 : acc < 2 ^ 8 := inv.1 ▸ Pm.big_div_lt (fun j _ => ha j) (by omega)
    have b1 : rd a i * 2 ^ (i * c % 2 ^ 3) < 2 ^ (32 + 7) :=
      shift_lt (Nat.lt_of_lt_of_le (ha i) (two_pow_le hc)) (by omega)
    obtain ⟨ia, io⟩ := inv
    vc
    vc_for acc = Pm.big c (rd a) (i + 1) / 2 ^ (8 * p) ∧
      ∀ t, t < p → rd o t = Pm.big c (rd a) a.size / 2 ^ (8 * t) % 256
    · rw [e8] at *
      exact ⟨by rw [hacc, ia, Pm.pack_step], io⟩
    · vc
      refine ⟨hacc.trans (next_byte inv.1), fun t ht => ?_⟩
      rw [rd_wr]; split
      · next h => rw [h.1, inv.1]; exact Pm.pack_byte hi_i (by omega)
      · exact inv.2 t (by omega)
    · vc
      exact inv
  · vc
    rw [Pm.pack_eq_of_lt (m := o.size) (by omega) fun j _ => ha j]
    refine Is.toList ⟨rfl, fun t ht => inv.2 t ?_⟩
    rw [Nat.mul_comm]; omega

theorem unpack.spec (a o : Vec) (c : Nat) (hc : c ≤ 32) (hn : a.size ≤ 3840) (hs : 8 * o.size = c * a.size) (ho : Bnd o 256) :
    Code.unpack.Does O [c] [a, o] fun _ out => Is (out 0) a.size (Spec.unpack c o.toList 0) ∧ Bnd (out 0) (2 ^ c) := by
  have e8 : (2 : Nat) ^ 3 = 8 := rfl
  have U := Pm.unpack_eq_of_lt (c := c) (b := o.toList) (g := rd o) (m := o.size) length_toList' (fun _ _ => getD_toList)
    fun j _ => ho j
  have c32 : 2 ^ c ≤ 2 ^ 32 := two_pow_le hc
  have c0 : 0 < 2 ^ c := Nat.two_pow_pos _
  vc_start
  vc
  vc_for acc = Pm.big 8 (rd o) ((i * c + 7) / 8) / 2 ^ (i * c) ∧ ∀ t, t < i → rd a t = Spec.unpack c o.toList 0 t
  · exact ⟨by simp [*, Pm.big], fun t ht => by omega⟩
  · have e1 : (i + 1) * c = i * c + c := Nat.succ_mul ..
    have e2 : (i + 1) * c ≤ 8 * o.size := by rw [hs, Nat.mul_comm c]; exact Nat.mul_le_mul_right _ hi_i
    obtain ⟨ia, io⟩ := inv
    vc_for acc = Pm.big 8 (rd o) p / 2 ^ (i * c)
    · exact ia
    · have b0 : acc < 2 ^ 40 := inv ▸ Pm.big_div_lt (fun j _ => ho j) (by omega)
      have b1 : rd o p * 2 ^ (8 * p - i * c) < 2 ^ (8 + 40) := shift_lt (ho p) (by omega)
      vc
      rw [hacc, inv, Pm.unpack_step (by omega)]
    · have d : acc % 2 ^ c = Spec.unpack c o.toList 0 i := by
        rw [U, inv]; exact Pm.unpack_digit (by omega) (by omega)
      have m : acc &&& 2 ^ c - 1 = acc % 2 ^ c := Nat.and_two_pow_sub_one_eq_mod ..
      have l : acc % 2 ^ c < 2 ^ c := Nat.mod_lt _ c0
      vc
      refine ⟨by rw [hacc, inv, Pm.div_step, ← e1], fun t ht => ?_⟩
      rw [rd_wr]; split
      · next h => rw [h.1, ← d]; first | rfl | exact m | (simp only [Nat.one_mul]; exact m)
      · exact io t (by omega)
    all_goals omega
  · vc
    have h : Is a _ (Spec.unpack c o.toList 0) := ⟨sz_a, inv.2⟩
    exact ⟨h, h.bnd c0 fun k _ => Pm.unpack_lt ..⟩

end Threshold.Code

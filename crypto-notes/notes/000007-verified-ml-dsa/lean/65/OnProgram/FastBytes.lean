import OnProgram.FastArith
import Routines.Proof.Pack
/-! Unpacking for fixed widths. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem big_le (o : Vec) (p m : Nat) : Pm.big 8 (rd o) (p + m) = Pm.big 8 (rd o) p + Num.le o.toList p m * 2 ^ (p * 8) := by
  induction m with
  | zero => simp [Num.le]
  | succ m ih =>
    rw [← Nat.add_assoc, Pm.big_succ, ih, le_step, getD_toList, Nat.add_mul (Num.le _ _ _), Nat.mul_assoc, show 256 = 2 ^ 8 from rfl,
      ← Nat.pow_mul, ← Nat.pow_add, show 8 * m + p * 8 = (p + m) * 8 by omega, Nat.add_assoc]
/-- Value i is read from the m bytes from place p on. -/
theorem window {o : Vec} (ho : Bnd o 256) (c i p m s : Nat) (hp : p + m ≤ o.size) (hs : i * c = p * 8 + s) (hm : s + c ≤ 8 * m) :
    Spec.unpack c o.toList 0 i = Num.le o.toList p m / 2 ^ s % 2 ^ c := by
  rw [Pm.unpack_eq_of_lt (c := c) (b := o.toList) (g := rd o) (m := o.size) length_toList' (fun _ _ => getD_toList) fun j _ => ho j,
    Pm.big_stable hp (by omega), big_le, hs, ← Pm.div_step, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Pm.big_lt fun j _ => ho j), Nat.zero_add]
attribute [local irreducible] Spec.unpack Num.le
theorem unpack20.spec (a o : Vec) (hn : a.size ≤ 2816) (hs : 8 * o.size = 20 * a.size) (ho : Bnd o 256) :
    unpack20.Does O [] [a, o] fun _ out => Is (out 0) a.size (Spec.unpack 20 o.toList 0) ∧ Bnd (out 0) (2 ^ 20) := by
  vc_start
  vc_for Fill a a₀ (Spec.unpack 20 o.toList 0) (2 * i)
  · exact Fill.start
  · have w0 := window ho 20 (2 * i) (5 * i) 4 0 (by omega) (by omega) (by omega)
    have w1 := window ho 20 (2 * i + 1) (5 * i + 1) 4 12 (by omega) (by omega) (by omega)
    vc
    rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
    refine Fill.cast (Fill.wr (Fill.wr (inv) (by omega) ?_) (by simp only [size_wr]; omega) ?_) (by omega)
    all_goals omega
  · vc
    exact ⟨(inv.cast (by omega)).is (by omega), (inv.is (by omega)).bnd (by decide) fun _ _ => Pm.unpack_lt ..⟩
theorem unpack4.spec (a o : Vec) (hn : a.size ≤ 2816) (hs : 8 * o.size = 4 * a.size) (ho : Bnd o 256) :
    unpack4.Does O [] [a, o] fun _ out => Is (out 0) a.size (Spec.unpack 4 o.toList 0) ∧ Bnd (out 0) (2 ^ 4) := by
  vc_start
  vc_for Fill a a₀ (Spec.unpack 4 o.toList 0) (2 * i)
  · exact Fill.start
  · have w0 := window ho 4 (2 * i) (i) 1 0 (by omega) (by omega) (by omega)
    have w1 := window ho 4 (2 * i + 1) (i) 1 4 (by omega) (by omega) (by omega)
    vc
    have e : Num.le o.toList i 1 = rd o i := by rw [le_step, Nat.add_zero, getD_toList]; unfold Num.le; omega
    have := ho i
    refine Fill.cast (Fill.wr (Fill.wr (inv) (by omega) ?_) (by simp only [size_wr]; omega) ?_) (by omega)
    all_goals omega
  · vc
    exact ⟨(inv.cast (by omega)).is (by omega), (inv.is (by omega)).bnd (by decide) fun _ _ => Pm.unpack_lt ..⟩
theorem unpack10.spec (a o : Vec) (hn : a.size ≤ 2816) (hs : 8 * o.size = 10 * a.size) (ho : Bnd o 256) :
    unpack10.Does O [] [a, o] fun _ out => Is (out 0) a.size (Spec.unpack 10 o.toList 0) ∧ Bnd (out 0) (2 ^ 10) := by
  vc_start
  vc_for Fill a a₀ (Spec.unpack 10 o.toList 0) (4 * i)
  · exact Fill.start
  · have w0 := window ho 10 (4 * i) (5 * i) 4 0 (by omega) (by omega) (by omega)
    have w1 := window ho 10 (4 * i + 1) (5 * i) 4 10 (by omega) (by omega) (by omega)
    have w2 := window ho 10 (4 * i + 2) (5 * i) 4 20 (by omega) (by omega) (by omega)
    have w3 := window ho 10 (4 * i + 3) (5 * i + 1) 4 22 (by omega) (by omega) (by omega)
    vc
    rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
    refine Fill.cast (Fill.wr (Fill.wr (Fill.wr (Fill.wr (inv) (by omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by omega)
    all_goals omega
  · vc
    exact ⟨(inv.cast (by omega)).is (by omega), (inv.is (by omega)).bnd (by decide) fun _ _ => Pm.unpack_lt ..⟩
theorem unpack13.spec (a o : Vec) (hn : a.size ≤ 2816) (hs : 8 * o.size = 13 * a.size) (ho : Bnd o 256) :
    unpack13.Does O [] [a, o] fun _ out => Is (out 0) a.size (Spec.unpack 13 o.toList 0) ∧ Bnd (out 0) (2 ^ 13) := by
  vc_start
  vc_for Fill a a₀ (Spec.unpack 13 o.toList 0) (8 * i)
  · exact Fill.start
  · have w0 := window ho 13 (8 * i) (13 * i) 8 0 (by omega) (by omega) (by omega)
    have w1 := window ho 13 (8 * i + 1) (13 * i) 8 13 (by omega) (by omega) (by omega)
    have w2 := window ho 13 (8 * i + 2) (13 * i) 8 26 (by omega) (by omega) (by omega)
    have w3 := window ho 13 (8 * i + 3) (13 * i) 8 39 (by omega) (by omega) (by omega)
    have w4 := window ho 13 (8 * i + 4) (13 * i + 5) 8 12 (by omega) (by omega) (by omega)
    have w5 := window ho 13 (8 * i + 5) (13 * i + 5) 8 25 (by omega) (by omega) (by omega)
    have w6 := window ho 13 (8 * i + 6) (13 * i + 5) 8 38 (by omega) (by omega) (by omega)
    have w7 := window ho 13 (8 * i + 7) (13 * i + 5) 8 51 (by omega) (by omega) (by omega)
    vc
    rw [le_slice_zero (Nat.le_refl _)] at h_load64 h_load64_0
    refine Fill.cast (Fill.wr (Fill.wr (Fill.wr (Fill.wr (Fill.wr (Fill.wr (Fill.wr (Fill.wr (inv) (by omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by simp only [size_wr]; omega) ?_) (by omega)
    all_goals omega
  · vc
    exact ⟨(inv.cast (by omega)).is (by omega), (inv.is (by omega)).bnd (by decide) fun _ _ => Pm.unpack_lt ..⟩
theorem load24.spec (s : Vec) (hs : s.size = 3) (hb : Bnd s 256) :
    load24.Does O [] [s] fun r _ => r = rd s 0 + 256 * rd s 1 + 65536 * rd s 2 := by
  have := hb 0; have := hb 1; have := hb 2
  vc_start; vc
  all_goals omega
end MlDsa.PCode

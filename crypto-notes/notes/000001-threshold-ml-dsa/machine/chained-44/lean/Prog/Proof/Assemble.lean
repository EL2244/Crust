import Oracle.LandDef
import Oracle.PointA
import Prog.Proof.Pack
import Prog.Proof.Sample
import Prog.Proof.Pick2
import Prog.Proof.Offsets
import Prog.Proof.Assemble1
import Prog.Proof.Assemble2
/-! Contract of Assemble. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf
open Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
open Classical
variable (O : Oracle)

theorem one_of_bit {p : Prop} {_ : Decidable p} {x : Nat} (h : x = bit p) (hp : p) : x = 1 := h.trans (bit_pos hp)
theorem ite_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a b : α} (h : p ↔ q) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (mt h.2 hp)]
theorem and_bits {p q : Prop} {_ : Decidable p} {_ : Decidable q} {x a b : Nat} (h : x = a &&& b) (ha : a = bit p) (hb : b = bit q) :
    x = 1 ↔ q ∧ p := by
  rw [h, ha, hb]; by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem short_arr {x z : Vec} {p : Nat → Rq} {zz : Nat → Nat → Int} (hzz : ∀ l j, zz l j = Sig.cmod (coef (p l) j) 8380417)
    (hx : Coefs x 4 p) (hz : Is z x.size fun i => (131072 + 8380417 - rd x i) % 8380417) :
    ((∀ i, i < z.size → 79 ≤ rd z i ∧ rd z i < 262066) ↔ Sig.Assemble.ShortZ zz) ∧
    (Sig.Assemble.ShortZ zz → ∀ n, n < 1024 → rd z n = (131072 - zz (n / 256) (n % 256)).toNat) := by
  have sx : x.size = 1024 := hx.size
  have sz : z.size = 1024 := hz.1.trans sx
  have e : ∀ n, n < 1024 → rd z n = (131072 + 8380417 - (coef (p (n / 256)) (n % 256)).toNat) % 8380417 := fun n hn =>
    (hz.2 n (by omega)).trans (congrArg (fun v => (131072 + 8380417 - v) % 8380417) (hx.2 n hn))
  have a : (∀ i, i < z.size → 79 ≤ rd z i ∧ rd z i < 262066) ↔ Sig.Assemble.ShortZ zz := by
    refine ⟨fun h l hl j hj => ?_, fun h n hn => ?_⟩
    · have := h (256 * l + j) (by omega)
      rw [e _ (by omega), show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at this
      rw [hzz]; exact (short_iff _ (Sig.Assemble.coef_range _ _)).1.2 this
    · have := h (n / 256) (by omega) (n % 256) (by omega)
      rw [hzz] at this
      rw [e n (by omega)]; exact (short_iff _ (Sig.Assemble.coef_range _ _)).1.1 this
  refine ⟨a, fun h n hn => ?_⟩
  have := a.2 h n (by omega)
  rw [e n hn] at this ⊢
  rw [hzz]; exact (short_iff _ (Sig.Assemble.coef_range _ _)).2 this.2 this.1
theorem three_parts {a x y u : Vec} (ha : a.size = 2420) (hx : x.size = 32) (hy : y.size = 2304) (hu : u.size = 84) :
    (slice (splice (splice (splice a 2336 u) 0 x) 32 y) 0 2420).toList = x.toList ++ (y.toList ++ u.toList) := by
  rw [show 2420 = 32 + (2304 + 84) from rfl, toList_slice_add, toList_slice_add,
    slice_splice_out (by omega), slice_splice_same hx (by simp; omega), slice_splice_same hy (by simp; omega),
    slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_same hu (by omega)]

open Sig.Assemble (offset approx hintBit ShortZ) in
theorem assemble_does (sig z A pk ct c w1 : Vec) (k : Nat) (M : Mat) (C : Sig.NP Int) (p t1 : Nat → Rq) (g : Nat → Nat)
    (w zz : Nat → Nat → Int) (hs : sig.size = 2420) (hz : Coefs z 4 p) (hA : IsA A M) (sk : pk.size = 1312) (bk : Bnd pk 256)
    (hk : (slice pk 32 1280).toList = Spec.pack 10 1024 g) (bg : ∀ n, g n < 1024)
    (ht : ∀ n, n < 1024 → coef (t1 (n / 256)) (n % 256) = g n) (sc : ct.size = 48) (bc : Bnd ct 256) (hc : IsC c C)
    (hw : Is w1 1024 fun n => (w (n / 256) (n % 256)).toNat) (bw : ∀ i j, 0 ≤ w i j ∧ w i j < 44) (kl : k < 8192)
    (hzz : ∀ l j, zz l j = Sig.cmod (coef (p l + offset k l) j) 8380417) (H : Nat → Nat → Bool)
    (hH : H = fun i j => hintBit (coef (approx M t1 (toq C) zz i) j) (w i j)) :
    Code.assemble.Does O [k] [sig, z, A, pk, ct, c, w1] fun r out => r ≤ 1 ∧ (slice (out 0) 0 (2420 * r)).toList =
      if ShortZ zz ∧ Sig.Encode.weight H ≤ 80 ∧ ∀ i, i < 4 → ∀ j, j < 256 →
        MLDSA.useHint 95232 (H i j) (coef (approx M t1 (toq C) zz i) j) = w i j then Sig.Encode.sigEncode (ct.toList.take 32) zz H else [] := by
  have sA : A.size = 4096 := hA.size
  have sC : c.size = 256 := hc.size
  have sw : w1.size = 1024 := hw.1
  have sz : z.size = 1024 := hz.size
  vc_start
  vc
  have h1 : ∀ n, n < 1024 → rd t n = g n := fun n hn => by
    rw [h_unpack.1.2 n (by simpa using hn), hk, Pm.unpack_pack (by decide) hn]; exact Nat.mod_eq_of_lt (bg n)
  have b1 : Bnd t 1024 := h_unpack.2
  clear h_unpack hk
  vc_for Fill t t₀ (fun n => 8192 * g n) n
  · exact Fill.start
  · have e := inv.here
    have := b1 n
    vc
    exact inv.wr (by omega) (by rw [e, h1 n hi_n])
  · have h2 : Coefs t 4 fun i => t1 i * 8192 := Is.congr (inv.is sz_t) fun n hn => by
      have := bg n
      show _ = (coef (t1 (n / 256) * 8192) (n % 256)).toNat
      rw [times_8192, ht n hn]; omega
    have bz := h_shift.bnd
    clear inv
    vc_call back.spec
    have h3 : Coefs r 4 (approx M t1 (toq C) zz) := h_back.congr fun i _ => by
      have : (fun l => p l + offset k l) = fun l => ofInts (zz l) := funext fun l => by
        rw [funext (hzz l), Sig.Assemble.ofInts_cmod]
      show matVec M _ i - toq C * (t1 i * 8192) = _
      rw [this, approx, Lean.Grind.Semiring.mul_assoc]
    clear h_back h2
    vc_call hints.spec O _ _ _ (approx M t1 (toq C) zz) w
    vc
    all_goals
      obtain ⟨s1, s2⟩ := short_arr hzz h_shift h_vfrom
      have key := and_bits hok h_hints.1 h_vin
      subst hH
    · have k := key.1 hc
      rw [if_pos ⟨s1.1 k.1, k.2⟩, hc, Nat.mul_one, three_parts hs (size_slice (by omega)) sz_sig' sz_sig'_0, toList_slice_zero (a := ct), Pm.sigEncode_eq (by rw [List.length_take, length_toList', sc]; rfl) (fun _ m => bc.mem (List.mem_of_mem_take m)) _ k.2.1, h_pack,
        h_hints.2 (one_of_bit h_hints.1 k.2), sz_z, Pm.pack_congr (s2 (s1.1 k.1))]
      exact ⟨Nat.le_refl _, rfl⟩
    · rw [if_neg fun h => hc (key.2 ⟨s1.2 h.1, h.2⟩), show ok = 0 by omega, Nat.mul_zero, slice_zero]
      exact ⟨by omega, rfl⟩
    · exact Bnd.of_lt (by decide) fun i hi => by have := (key.1 hc).1 i hi; omega

end Threshold.Code

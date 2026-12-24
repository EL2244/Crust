import Aggregate.Circuit.Proof.Compact.Top
import Aggregate.Circuit.Proof.Verifier.Ring
import Aggregate.Inner.Proof.Unpack.Ring
import Aggregate.Inner.Proof.Unpack.Split
open Aggregate.Circuit Aggregate.Circuit.Ring Aggregate.Circuit.Rounds

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode

theorem plane_eq (z : ℕ → W) {π u a b : ℕ} (ha : a = 7168 + (16 * (π / 4) + u / 16))
    (hb : b = 4 * (u % 16) + π % 4) : plane (blk z) π u = bit ((z a).getLsbD b) := by
  subst ha hb; rfl

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem plane_h (z : ℕ → W) (k : Fin 6) (n : Fin 256) :
    plane (blk z) (122 + 24 * k) n = bit (hB z k n) :=
  plane_eq z (by simp only [mw, lb, tl]; omega) (by show 4 * ((n : ℕ) % 16) + 2 = _; omega)

theorem plane_x (z : ℕ → W) {k n : ℕ} (hn : n < 256) :
    plane (blk z) (121 + 24 * k) n = bit (xB z k n) :=
  plane_eq z (by simp only [mw, lb, tl]; omega) (by show 4 * (n % 16) + 1 = _; omega)

theorem cBase_eq : cBase = 8160 := by decide +kernel

theorem plane_pos (z : ℕ → W) (n : ℕ) : plane (blk z) 250 n = bit (posBit z n) :=
  plane_eq z (a := cBase + n / 16) (b := 4 * (n % 16) + 2) (by rw [cBase_eq]; omega) (by omega)

theorem plane_neg (z : ℕ → W) (n : ℕ) : plane (blk z) 251 n = bit (negBit z n) :=
  plane_eq z (a := cBase + n / 16) (b := 4 * (n % 16) + 3) (by rw [cBase_eq]; omega) (by omega)

theorem kP_eq (z : ℕ → W) {k n : ℕ} (hn : n < 256) : (kP z k n : ℤ) =
    plane (blk z) (120 + 24 * k) n + 2 * bits (blk z) (116 + 24 * k) 4 n := by
  have h0 : plane (blk z) (120 + 24 * k) n = bit (mN z k n).b0 :=
    plane_eq z (by simp only [mw, lb, tl]; omega) (by show 4 * (n % 16) = _; omega)
  have h1 : plane (blk z) (116 + 24 * k + 0) n = bit (jN z k n).b0 :=
    plane_eq z (by simp only [jw, lb, tl]; omega) (by show 4 * (n % 16) = _; omega)
  have h2 : plane (blk z) (116 + 24 * k + 1) n = bit (jN z k n).b1 :=
    plane_eq z (by simp only [jw, lb, tl]; omega) (by show 4 * (n % 16) + 1 = _; omega)
  have h3 : plane (blk z) (116 + 24 * k + 2) n = bit (jN z k n).b2 :=
    plane_eq z (by simp only [jw, lb, tl]; omega) (by show 4 * (n % 16) + 2 = _; omega)
  have h4 : plane (blk z) (116 + 24 * k + 3) n = bit (jN z k n).b3 :=
    plane_eq z (by simp only [jw, lb, tl]; omega) (by show 4 * (n % 16) + 3 = _; omega)
  simp only [bits, sum_range_succ, range_zero, sum_empty, h0, h1, h2, h3, h4, kP, nK, Nib.val]
  push_cast
  simp only [toNat_bit]
  ring

theorem byte_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    let s := (0 + 2 ^ 0 * bit b0 + 2 ^ 1 * bit b1 + 2 ^ 2 * bit b2 + 2 ^ 3 * bit b3 + 2 ^ 4 * bit b4 +
      2 ^ 5 * bit b5 + 64 * bit b6 + 128 * bit b7 : ℤ).toNat
    s.testBit 0 = b0 ∧ s.testBit 1 = b1 ∧ s.testBit 2 = b2 ∧ s.testBit 3 = b3 ∧ s.testBit 4 = b4 ∧
      s.testBit 5 = b5 ∧ s.testBit 6 = b6 ∧ s.testBit 7 = b7 := by decide +kernel

theorem hc_bits (z : ℕ → W) (n : Fin 256) :
    (∀ k : Fin 6, (hc (blk z) n).toNat.testBit k = hB z k n) ∧
      (hc (blk z) n).toNat.testBit 6 = posBit z n ∧ (hc (blk z) n).toNat.testBit 7 = negBit z n := by
  have e : hc (blk z) n = 0 + 2 ^ 0 * bit (hB z 0 n) + 2 ^ 1 * bit (hB z 1 n) +
      2 ^ 2 * bit (hB z 2 n) + 2 ^ 3 * bit (hB z 3 n) + 2 ^ 4 * bit (hB z 4 n) +
      2 ^ 5 * bit (hB z 5 n) + 64 * bit (posBit z n) + 128 * bit (negBit z n) := by
    rw [← plane_h, ← plane_h, ← plane_h, ← plane_h, ← plane_h, ← plane_h, ← plane_pos, ← plane_neg]
    simp only [hc, sum_range_succ, range_zero, sum_empty]
    rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := byte_bits (hB z 0 n) (hB z 1 n) (hB z 2 n) (hB z 3 n)
    (hB z 4 n) (hB z 5 n) (posBit z n) (negBit z n)
  rw [e]
  refine ⟨fun k => ?_, h6, h7⟩
  fin_cases k
  exacts [h0, h1, h2, h3, h4, h5]

theorem part_ofParts (F : ℕ → ℕ → ℤ) {t : ℕ} (ht : t < 16) (u : ℕ) : part (ofParts F) t u = F t u := by
  simp only [part, ofParts]
  rw [show (16 * u + t) % 16 = t by omega, show (16 * u + t) / 16 = u by omega]

theorem coef_val (f : Circuit.Poly) (n : Fin 256) : coef f n = f n := by simp [coef]

theorem mulX_coef (f g : Circuit.Poly) (n : Fin 256) : mulX 256 (coef f) (coef g) n = Hint.nmul f g n := by
  unfold mulX Hint.nmul
  rw [sum_range]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2
  have hn := n.2
  rw [coef_val]
  by_cases h : i ≤ n
  · have h' : (i : ℕ) ≤ n := h
    have : (n : ℕ) - i = (n - i : Fin 256) := by rw [Fin.sub_def]; simp only; omega
    rw [if_pos h', if_pos h, this, coef_val]; ring
  · have h' : ¬ (i : ℕ) ≤ n := h
    have : (n : ℕ) + 256 - i = (n - i : Fin 256) := by rw [Fin.sub_def]; simp only; omega
    rw [if_neg h', if_neg h, this, coef_val]; ring

theorem tr_eq {S : Shard} {j : ℕ} {z : ℕ → W}
    (h : ∀ u < 256, rowTR S j u - bits (blk z) 252 4 u ≡ 0 [ZMOD q]) :
    j < S.nKeys ∧ trB z = Shake.shake256 (bytesToBits (S.pk j)) 64 := by
  have hj : j < S.nKeys := by
    by_contra hj
    have h0 := h 0 (by omega)
    have h1 := bits_range (blk z) 252 4 0
    simp only [rowTR, if_neg hj, Int.ModEq, q] at h0
    omega
  refine ⟨hj, ext_getD _ _ (by rw [trB, wbytes_length, Shake.isXof.len]) fun p hp => ?_⟩
  rw [trB, wbytes_length] at hp
  have nibble : ∀ u < 128, bits (blk z) 252 4 u =
      (((Shake.shake256 (bytesToBits (S.pk j)) 64).getD (u / 2) 0).val >>> (4 * (u % 2)) % 16 : ℕ) := by
    intro u hu
    have h0 := h u (by omega)
    have h1 := bits_range (blk z) 252 4 u
    simp only [rowTR, if_pos hj, if_pos hu, Int.ModEq, q] at h0
    omega
  have a := nibble (2 * p) (by omega)
  have b := nibble (2 * p + 1) (by omega)
  rw [show 2 * p / 2 = p by omega, show 4 * (2 * p % 2) = 0 by omega] at a
  rw [show (2 * p + 1) / 2 = p by omega, show 4 * ((2 * p + 1) % 2) = 4 by omega] at b
  have pl : ∀ e < 4, ∀ s < 2, plane (blk z) (252 + e) (2 * p + s) =
      ((z (trW (p / 8))).getLsbD (8 * (p % 8) + (4 * s + e))).toNat := by
    intro e he s hs
    rw [toNat_bit]
    exact plane_eq z (by simp only [trW, lb, tl]; omega) (by omega)
  simp only [bits, sum_range_succ, range_zero, sum_empty] at a b
  rw [show 2 * p = 2 * p + 0 from rfl, pl 0 (by omega) 0 (by omega), pl 1 (by omega) 0 (by omega),
    pl 2 (by omega) 0 (by omega), pl 3 (by omega) 0 (by omega)] at a
  rw [pl 0 (by omega) 1 (by omega), pl 1 (by omega) 1 (by omega), pl 2 (by omega) 1 (by omega),
    pl 3 (by omega) 1 (by omega)] at b
  rw [trB, wbytes, lanesBytes_getD _ _ _ (by omega), wordBytes_getD _ _ (by omega)]
  have hB := ((Shake.shake256 (bytesToBits (S.pk j)) 64).getD p 0).2
  generalize ((Shake.shake256 (bytesToBits (S.pk j)) 64).getD p 0).val = B at *
  simp only [Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero,
    Nat.reduceAdd] at a b
  omega

theorem agrees {A : Fin 6 → Fin 5 → Ring.V} {t1 : Fin 6 → Circuit.Poly} {R : ℕ → ℕ → ℤ} {z : ℕ → W}
    (hA : ∀ (k : Fin 6), ∀ u < 256, (∀ m : Fin 5, R (5 * k + m) u = coef (rep (intt (A k m))) u) ∧
      R (30 + k) u = coef (fun n => -2 ^ 13 * t1 k n % q) u)
    (h : RingRows R (blk z)) :
    Agrees z (line9 A (fun m n => Z (blk z) m n - 524091)
      (fun n => bit (posBit z n) - bit (negBit z n)) t1) := by
  obtain ⟨⟨w, hw⟩, -⟩ := h
  intro k n
  obtain ⟨hy, hr⟩ := hw k k.2 n n.2
  refine ⟨bits (blk z) (100 + 24 * k) 16 n + 2 ^ 16 * plane (blk z) (123 + 24 * k) n +
    130816 * plane (blk z) (244 + k) n, ?_, ?_, ?_⟩
  · have h1 := bits_range (blk z) (100 + 24 * k) 16 n
    have h2 := plane_range (blk z) (123 + 24 * k) n
    have h3 := plane_range (blk z) (244 + k) n
    omega
  · have h1 := bits_range (blk z) (100 + 24 * k) 16 n
    have h2 := plane_range (blk z) (123 + 24 * k) n
    have h3 := plane_range (blk z) (244 + k) n
    unfold γ2; omega
  · set zz : Fin 5 → Circuit.Poly := fun m n => Z (blk z) m n - 524091 with hzz
    set cc : Circuit.Poly := fun n => bit (posBit z n) - bit (negBit z n) with hcc
    have e1 : ∑ m ∈ range 5, mulX 256 (R (5 * k + m)) (fun n => Z (blk z) m n - 524091) n =
        ∑ m, Hint.nmul (rep (intt (A k m))) (zz m) n := by
      rw [sum_range]
      refine sum_congr rfl fun m _ => ?_
      rw [← mulX_coef]
      exact mulX_congr n.2 (fun u hu => (hA k u hu).1 m) fun u hu => by simp [coef, hu, hzz]
    have e2 : mulX 256 (R (30 + k))
        (fun n => plane (blk z) 250 n + (q - 1) * plane (blk z) 251 n) n ≡
        -Hint.nmul cc (fun j => 2 ^ d * t1 k j) n [ZMOD q] := by
      rw [← mulX_coef, mulX_comm n.2 (coef cc), ← mulX_neg_left]
      refine mulX_modEq n.2 (fun u hu => ?_) fun u hu => ?_
      · rw [(hA k u hu).2]
        simp only [coef, dif_pos hu, d]
        exact (Int.mod_modEq _ _).trans (by rw [neg_mul])
      · simp only [coef, dif_pos hu, hcc, plane_pos, plane_neg]
        exact Int.modEq_iff_dvd.2 ⟨-bit (negBit z u), by ring⟩
    have e3 := Int.modEq_iff_dvd.2 (line9_coeff A zz cc t1 k n)
    rw [e1] at hr
    have e4 : w k n ≡ line9 A zz cc t1 k n [ZMOD q] := by
      refine Int.ModEq.trans ?_ e3
      have := ((hr.add_right (w k n)).symm.trans (Int.ModEq.add_right _ (Int.ModEq.sub_right _
        (e2.add_left _))))
      convert this using 1 <;> ring
    rw [kP_eq z n.2, ← plane_x z n.2]
    have := (hy.add_right 1).symm
    refine ((e4.symm.mul_left 32).trans ?_)
    unfold yv at this
    convert this using 1
    ring

theorem dec_unpack_of (hslot : SlotSound) : DecUnpackStmt := by
  intro eA S l T hD hG j hj
  obtain ⟨⟨hcirc, hring⟩, -, -⟩ := hG
  generalize hz : T (l.slot j) = z
  have hchk := hcirc j hj
  have hr := hring j hj
  rw [hz] at hchk hr
  have hM := hD.sizes.2 j hj
  have hm := hslot _ hM z hchk
  obtain ⟨hk, htr⟩ := tr_eq (S := S) (j := j) (z := z) fun u hu => by
    rw [← (hD.keys j hj 0 u hu).2.2]; exact hr.2 u hu
  refine ⟨hk, ?_⟩
  have hag := agrees (A := eA (pkDecode (S.pk j)).1) (t1 := (pkDecode (S.pk j)).2)
    (fun k u hu => by have := hD.keys j hj k u hu; rw [if_pos hk] at this; exact ⟨this.1, this.2.1⟩) hr
  have hct := hm.ct _ hag
  obtain ⟨c, hsib, -, hmask⟩ := hm.sib
  have hc' : (fun n : Fin 256 => bit (posBit z n) - bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctB z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have hz1 : ∀ (m : Fin 5) (n : Fin 256), part (ofParts (digit (blk z))) m n +
      1024 * part (ofParts (digit (blk z))) (5 + m) n - 524091 = Z (blk z) m n - 524091 := by
    intro m n
    have := m.2
    rw [part_ofParts _ (by omega), part_ofParts _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hz2 : ∀ n : Fin 256, part (ofParts (digit (blk z))) 10 n = hc (blk z) n :=
    fun n => part_ofParts _ (by omega) _
  have hmu : Shake.shake256 (bytesToBits (Shake.shake256 (bytesToBits (S.pk j)) 64 ++ l.M j))
      64 = muB z := by rw [← htr, hm.mu]
  have e : unpack eA (S.pk j) (l.M j) (ofParts (digit (blk z))) =
      sigEncode (ctB z) (fun m n => Z (blk z) m n - 524091) (hB z) := by
    simp only [unpack, hz1, hz2, (hc_bits z _).1, (hc_bits z _).2.1, (hc_bits z _).2.2, hmu]
    rw [← hct]
  have hlen : (ctB z).length = 48 := by rw [ctB, wbytes_length]
  have rel : Circuit.Rel (fips Shake.shake256 eA) (S.pk j) (bytesToBits (l.M j)) (ctB z)
      (fun m n => Z (blk z) m n - 524091) (hB z) := by
    refine ⟨hlen, fun m n => ?_, hm.hint, muB z, c, _, ?_,
      (sibFips_of_cap Shake.isXof hsib).symm, fun _ _ => rfl, ?_⟩
    · have := Z_range (blk z) m n
      rw [abs_le]; constructor <;> omega
    · rw [← hmu]; simp only [fips, bytesToBits, List.flatMap_append]
    · rw [← hc']; exact hct
  obtain ⟨h1, h2, -⟩ := extractor_output _ _ _ _ _ _ rel
  rw [e]
  refine ⟨hD.sizes.1 j hk, hM, h1, h2, ?_⟩
  rw [take_sigEncode _ _ hlen, hsib]
  rfl

end Aggregate.Iop.Decode

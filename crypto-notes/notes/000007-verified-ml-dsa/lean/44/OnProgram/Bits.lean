import Fips.Twin
import OnProgram.Val
import Routines.Proof.Hint
/-! Facts on words, on nibbles and on the tests of an attempt. -/
namespace MlDsa.PPf
open MlDsa.Lang MlDsa.Pf MlDsa.Code
open Problems (tab)
open Rounding (highBits lowBits makeHint)

theorem or_top {a b : Nat} : 2 ^ 31 ≤ a ||| b ↔ 2 ^ 31 ≤ a ∨ 2 ^ 31 ≤ b :=
  ⟨fun h => Classical.byContradiction fun c => by
      have := Nat.or_lt_two_pow (n := 31) (x := a) (y := b) (by omega) (by omega); omega,
    fun h => h.elim (fun h => Nat.le_trans h Nat.left_le_or) fun h => Nat.le_trans h Nat.right_le_or⟩
theorem or_tab (n : Nat) (p : Nat → Prop) [DecidablePred p] : (tab n fun i => decide (p i)).or = true ↔ ∃ i, i < n ∧ p i := by
  simp [tab, List.or]
theorem pack_pair (g : Nat → Nat) (h0 : g 0 < 16) (h1 : g 1 < 16) : Spec.pack 4 2 g = [g 0 + 16 * g 1] := by
  simp [Spec.pack, Sig.Encode.bitsToBytes, Sig.Encode.intToBits, Sig.Encode.chunks, Sig.Encode.bitsToInt, List.range_succ]
  omega
/-- Values of four bits, two to a byte. -/
theorem pack_four (m : Nat) (f : Nat → Nat) (h : ∀ n, f n < 16) : Spec.pack 4 (2 * m) f = tab m fun n => f (2 * n) + 16 * f (2 * n + 1) := by
  induction m with
  | zero => simp [Pm.pack_eq, tab]
  | succ m ih =>
    rw [Nat.mul_succ, Pm.pack_add 2 (by omega), ih, pack_pair (fun i => f (2 * m + i)) (h _) (h _), tab, tab, List.range_succ, List.map_append]; rfl
theorem z_test (x : Int) (h : 0 ≤ x ∧ x < 8380417) (v : Nat) (hv : v = (131072 + 8380417 - x.toNat) % 8380417) :
    ((2 ^ 31 ≤ (v + 4294967296 - 79) % 4294967296 ∨ 2 ^ 31 ≤ (262065 + 4294967296 - v) % 4294967296) ↔
      130994 - 0 ≤ (Sig.cmod x 8380417).natAbs) ∧
    (¬ 130994 - 0 ≤ (Sig.cmod x 8380417).natAbs → v < 2 ^ 18 ∧ v = (131072 - Sig.cmod x 8380417).toNat) := by
  unfold Sig.cmod; split <;> omega
theorem low_test (x u t : Nat) (hx : x < 8380417) (hu : u = (x + 95231) / 190464)
    (ht : t = (x + 95153 + 4294967296 - (u * 190464 + u / 44)) % 4294967296) :
    (2 ^ 31 ≤ t ∨ 2 ^ 31 ≤ (190306 + 4294967296 - t) % 4294967296) ↔ 95154 ≤ (lowBits 95232 x).natAbs := by
  have a := Rounding.decompose_cases Sig.Polys.valid (x : Int)
  generalize highBits 95232 x = r1 at *
  generalize lowBits 95232 x = r0 at *
  simp only [Int.reduceSub, Int.reduceMul] at a
  rw [show (x : Int) % 8380417 = x by omega] at a
  have b : u * 190464 ≤ x + 95231 ∧ x + 95231 < u * 190464 + 190464 := by omega
  clear hu
  rcases a with ⟨a1, -, a2⟩ | ⟨a1, a2, a3, a4⟩
  · obtain rfl : u = 44 := by omega
    omega
  · obtain rfl : r1 = u := by omega
    rw [show u / 44 = 0 by omega] at ht
    omega
theorem top_44 (a x : Nat) (h : a < 8380417) (hx : x = (a + 127) / 128) : (x * 11275 + 8388608) / 16777216 = (a + 95231) / 190464 := by
  obtain ⟨y, r, e, hr⟩ : ∃ y r, x + 743 = 1488 * y + r ∧ r < 1488 := ⟨_, _, (Nat.div_add_mod _ 1488).symm, Nat.mod_lt _ (by decide)⟩
  have a1 : (a + 95231) / 190464 = y := by omega
  have a2 : y ≤ 44 := by omega
  rw [a1]; clear a1 hx
  omega
theorem differ : ∀ a, a < 45 → ∀ b, b < 45 → ((a % 44 ^^^ b % 44) % 64 + 63) / 64 = (a % 44 != b % 44).toNat := by decide +kernel
theorem hint_val (r v : Int) (hr : 0 ≤ r ∧ r < 8380417) (hv : 0 ≤ v ∧ v < 8380417) (a b : Nat) (ha : a = (r.toNat + 95231) / 190464)
    (hb : b = ((r.toNat + v.toNat) % 8380417 + 95231) / 190464) :
    ((a % 44 ^^^ b % 44) % 64 + 63) / 64 = (makeHint 95232 (-v) (r + v)).toNat := by
  have e1 := (high_low r.toNat (by omega)).1
  have e2 := (high_low ((r.toNat + v.toNat) % 8380417) (by omega)).1
  rw [differ a (by omega) b (by omega), Rounding.makeHint_eq, Rounding.highBits_congr (r := r + v) (s := ((r.toNat + v.toNat) % 8380417 : Nat)) _ (by omega),
    Rounding.highBits_congr (r := r + v + -v) (s := (r.toNat : Nat)) _ (by omega), e1, e2, ← ha, ← hb]
  congr 1
  by_cases c : a % 44 = b % 44
  · rw [c]; simp
  · rw [bne_iff_ne.2 c, bne_iff_ne.2 (by omega)]
theorem ones_sum (h : Nat → Bool) (n : Nat) : ((List.range n).filter h).length = Num.sumN n fun j => (h j).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sumN_succ]
    cases e : h n <;> simp [e]
theorem weight_sum (H : Nat → Nat → Bool) (k : Nat) :
    Sig.Encode.weightTo H k = Num.sumN (256 * k) fun n => (H (n / 256) (n % 256)).toNat := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Sig.Encode.weightTo, ih, Nat.mul_succ, sumN_split, Sig.Encode.ones, ones_sum]
    exact congrArg _ (sumN_same fun j hj => by
      rw [show (256 * k + j) / 256 = k by omega, show (256 * k + j) % 256 = j by omega])
theorem coef_at {a : Vec} {k n : Nat} {p : Nat → Sig.Polys.Rq} (h : Coefs a k p) (hn : n < 256 * k) :
    (rd a n : Int) = Signer.Spec.flat p n ∧ rd a n = (Signer.Spec.flat p n).toNat ∧ 0 ≤ Signer.Spec.flat p n ∧ Signer.Spec.flat p n < 8380417 := by
  have e : rd a n = (Sig.Polys.coef (p (n / 256)) (n % 256)).toNat := h.2 n hn
  have c := Sig.Polys.coef_range (p (n / 256)) (n % 256)
  unfold Signer.Spec.flat
  omega
theorem bits_drop (b : Bytes) (m : Nat) : Sig.Encode.bytesToBits (b.drop m) = (Sig.Encode.bytesToBits b).drop (8 * m) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    cases b with
    | nil => simp [Sig.Encode.bytesToBits]
    | cons x b =>
      rw [List.drop_succ_cons, ih, show 8 * (m + 1) = (Sig.Encode.intToBits x 8).length + 8 * m by
        rw [Sig.Encode.length_intToBits]; omega]
      exact (List.drop_length_add_append _).symm
theorem unpacked_eq (c : Nat) (b : Int) (x : Bytes) (o n : Nat) : Signer.Spec.unpacked c b x o n = b - Spec.unpack c x o n := by
  have l : c * (n % 256 + 1) ≤ 8 * (32 * c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm c]; exact Nat.mul_le_mul_right _ (by omega)
  have e : 8 * (o + 32 * c * (n / 256)) + n % 256 * c = 8 * o + n * c := by
    have : n * c = 256 * (n / 256) * c + n % 256 * c := by rw [← Nat.add_mul, Nat.div_add_mod]
    rw [this, Nat.mul_add, Nat.mul_right_comm 32 c, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_assoc]
  rw [Signer.Spec.unpacked, Fips.bitUnpack_eq]
  show b - Spec.unpack c _ 0 (n % 256) = _
  rw [Pm.unpack_slice l, Spec.unpack, Spec.unpack, Sig.Encode.simpleBitUnpack, Sig.Encode.simpleBitUnpack, bits_drop, bits_drop,
    List.drop_drop, List.drop_drop, e]
/-- Unpacking, then subtraction from b. -/
theorem res_unpacked {x u v : Vec} {c b o m n : Nat} (hc : 2 ^ c ≤ 8380417) (hm : c * n ≤ 8 * m) (su : u.size = n)
    (h : Is u n (Spec.unpack c (slice x o m).toList 0)) (k : Is v u.size fun i => (b + 8380417 - rd u i) % 8380417) :
    Res v n (Signer.Spec.unpacked c b x.toList o) :=
  ⟨k.1.trans su, fun i hi => by
    have a : rd u i = Spec.unpack c x.toList o i := by
      rw [h.2 i hi, toList_slice, Pm.unpack_slice (Nat.le_trans (Nat.mul_le_mul_left _ hi) hm)]
    have l : Spec.unpack c x.toList o i < 2 ^ c := Pm.unpack_lt ..
    have e : rd v i = (b + 8380417 - rd u i) % 8380417 := k.2 i (by omega)
    show _ = (Signer.Spec.unpacked c b x.toList o i % 8380417).toNat
    rw [e, unpacked_eq, a]; omega⟩
end MlDsa.PPf

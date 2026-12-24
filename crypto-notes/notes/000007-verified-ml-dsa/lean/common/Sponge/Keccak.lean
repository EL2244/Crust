import Sponge.Twin
import Lang.KeccakMath
/-! States as bytes and as lanes; the sponge over Keccak-f is the oracle Keccak. -/
namespace MlDsa.Sponge
open Keccak (byte xorByte xorBlock xorAt State)

def toSt (A : State) : St := fun i => .ofNat 256 (byte A i)
/-- 25 lanes of 64 bits. -/
def Lanes (A : State) : Prop := A.size = 25 ∧ ∀ j, A.getD j 0 < 2 ^ 64
variable {A B : State}
theorem byte_lt (A : State) (p : Nat) : byte A p < 256 := Nat.mod_lt _ (by decide)
theorem getD_xorByte (A : State) (p b j : Nat) :
    (xorByte A p b).getD j 0 = if j = p / 8 ∧ j < A.size then A.getD j 0 ^^^ (b % 256) <<< (8 * (p % 8)) else A.getD j 0 := by
  simp only [xorByte, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j < A.size
  · by_cases e : j = p / 8
    · subst e; simp [h]
    · simp [h, e, Ne.symm e]
  · simp [h]
theorem byte_shift (v b k l : Nat) :
    (v ^^^ (b % 256) <<< (8 * k)) >>> (8 * l) % 256 = if l = k then v >>> (8 * l) % 256 ^^^ b % 256 else v >>> (8 * l) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (256 : Nat) = 2 ^ 8 := rfl
  split
  · rename_i h; subst h
    simp only [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < 8 <;> simp [hi]
  · simp only [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < 8
    · by_cases h1 : 8 * k ≤ 8 * l + i
      · have : ¬(8 * l + i - 8 * k < 8) := by omega
        simp [this]
      · simp [h1]
    · simp [hi]
theorem byte_xorByte (h : A.size = 25) {p : Nat} (hp : p < 200) (b q : Nat) :
    byte (xorByte A p b) q = if q = p then byte A q ^^^ b % 256 else byte A q := by
  unfold byte
  rw [getD_xorByte]
  by_cases e : q / 8 = p / 8
  · rw [if_pos ⟨e, by omega⟩, byte_shift]
    by_cases e' : q = p
    · rw [if_pos e', if_pos (by rw [e'])]
    · rw [if_neg e', if_neg (by omega)]
  · rw [if_neg fun k => e k.1, if_neg fun k => e (by rw [k])]
theorem size_xorByte (A : State) (p b : Nat) : (xorByte A p b).size = A.size := by simp [xorByte]
theorem Lanes.xorByte (h : Lanes A) (p b : Nat) : Lanes (xorByte A p b) := by
  refine ⟨(size_xorByte ..).trans h.1, fun j => ?_⟩
  rw [getD_xorByte]
  split
  · refine Nat.xor_lt_two_pow (h.2 j) ?_
    rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ (8 * (p % 8)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : b % 256 ≤ 255 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h2 h1) (by decide)
  · exact h.2 j
theorem xorBlock_eq (A : State) (b : Bytes) : xorBlock A b = xorAt A 0 b := rfl
theorem Lanes.xorAt (h : Lanes A) (p : Nat) (b : Bytes) : Lanes (xorAt A p b) := by
  induction b generalizing A p with
  | nil => exact h
  | cons x b ih => rw [Keccak.xorAt_cons]; exact ih (h.xorByte ..) _
theorem Lanes.xorBlock (h : Lanes A) (b : Bytes) : Lanes (xorBlock A b) := h.xorAt 0 b
theorem lanes_zero : Lanes (Array.replicate 25 0) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> decide
theorem lanes_ext (hA : Lanes A) (hB : Lanes B) (h : ∀ p < 200, byte A p = byte B p) : A = B := by
  refine Array.ext (hA.1.trans hB.1.symm) fun j h1 h2 => ?_
  have a := hA.2 j
  have b := hB.2 j
  have k : ∀ t < 8, A.getD j 0 >>> (8 * t) % 256 = B.getD j 0 >>> (8 * t) % 256 := fun t ht => by
    have := h (8 * j + t) (by have := hA.1; omega)
    unfold byte at this
    rwa [show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega] at this
  rw [show A.getD j 0 = A[j] by simp [h1], show B.getD j 0 = B[j] by simp [h2]] at *
  generalize A[j] = u at *
  generalize B[j] = v at *
  have k0 := k 0 (by decide); have k1 := k 1 (by decide); have k2 := k 2 (by decide); have k3 := k 3 (by decide)
  have k4 := k 4 (by decide); have k5 := k 5 (by decide); have k6 := k 6 (by decide); have k7 := k 7 (by decide)
  simp only [Nat.shiftRight_eq_div_pow] at k0 k1 k2 k3 k4 k5 k6 k7
  omega
theorem byte_xorAt (h : A.size = 25) {b : Bytes} {p : Nat} (hb : p + b.length ≤ 200) (q : Nat) :
    byte (xorAt A p b) q = byte A q ^^^ (if p ≤ q then b.getD (q - p) 0 % 256 else 0) := by
  induction b generalizing A p with
  | nil => simp [xorAt]
  | cons x b ih =>
    rw [List.length_cons] at hb
    rw [Keccak.xorAt_cons, ih ((size_xorByte ..).trans h) (by omega), byte_xorByte h (by omega)]
    by_cases e : q = p
    · subst e; simp [Nat.not_succ_le_self]
    · rw [if_neg e]
      by_cases e' : p ≤ q
      · rw [if_pos (by omega), if_pos e', show q - p = q - (p + 1) + 1 by omega]; rfl
      · rw [if_neg (by omega), if_neg e']
theorem byte_xorBlock (h : A.size = 25) {b : Bytes} (hb : b.length ≤ 200) (q : Nat) :
    byte (xorBlock A b) q = byte A q ^^^ b.getD q 0 % 256 := by
  rw [xorBlock_eq, byte_xorAt h (by omega)]; simp
theorem byte_zero (q : Nat) : byte (Array.replicate 25 0) q = 0 := by
  unfold byte
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp
theorem lanes_lanesOf (x : St) : Lanes (lanesOf x) := lanes_zero.xorBlock _
theorem byte_lanesOf (x : St) (p : Fin 200) : byte (lanesOf x) p = (x p).val := by
  unfold lanesOf
  rw [byte_xorBlock Array.size_replicate (Nat.le_of_eq List.length_ofFn), byte_zero, Nat.zero_xor, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [p.isLt, Nat.mod_eq_of_lt (x p).isLt]
theorem toSt_val (A : State) (p : Fin 200) : (toSt A p).val = byte A p := Nat.mod_eq_of_lt (byte_lt ..)
theorem toSt_lanesOf (x : St) : toSt (lanesOf x) = x := funext fun p => Fin.ext ((toSt_val ..).trans (byte_lanesOf ..))
theorem lanesOf_toSt (h : Lanes A) : lanesOf (toSt A) = A :=
  lanes_ext (lanes_lanesOf _) h fun p hp => (byte_lanesOf _ ⟨p, hp⟩).trans (toSt_val ..)
theorem lanesOf_inj {x y : St} (h : lanesOf x = lanesOf y) : x = y := by rw [← toSt_lanesOf x, h, toSt_lanesOf]
theorem mix_val (s : St) (b : Bytes) (p : Fin 200) : (mix s b p).val = (s p).val ^^^ b.getD p 0 % 256 := by
  show ((s p).val ^^^ b.getD p 0 % 256) % 256 = _
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (s p).isLt (Nat.mod_lt _ (by decide)))
theorem lanesOf_mix (s : St) {b : Bytes} (h : b.length ≤ 200) : lanesOf (mix s b) = xorBlock (lanesOf s) b :=
  lanes_ext (lanes_lanesOf _) ((lanes_lanesOf _).xorBlock _) fun p hp => by
    rw [byte_xorBlock (lanes_lanesOf s).1 h, byte_lanesOf _ ⟨p, hp⟩, byte_lanesOf _ ⟨p, hp⟩, mix_val]
theorem lanesOf_zero : lanesOf (fun _ => 0) = Array.replicate 25 0 :=
  lanes_ext (lanes_lanesOf _) lanes_zero fun p hp => by rw [byte_lanesOf _ ⟨p, hp⟩, byte_zero]; rfl

theorem lanes_lanes {g : Nat → Nat → Nat} (h : ∀ x y, g x y < 2 ^ 64) : Lanes (Keccak.lanes g) := by
  refine ⟨Array.size_ofFn, fun j => ?_⟩
  rw [Keccak.lanes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · exact h ..
  · decide
theorem Lanes.lane (h : Lanes A) (x y : Nat) : Keccak.lane A x y < 2 ^ 64 := h.2 _
theorem rotl_lt {v : Nat} (h : v < 2 ^ 64) (n : Nat) : Keccak.rotl v n < 2 ^ 64 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) h)
theorem constant_lt : ∀ i < 24, Keccak.roundConstant i < 2 ^ 64 := by decide +kernel
theorem Lanes.theta (h : Lanes A) : Lanes (Keccak.theta A) := by
  have x := @Nat.xor_lt_two_pow
  have c : ∀ k, Keccak.lane A k 0 ^^^ Keccak.lane A k 1 ^^^ Keccak.lane A k 2 ^^^ Keccak.lane A k 3 ^^^ Keccak.lane A k 4 < 2 ^ 64 :=
    fun k => x (x (x (x (h.lane ..) (h.lane ..)) (h.lane ..)) (h.lane ..)) (h.lane ..)
  unfold Keccak.theta
  exact lanes_lanes fun _ _ => x (h.lane ..) (x (c _) (rotl_lt (c _) _))
theorem Lanes.rho (h : Lanes A) : Lanes (Keccak.rho A) := by
  unfold Keccak.rho; exact lanes_lanes fun _ _ => rotl_lt (h.lane ..) _
theorem Lanes.pi (h : Lanes A) : Lanes (Keccak.pi A) := by unfold Keccak.pi; exact lanes_lanes fun _ _ => h.lane ..
theorem Lanes.chi (h : Lanes A) : Lanes (Keccak.chi A) := by
  unfold Keccak.chi; exact lanes_lanes fun _ _ => Nat.xor_lt_two_pow (h.lane ..) (Nat.and_lt_two_pow _ (h.lane ..))
theorem Lanes.iota (h : Lanes A) {i : Nat} (hi : i < 24) : Lanes (Keccak.iota i A) := by
  have c := constant_lt i hi
  unfold Keccak.iota
  generalize Keccak.roundConstant i = k at c
  refine lanes_lanes fun _ _ => ?_
  split
  · exact Nat.xor_lt_two_pow (h.lane ..) c
  · exact h.lane ..
theorem Lanes.round (h : Lanes A) {i : Nat} (hi : i < 24) : Lanes (Keccak.round A i) := by
  unfold Keccak.round; exact h.theta.rho.pi.chi.iota hi
theorem lanes_rounds (l : List Nat) (k : ∀ i ∈ l, i < 24) (h : Lanes A) : Lanes (l.foldl Keccak.round A) := by
  induction l generalizing A with
  | nil => exact h
  | cons i l ih =>
    rw [List.foldl_cons]
    exact ih (fun j hj => k j (List.mem_cons_of_mem _ hj)) (Lanes.round h (k i List.mem_cons_self))
theorem Lanes.f (h : Lanes A) : Lanes (Keccak.f A) := by
  unfold Keccak.f; exact lanes_rounds _ (fun i hi => List.mem_range.1 hi) h
theorem keccakF_eq (s : St) : keccakF s = toSt (Keccak.f (lanesOf s)) :=
  funext fun i => Fin.ext ((Keccak.onBytes_eq (lanes_lanesOf s) (byte_lanesOf s) i).trans (toSt_val ..).symm)
theorem lanesOf_keccakF (s : St) : lanesOf (keccakF s) = Keccak.f (lanesOf s) := by rw [keccakF_eq, lanesOf_toSt (lanes_lanesOf s).f]
theorem lanesOf_absorb {r : Nat} (hr : r ≤ 200) (n : Nat) (s : St) (P : Bytes) :
    lanesOf (absorb keccakF r n s P) = Keccak.absorb r n (lanesOf s) P := by
  induction n generalizing s P with
  | zero => rfl
  | succ n ih => rw [absorb, ih, lanesOf_keccakF, lanesOf_mix _ (by rw [List.length_take]; omega), Keccak.absorb]
theorem lanesOf_repeat (n : Nat) (s : St) : lanesOf (Nat.repeat keccakF n s) = Nat.repeat Keccak.f n (lanesOf s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, Nat.repeat, lanesOf_keccakF, ih]
theorem sponge_keccak : sponge keccakF = keccakOracle := by
  have k : ∀ r P p, 0 < r → r ≤ 200 → Nat.repeat keccakF (p / r) (absorb keccakF r (P.length / r) (fun _ => 0) P) (.ofNat 200 (p % r)) =
      Fin.ofNat 256 (byte (Nat.repeat Keccak.f (p / r) (Keccak.absorb r (P.length / r) (Array.replicate 25 0) P)) (p % r)) := fun r P p h0 h1 => by
    have := Nat.mod_lt p h0
    rw [← lanesOf_zero, ← lanesOf_absorb h1, ← lanesOf_repeat]
    generalize Nat.repeat keccakF _ _ = s
    refine Fin.ext ?_
    rw [← byte_lanesOf, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (show p % r < 200 by omega), Nat.mod_eq_of_lt (byte_lt ..)]
  rw [keccakOracle_eq]
  funext ⟨d, M, j⟩ i
  rw [sponge_eq]
  cases d
  · exact k 136 _ _ (by decide) (by decide)
  · exact k 168 _ _ (by decide) (by decide)
end MlDsa.Sponge

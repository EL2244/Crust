import Proof.X86.WideSound
import Proof.Common.LoadStore

/-!
# The fields of the values in registers of 512 bits

`field w x j` is field `j` of `w` bits of a word. The lemmas give it for each function of lanes of
`Proof/Model/X86/WideStep.lean` and `Lanes.lean` beside it, the lanes of the values that cross
lanes, and the lanes and the fields of loads and of stores.
-/

namespace FrodoAsm.X86

/-- Field `j` of `w` bits of a word. -/
def field (w : Nat) {n : Nat} (x : BitVec n) (j : Nat) : BitVec w := bits_at x (w * j) w

/-- A bit of a field. -/
theorem getLsbD_field (w : Nat) {n : Nat} (x : BitVec n) (j i : Nat) :
    (field w x j).getLsbD i = (decide (i < w) && x.getLsbD (w * j + i)) := by
  simp only [field, bits_at, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb']

/-- A field of a field. -/
theorem field_field {v w k n : Nat} (hw : w = v * k) (x : BitVec n) (i : Nat) {j : Nat}
    (hj : j < k) : field v (field w x i) j = field v x (k * i + j) := by
  subst hw
  have h : v * j + v ≤ v * k := Nat.mul_succ v j ▸ Nat.mul_le_mul_left v hj
  rw [field, field, bits_at_bits_at _ _ _ _ h, field, Nat.mul_add, Nat.mul_assoc]

/-- A field of a lane is a field of the register. -/
theorem field_zlane {v k : Nat} (hk : 128 = v * k) (x : BitVec 512) (l : Nat) {j : Nat}
    (hj : j < k) : field v (zlane x l) j = field v x (k * l + j) :=
  field_field hk x l hj

/-- A field of a register is a field of a lane. -/
theorem field_eq_zlane {v k : Nat} (hk : 128 = v * k) (x : BitVec 512) (j : Nat) :
    field v x j = field v (zlane x (j / k)) (j % k) := by
  have hpos : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  rw [field_zlane hk x _ (Nat.mod_lt j hpos), Nat.div_add_mod]

/-- Words with the same fields are equal. -/
theorem eq_of_field {w k n : Nat} (hn : n = w * k) {x y : BitVec n}
    (h : ∀ j : Nat, j < k → field w x j = field w y j) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hpos : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn; omega
  have h1 := congrArg (fun v : BitVec w => v.getLsbD (i % w))
    (h (i / w) (Nat.div_lt_of_lt_mul (hn ▸ hi)))
  simpa only [getLsbD_field, Nat.mod_lt i hpos, Nat.div_add_mod, decide_true, Bool.true_and]
    using h1

/-- A field of a word that is resized, inside the new width. -/
theorem field_zx {w m n j : Nat} (x : BitVec m) (h : w * j + w ≤ n) :
    field w (zero_ext x : BitVec n) j = field w x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : w * j + i < n := by omega
  simp only [getLsbD_field, zero_ext, BitVec.getLsbD_setWidth, h1, decide_true, Bool.true_and]

/-- Field 0 is the low bits. -/
theorem field_zero (w : Nat) {n : Nat} (x : BitVec n) : field w x 0 = zero_ext x := by
  rw [field, bits_at, BitVec.setWidth_eq, Nat.mul_zero, extractLsb'_zero_eq_zx]

/-- A field of a repetition of a word of `k` fields. -/
theorem field_duplicate {w k m n j : Nat} (hm : m = w * k) (x : BitVec m) (h : w * j + w ≤ n) :
    field w (replicate_to x : BitVec n) j = field w x (j % k) := by
  subst hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : w * j + i < n := by omega
  have h2 : (w * j + i) % (w * k) = w * (j % k) + i := by
    rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hi, Nat.add_zero, Nat.add_comm]
  simp only [getLsbD_field, getLsbD_replicate_to, h1, h2, decide_true,
    Bool.true_and]

/-- A field of a repetition of one field. -/
theorem field_duplicate_self {w n j : Nat} (x : BitVec w) (h : w * j + w ≤ n) :
    field w (replicate_to x : BitVec n) j = x := by
  rw [field_duplicate (k := 1) (Nat.mul_one w).symm x h, Nat.mod_one, field_zero]
  exact BitVec.setWidth_eq x

/-! ## The functions of lanes -/

section bits
variable (w : Nat) (x y z : BitVec 128) (j : Nat)

/-- A field of the exclusive or. -/
theorem field_pxor : field w (pxor x y) j = field w x j ^^^ field w y j := by
  simp only [field, pxor, bits_at, BitVec.setWidth_eq, BitVec.extractLsb'_xor]

/-- A field of the disjunction. -/
theorem field_por : field w (por x y) j = field w x j ||| field w y j := by
  simp only [field, por, bits_at, BitVec.setWidth_eq, BitVec.extractLsb'_or]

end bits

section bounded
variable {w j : Nat} (h : w * j + w ≤ 128) (x y z : BitVec 128)
include h

/-- A field of the conjunction with a complement. -/
theorem field_pandn : field w (pandn x y) j = ~~~field w x j &&& field w y j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : w * j + i < 128 := by omega
  simp only [getLsbD_field, pandn, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, h1, decide_true,
    Bool.true_and]

/-- A field of the logic of three words. -/
theorem field_truth_table (imm : BitVec 8) : field w (truth_table imm x y z) j =
    truth_table imm (field w x j) (field w y j) (field w z j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : w * j + i < 128 := by omega
  simp only [getLsbD_field, getLsbD_truth_table, hi, h1, decide_true,
    Bool.true_and]

/-- A field of `pdup`. -/
theorem field_pdup : field w (pdup w x) j = field w x 0 :=
  (field_duplicate_self _ h).trans (field_zero w x).symm

end bounded

section fields16
variable {j : Nat} (h : j < 8) (x y z : BitVec 128) (k : Nat)
include h

/-- A field of `paddw`. -/
theorem field_paddw : field 16 (paddw x y) j = field 16 x j + field 16 y j :=
  bits_at_both8 _ x y (by decide) j h

/-- A field of `psubw`. -/
theorem field_psubw : field 16 (psubw x y) j = field 16 x j - field 16 y j :=
  bits_at_both8 _ x y (by decide) j h

/-- A field of `pmullw`. -/
theorem field_pmullw : field 16 (pmullw x y) j = field 16 x j * field 16 y j :=
  bits_at_both8 _ x y (by decide) j h

/-- A field of `pcmpgtw`. -/
theorem field_pcmpgtw : field 16 (pcmpgtw x y) j =
    if (field 16 x j).toInt > (field 16 y j).toInt then 0xffff else 0 :=
  bits_at_pcmpgtw x y h

/-- A field of `psllw`. -/
theorem field_psllw : field 16 (psllw k x) j = field 16 x j <<< k :=
  (bits_at_move_elements 16 _ _ x h).trans (bit_move.apply_up ..)

/-- A field of `psrlw`. -/
theorem field_psrlw : field 16 (psrlw k x) j = field 16 x j >>> k :=
  (bits_at_move_elements 16 _ _ x h).trans (bit_move.apply_down ..)

/-- A field of `psraw`. -/
theorem field_psraw : field 16 (psraw k x) j = (field 16 x j).sshiftRight k :=
  bits_at_move_elements 16 _ _ x h

/-- A field of `punpcklwd`. -/
theorem field_punpcklwd : field 16 (punpckwd 0 x y) j =
    if j % 2 = 0 then field 16 x (j / 2) else field 16 y (j / 2) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [field, punpckwd, bits_at_join_low, bits_at_join_high, bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte]

/-- A field of `punpckhwd`. -/
theorem field_punpckhwd : field 16 (punpckwd 64 x y) j =
    if j % 2 = 0 then field 16 x (4 + j / 2) else field 16 y (4 + j / 2) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [field, punpckwd, bits_at_join_low, bits_at_join_high, bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte]

end fields16

section fields32
variable {j : Nat} (h : j < 4) (x y z : BitVec 128) (k : Nat)
include h

/-- A field of `paddd`. -/
theorem field_paddd : field 32 (paddd x y) j = field 32 x j + field 32 y j :=
  bits_at_both4 _ x y (by decide) j h

/-- A field of `pmaddwd`. -/
theorem field_pmaddwd : field 32 (pmaddwd x y) j = madd32 (field 32 x j) (field 32 y j) :=
  bits_at_both4 _ x y (by decide) j h

/-- A field of `pdpwssd`. -/
theorem field_pdpwssd : field 32 (pdpwssd x y z) j =
    field 32 x j + madd32 (field 32 y j) (field 32 z j) := by
  rw [pdpwssd, field_paddd h, field_pmaddwd h]

/-- A field of `pslld`. -/
theorem field_pslld : field 32 (pslld k x) j = field 32 x j <<< k :=
  (bits_at_move_elements 32 _ _ x h).trans (bit_move.apply_up ..)

/-- A field of `psrld`. -/
theorem field_psrld : field 32 (psrld k x) j = field 32 x j >>> k :=
  (bits_at_move_elements 32 _ _ x h).trans (bit_move.apply_down ..)

/-- A field of `punpckldq`. -/
theorem field_punpckldq : field 32 (punpckdq 0 x y) j =
    if j % 2 = 0 then field 32 x (j / 2) else field 32 y (j / 2) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [field, punpckdq, bits_at_join_low, bits_at_join_high, bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte]

/-- A field of `punpckhdq`. -/
theorem field_punpckhdq : field 32 (punpckdq 64 x y) j =
    if j % 2 = 0 then field 32 x (2 + j / 2) else field 32 y (2 + j / 2) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [field, punpckdq, bits_at_join_low, bits_at_join_high, bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte]

/-- A field of `pshufd`. -/
theorem field_pshufd (imm : BitVec 8) :
    field 32 (pshufd imm x) j = field 32 x (field 2 imm j).toNat :=
  bits_at_of_lanes 4 _ (by decide) j h

end fields32

section fields64
variable {j : Nat} (h : j < 2) (x y : BitVec 128) (k : Nat)
include h

/-- A field of `prolq`. -/
theorem field_prolq : field 64 (prolq k x) j = BitVec.rotateLeft (field 64 x j) k :=
  bits_at_move_elements 64 _ _ x h

/-- A field of `psllvq`. -/
theorem field_psllvq : field 64 (psllvq x y) j = field 64 x j <<< (field 64 y j).toNat :=
  (bits_at_move_elements 64 _ _ x h).trans (bit_move.apply_up ..)

/-- A field of `psrlvq`. -/
theorem field_psrlvq : field 64 (psrlvq x y) j = field 64 x j >>> (field 64 y j).toNat :=
  (bits_at_move_elements 64 _ _ x h).trans (bit_move.apply_down ..)

/-- A field of `psllq`. -/
theorem field_psllq : field 64 (psllq k x) j = field 64 x j <<< k :=
  (bits_at_move_elements 64 _ _ x h).trans (bit_move.apply_up ..)

/-- A field of `psrlq`. -/
theorem field_psrlq : field 64 (psrlq k x) j = field 64 x j >>> k :=
  (bits_at_move_elements 64 _ _ x h).trans (bit_move.apply_down ..)

/-- A field of `punpcklqdq`. -/
theorem field_punpcklqdq : field 64 (punpckqdq 0 x y) j =
    if j = 0 then field 64 x 0 else field 64 y 0 := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp (disch := decide) only [field, punpckqdq, bits_at_join_low, bits_at_join_high,
      bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte]

/-- A field of `punpckhqdq`. -/
theorem field_punpckhqdq : field 64 (punpckqdq 64 x y) j =
    if j = 0 then field 64 x 1 else field 64 y 1 := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp (disch := decide) only [field, punpckqdq, bits_at_join_low, bits_at_join_high,
      bits_at_self,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte]

end fields64

/-- The low field of `plow`. -/
theorem field_plow_zero {w : Nat} (h : w ≤ 128) (x : BitVec 128) :
    field w (plow w x) 0 = field w x 0 := by
  rw [plow, field_zx _ (by omega), field_zx _ (by omega)]

/-- The low half of a sum of words of 32 bits. -/
theorem field_add32 (a b : BitVec 32) : field 16 (a + b) 0 = field 16 a 0 + field 16 b 0 := by
  simp only [field_zero, zero_ext]
  exact BitVec.setWidth_add a b (by decide)

/-- The low half of `madd32` is the sum of the products modulo `2 ^ 16`. -/
theorem field_madd32 (a b : BitVec 32) :
    field 16 (madd32 a b) 0 = field 16 a 0 * field 16 b 0 + field 16 a 1 * field 16 b 1 := by
  have hs : ∀ u : BitVec 16, (u.signExtend 32).setWidth 16 = u := fun u => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h : i < 32 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, h, decide_true,
      Bool.true_and, ite_true]
  have hm : ∀ u v : BitVec 16, field 16 (u.signExtend 32 * v.signExtend 32) 0 = u * v :=
    fun u v => by rw [field_zero, zero_ext, BitVec.setWidth_mul _ _ (by decide), hs, hs]
  exact (field_add32 _ _).trans (by rw [hm, hm]; rfl)

/-! ## The values that cross lanes -/

/-- Lane 0 of `wextract`. -/
theorem zlane_wextract (k : Nat) (x : BitVec 512) : zlane (wextract k x) 0 = zlane x k :=
  zlane_wjoin (sz := V128) (by decide) _

/-- A lane of `shufi64x2`. -/
theorem zlane_shufi64x2 {l : Nat} (h : l < 4) (imm : BitVec 8) (x y : BitVec 512) :
    zlane (shufi64x2 imm x y) l = zlane (if l < 2 then x else y) (imm.toNat / 4 ^ l % 4) := by
  refine (bits_at_of_lanes 4 _ (by decide) l h).trans ?_
  simp only [↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.reducePow, zlane]

/-- A field of a function of the 16-bit fields of one register. -/
theorem field_lanes128_words {j : Nat} (h : j < 32) (f : BitVec 16 → BitVec 16) (x : BitVec 512) :
    field 16 (lanes128 (fun a _ => each8 f a) x x) j = f (field 16 x j) := by
  rw [field_eq_zlane (k := 8) rfl, field_eq_zlane (k := 8) rfl x, lanes128_512]
  refine Eq.trans (congrArg (field 16 · (j % 8))
    (bits_at_both4 _ x x (by decide) (j / 8) (by omega))) ?_
  exact bits_at_each8 f _ (by decide) (j % 8) (by omega)

/-- A field of `permi2w`. -/
theorem field_permi2w {j : Nat} (h : j < 32) (ix x y : BitVec 512) :
    field 16 (permi2w ix x y) j =
      field 16 (if (field 16 ix j).toNat / 32 % 2 = 1 then y else x) ((field 16 ix j).toNat % 32) :=
  field_lanes128_words h _ ix

/-- A lane of `wshuf256`. -/
theorem zlane_wshuf256 {l : Nat} (h : l < 2) (imm : BitVec 8) (x y : BitVec 512) :
    zlane (wshuf256 imm x y) l =
      if l = 0 then zlane x (imm.toNat % 2) else zlane y (imm.toNat / 2 % 2) :=
  zlane_wjoin (sz := V256) h _

/-- `wblendd` at `0xf0`: lane 0 of the first source and lane 1 of the second. -/
theorem zlane_wblendd_f0 {l : Nat} (h : l < 2) (x y : BitVec 512) :
    zlane (wblendd 0xf0#8 x y) l = if l = 0 then zlane x 0 else zlane y 1 := by
  refine (zlane_wjoin (sz := V256) h _).trans ?_
  refine eq_of_field (w := 32) (k := 4) rfl fun j hj => ?_
  refine (bits_at_of_lanes 4 _ (by decide) j hj).trans ?_
  have hl : l = 0 ∨ l = 1 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hl with rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl

/-- A lane of `wperm2`. -/
theorem zlane_wperm2 {l : Nat} (h : l < 2) (imm : BitVec 8) (x y : BitVec 512) :
    zlane (wperm2 imm x y) l = perm2_lane (bits_at imm (4 * l) 4) x y :=
  zlane_wjoin (sz := V256) h _

/-- A byte of `pshufb`. -/
theorem field_pshufb {j : Nat} (h : j < 16) (x ix : BitVec 128) :
    field 8 (pshufb x ix) j =
      if (field 8 ix j).toNat < 128 then field 8 x ((field 8 ix j).toNat % 16) else 0#8 :=
  bits_at_of_lanes 16 _ (by decide) j h

/-- A byte of a rotation by whole bytes. -/
theorem field_rol_bytes {k b : Nat} (hk : k < 8) (hb : b < 8) (u : BitVec 64) :
    field 8 (BitVec.rotateLeft u (8 * k)) b = field 8 u ((b + 8 - k) % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : 8 * k % 64 = 8 * k := by omega
  have hlt : 8 * b + i < 64 := by omega
  simp only [getLsbD_field, BitVec.getLsbD_rotateLeft, h64, hi, hlt, decide_true,
    Bool.true_and]
  by_cases hc : 8 * b + i < 8 * k <;> simp only [hc, ite_true, ite_false] <;> congr 1 <;> omega

/-- `pshufb` at a mask that rotates each 64-bit field by `k` bytes. -/
theorem field_pshufb_rol {k j : Nat} (hk : k < 8) (hj : j < 2) {ix : BitVec 128}
    (hix : ∀ t : Nat, t < 16 → (field 8 ix t).toNat = 8 * (t / 8) + (t % 8 + 8 - k) % 8)
    (x : BitVec 128) : field 64 (pshufb x ix) j = BitVec.rotateLeft (field 64 x j) (8 * k) := by
  refine eq_of_field (w := 8) (k := 8) rfl fun b hb => ?_
  have ht := hix (8 * j + b) (by omega)
  rw [field_rol_bytes hk hb, field_field (k := 8) rfl _ _ hb,
    field_field (k := 8) rfl _ _ (Nat.mod_lt _ (by decide)), field_pshufb (by omega)]
  rw [ite_eq_left (by omega)]
  exact congrArg _ (by omega)

/-- A field of `wmovdw`. -/
theorem field_wmovdw {j : Nat} (h : j < 16) (x : BitVec 512) :
    field 16 (wmovdw x) j = field 16 (field 32 x j) 0 := by
  rw [wmovdw, field_zx _ (by omega), field_zero]
  exact bits_at_each16 _ x (by decide) j h

/-! ## Loads and stores -/

/-- A field of a load is the load of its bytes. -/
theorem field_load_nat_for {k n j : Nat} (a : BitVec 64) (m : Memory) (h : k * j + k ≤ n / 8) :
    field (8 * k) (load_bits a m : BitVec n) j =
      load_bits (a + BitVec.ofNat 64 (k * j)) m := by
  apply BitVec.eq_of_toNat_eq
  rw [field, bits_at, BitVec.setWidth_eq, BitVec.extractLsb'_toNat, toNat_load_bits,
    toNat_load_bits, Nat.mul_div_cancel_left k (by decide), load_nat_of_inside a _ k _ m h,
    Nat.shiftRight_eq_div_pow, Nat.mul_assoc]

/-- A lane of a load of 64 bytes. -/
theorem zlane_read512 {l : Nat} (h : l < 4) (a : BitVec 64) (m : Memory) :
    zlane (load512 a m) l = load128 (a + BitVec.ofNat 64 (16 * l)) m :=
  field_load_nat_for (k := 16) (n := 512) a m (by omega)

/-- A lane of a load of 32 bytes. -/
theorem zlane_read256 {l : Nat} (h : l < 2) (a : BitVec 64) (m : Memory) :
    zlane (zero_ext (load256 a m)) l = load128 (a + BitVec.ofNat 64 (16 * l)) m :=
  (zlane_zx _ (by omega)).trans (field_load_nat_for (k := 16) (n := 256) a m (by omega))

/-- Lane 0 of a lane under zeros. -/
theorem zlane_zx128 (x : BitVec 128) : zlane (zero_ext x) 0 = x := by
  rw [zlane_zx _ (by decide)]
  exact bits_at_self x

/-- A lane of the low 256 bits of a register under zeros, which a store and a load leave. -/
theorem zlane_zx_zx256 {l : Nat} (h : l < 2) (x : BitVec 512) :
    zlane (zero_ext (zero_ext x : BitVec 256)) l = zlane x l :=
  (zlane_zx _ (by omega)).trans (bits_at_ymm x h)

/-- A field of 16 bits of a load of 16 bytes. -/
theorem field16_read128 {j : Nat} (h : j < 8) (a : BitVec 64) (m : Memory) :
    field 16 (load128 a m) j = load16 (a + BitVec.ofNat 64 (2 * j)) m :=
  field_load_nat_for (k := 2) (n := 128) a m (by omega)

/-- A load of 16 bits inside a store of 16 bytes. -/
theorem read16_write128 {j : Nat} (h : j < 8) (a : BitVec 64) (x : BitVec 128) (m : Memory) :
    load16 (a + BitVec.ofNat 64 (2 * j)) (store128 a x m) = field 16 x j := by
  rw [← field16_read128 h, load_store128]

/-- A field of 64 bits of a load of 16 bytes. -/
theorem field64_read128 {j : Nat} (h : j < 2) (a : BitVec 64) (m : Memory) :
    field 64 (load128 a m) j = load64 (a + BitVec.ofNat 64 (8 * j)) m :=
  field_load_nat_for (k := 8) (n := 128) a m (by omega)

/-- A load of 64 bits inside a store of 16 bytes. -/
theorem read64_write128 {j : Nat} (h : j < 2) (a : BitVec 64) (x : BitVec 128) (m : Memory) :
    load64 (a + BitVec.ofNat 64 (8 * j)) (store128 a x m) = field 64 x j := by
  rw [← field64_read128 h, load_store128]

/-- A field of 16 bits of a load of 32 bytes. -/
theorem field16_read256 {j : Nat} (h : j < 16) (a : BitVec 64) (m : Memory) :
    field 16 (load256 a m) j = load16 (a + BitVec.ofNat 64 (2 * j)) m :=
  field_load_nat_for (k := 2) (n := 256) a m (by omega)

/-- A load of 16 bits inside a store of 32 bytes. -/
theorem read16_write256 {j : Nat} (h : j < 16) (a : BitVec 64) (x : BitVec 256) (m : Memory) :
    load16 (a + BitVec.ofNat 64 (2 * j)) (store256 a x m) = field 16 x j := by
  rw [← field16_read256 h, load_store256]

/-- A field of 64 bits of a load of 32 bytes. -/
theorem field64_read256 {j : Nat} (h : j < 4) (a : BitVec 64) (m : Memory) :
    field 64 (load256 a m) j = load64 (a + BitVec.ofNat 64 (8 * j)) m :=
  field_load_nat_for (k := 8) (n := 256) a m (by omega)

/-- A field of 16 bits of a load of 64 bytes. -/
theorem field16_read512 {j : Nat} (h : j < 32) (a : BitVec 64) (m : Memory) :
    field 16 (load512 a m) j = load16 (a + BitVec.ofNat 64 (2 * j)) m :=
  field_load_nat_for (k := 2) (n := 512) a m (by omega)

/-- A load of 16 bits inside a store of 64 bytes. -/
theorem read16_write512 {j : Nat} (h : j < 32) (a : BitVec 64) (x : BitVec 512) (m : Memory) :
    load16 (a + BitVec.ofNat 64 (2 * j)) (store512 a x m) = field 16 x j := by
  rw [← field16_read512 h, load_store512]

/-- A field of 64 bits of a load of 64 bytes. -/
theorem field64_read512 {j : Nat} (h : j < 8) (a : BitVec 64) (m : Memory) :
    field 64 (load512 a m) j = load64 (a + BitVec.ofNat 64 (8 * j)) m :=
  field_load_nat_for (k := 8) (n := 512) a m (by omega)

/-- A load of a lane inside a store of 64 bytes. -/
theorem read128_write512 {l : Nat} (h : l < 4) (a : BitVec 64) (x : BitVec 512) (m : Memory) :
    load128 (a + BitVec.ofNat 64 (16 * l)) (store512 a x m) = zlane x l := by
  rw [← zlane_read512 h, load_store512]

/-- A load of a lane inside a store of the low 32 bytes of a register. -/
theorem read128_write256 {l : Nat} (h : l < 2) (a : BitVec 64) (x : BitVec 512) (m : Memory) :
    load128 (a + BitVec.ofNat 64 (16 * l)) (store256 a (zero_ext x) m) =
      zlane x l := by
  rw [← zlane_read256 h, load_store256, zlane_zx_zx256 h]

end FrodoAsm.X86

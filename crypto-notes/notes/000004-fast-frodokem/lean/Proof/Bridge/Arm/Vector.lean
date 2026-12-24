import Proof.Bridge.Aes
import Proof.Bridge.Arm.Vec

/-!
# Arithmetic, logic and shifts on vectors of aarch64
-/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 FrodoAsm.Arm

theorem below32 (d : BitVec 5) : (d.toNat < 32) = True := eq_true d.isLt

/-- Evaluates the meaning of an instruction on registers given by fields of five bits. -/
macro "means" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Instr.effect, A64.sem, vthree, vthreeEl, vshift, vwrite, below32, lt32, decide_true, decide_false,
    ite_false, $ts,*]
  rfl))

theorem read_q (r : BitVec 5) (s : ArmState) : ((Term.Src.q r).read s).q = s.vregs r := rfl

theorem val_op (s : ArmState) (t : State) (o : Op) (a b c : E) :
    val s t (.op o a b c) = o.eval (val s t a) (val s t b) (val s t c) := rfl
theorem val_c (s : ArmState) (t : State) (v : W) : val s t (.src (.c v)) = v := rfl

/-- The value of an expression over the elements of related registers. -/
macro "values" R:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := first | assumption | omega) only [Term.FQ.eval, Term.FX.eval, read_q, E.add, E.sub, E.and, E.or, E.xor, E.not, E.shl, E.shr, E.op1,
    E.op2, E.nat, E.c, val_op, val_c, Op.eval, Rel.el $R, Rel.lane $R, $ts,*])

theorem elem_both2 (f : W → W → W) (x y : BitVec 128) {j : Nat} (hj : j < 2) :
    elem (both2 f x y) 64 j = f (elem x 64 j) (elem y 64 j) :=
  bits_at_of_lanes 2 _ (by decide) j hj

theorem elem_both4 (f : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec 128) {j : Nat} (hj : j < 4) :
    elem (both4 f x y) 32 j = f (elem x 32 j) (elem y 32 j) :=
  bits_at_of_lanes 4 _ (by decide) j hj

theorem elem_both8 (f : BitVec 16 → BitVec 16 → BitVec 16) (x y : BitVec 128) {j : Nat} (hj : j < 8) :
    elem (both8 f x y) 16 j = f (elem x 16 j) (elem y 16 j) :=
  bits_at_of_lanes 8 _ (by decide) j hj

theorem elem_duplicate {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w) {j : Nat}
    (hj : j < 128 / w) : elem (replicate_to x) w j = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have : w * j + k < 128 ∧ (w * j + k) % w = k := by rcases hw with rfl | rfl | rfl | rfl <;> omega
  simp [elem, getLsbD_replicate_to, hk, this, -BitVec.getLsbD_eq_getElem]

theorem elem_each2 (f : W → W) (x : BitVec 128) {j : Nat} (hj : j < 2) :
    elem (each2 f x) 64 j = f (elem x 64 j) := elem_both2 (fun a _ => f a) x x hj

theorem elem_each4 (f : BitVec 32 → BitVec 32) (x : BitVec 128) {j : Nat} (hj : j < 4) :
    elem (each4 f x) 32 j = f (elem x 32 j) := elem_both4 (fun a _ => f a) x x hj

theorem elem_each8 (f : BitVec 16 → BitVec 16) (x : BitVec 128) {j : Nat} (hj : j < 8) :
    elem (each8 f x) 16 j = f (elem x 16 j) := elem_both8 (fun a _ => f a) x x hj

theorem narrow_shl {w k : Nat} (x : BitVec w) (hw : w ≤ 64) (hk : k < w) :
    x <<< k = (if (BitVec.ofNat 64 k).toNat < 64 then
      x.setWidth 64 <<< (BitVec.ofNat 64 k).toNat else 0).setWidth w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega, show i - k < 64 by omega, -BitVec.getLsbD_eq_getElem]

variable (d n m a : BitVec 5)

theorem sim_add16 : Sim (Term.Ins.vec d .add16 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .add ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := fun j => .add (el n.toNat 16 j) (el m.toNat 16 j)) (by means [])
    fun s t R j hj => by
      values R [Nat.reduceEqDiff, ite_false, elem_both8]
      bv_omega

theorem sim_add64 : Sim (Term.Ins.vec d .add64 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .add ⟨64, 2⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 64 (by decide) (f := fun j => .add (el n.toNat 64 j) (el m.toNat 64 j)) (by means [])
    fun s t R j hj => by values R [ite_true, elem_both2, BitVec.setWidth_eq]

theorem sim_sub16 : Sim (Term.Ins.vec d .sub16 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .sub ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := fun j => .sub (el n.toNat 16 j) (el m.toNat 16 j)) (by means [])
    fun s t R j hj => by
      values R [elem_both8]
      bv_omega

theorem sim_cmhi16 : Sim (Term.Ins.vec d .cmhi16 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .cmhi ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := fun j => maskOf 16 (.op2 .ltu (el m.toNat 16 j) (el n.toNat 16 j)))
    (by means []) fun s t R j hj => by
      values R [elem_both8, maskOf, E.trunc, E.ext, Nat.reduceLT, ite_true, ones_if_above,
        BitVec.toNat_setWidth_of_le, gt_iff_lt]
      split <;> simp only [*, decide_true, decide_false] <;> decide

theorem sim_mla16 (r : BitVec 4) {i : Nat} (hi : i < 8) :
    Sim (Term.Ins.vec d .mlah i (.q d) (.q n) (.q (zero_ext r))).rel
      (plain (.v3el .mla ⟨16, 8⟩ d.toNat n.toNat (zero_ext r : BitVec 5).toNat i)) :=
  have hr : (16 ≤ (zero_ext r : BitVec 5).toNat) = False := eq_false (by have := r.isLt; simp; omega)
  sim_pack 16 (by decide)
    (f := fun j => .add (el d.toNat 16 j) (.op2 .mul (el n.toNat 16 j) (el (zero_ext r : BitVec 5).toNat 16 i)))
    (by means [hr, eq_true (show i < 128 / 16 from hi)]) fun s t R j hj => by
      values R [elem_both8, elem_duplicate]
      simp [elem, BitVec.setWidth_add, BitVec.setWidth_mul]

theorem sval8 (x : BitVec 8) : W.sval (x.setWidth 64) 8 = x.toInt := by revert x; decide +kernel

theorem narrow_ofInt (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem sim_sdot {i : Nat} (hi : i < 4) :
    Sim (Term.Ins.vec d .sdot i (.q d) (.q n) (.q m)).rel
      (plain (.dot true true d.toNat n.toNat m.toNat (some i))) :=
  sim_pack 32 (by decide)
    (f := fun j => (List.range 4).foldl (fun acc t => acc.add (.op2 .mul
      ((el n.toNat 8 (4 * j + t)).sext 8) ((el m.toNat 8 (4 * i + t)).sext 8))) (el d.toNat 32 j))
    (by means [Option.any_some, eq_false (Nat.not_le.2 hi)]) fun s t R j hj => by
      values R [elem_both4, elem_duplicate, List.range, List.range.loop,
        List.foldl, E.sext, Nat.reduceLT, ite_true, dot4, sbyte, sval8]
      simp (disch := omega) only [elem, bits_at_bits_at]
      simp (disch := omega) only [BitVec.setWidth_add, BitVec.setWidth_mul,
        narrow_ofInt, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.add_assoc, Nat.mul_add, ← Nat.mul_assoc,
        BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]

theorem sim_and : Sim (Term.Ins.vec d .and 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .and ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_vec (e := fun l => .and (lane n.toNat l) (lane m.toNat l)) (by means []) fun s t R l hl => by
    values R [BitVec.extractLsb'_and]

theorem extract_not (x : BitVec 128) {l : Nat} (hl : l < 2) :
    (~~~x).extractLsb' (64 * l) 64 = x.extractLsb' (64 * l) 64 ^^^ BitVec.allOnes 64 := by
  rw [BitVec.xor_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [hk, show 64 * l + k < 128 by omega, -BitVec.getLsbD_eq_getElem]

theorem sim_bic : Sim (Term.Ins.vec d .bic 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .bic ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_vec (e := fun l => .and (lane n.toNat l) (lane m.toNat l).not) (by means []) fun s t R l hl => by
    values R [BitVec.extractLsb'_and, extract_not]

theorem sim_eor : Sim (Term.Ins.vec d .eor 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .eor ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_vec (e := fun l => .xor (lane n.toNat l) (lane m.toNat l)) (by means []) fun s t R l hl => by
    values R [BitVec.extractLsb'_xor]

theorem sim_shl16 {k : Nat} (hk : k < 16) : Sim (Term.Ins.vec d .shl16 k (.q n) (.c 0) (.c 0)).rel
    (plain (.vshift .shl false ⟨16, 8⟩ d.toNat n.toNat k)) :=
  sim_pack 16 (by decide) (f := fun j => (el n.toNat 16 j).shl k)
    (by means [eq_false (Nat.not_le.2 hk)]) fun s t R j hj => by
      values R [Nat.reduceEqDiff, ite_false, elem_each8]
      exact narrow_shl _ (by decide) hk

theorem sim_shl32 {k : Nat} (hk : k < 32) : Sim (Term.Ins.vec d .shl32 k (.q n) (.c 0) (.c 0)).rel
    (plain (.vshift .shl false ⟨32, 4⟩ d.toNat n.toNat k)) :=
  sim_pack 32 (by decide) (f := fun j => (el n.toNat 32 j).shl k)
    (by means [eq_false (Nat.not_le.2 hk)]) fun s t R j hj => by
      values R [Nat.reduceEqDiff, ite_false, ite_true, elem_each4]
      exact narrow_shl _ (by decide) hk

theorem sim_shl64 {k : Nat} (hk : k < 64) : Sim (Term.Ins.vec d .shl64 k (.q n) (.c 0) (.c 0)).rel
    (plain (.vshift .shl false ⟨64, 2⟩ d.toNat n.toNat k)) :=
  sim_pack 64 (by decide) (f := fun j => (el n.toNat 64 j).shl k)
    (by means [eq_false (Nat.not_le.2 hk)]) fun s t R j hj => by
      values R [ite_true, elem_each2]
      exact narrow_shl _ (by decide) hk

theorem sim_sri64 {k : Nat} (h0 : 0 < k) (hk : k ≤ 64) : Sim (Term.Ins.vec d .sri64 k (.q d) (.q n) (.c 0)).rel
    (plain (.vshift .sri false ⟨64, 2⟩ d.toNat n.toNat k)) :=
  sim_pack 64 (by decide)
    (f := fun j => .or (if k == 64 then .c 0 else (el n.toNat 64 j).shr k)
      (.and (el d.toNat 64 j) (.c (BitVec.ofNat 64 ((2 ^ 64 - 1) - (2 ^ (64 - k) - 1))))))
    (by means [eq_false (Nat.not_lt.2 hk), beq_eq_false_iff_ne.2 (Nat.ne_of_gt h0)]) fun s t R j hj => by
      have mask : ∀ k, k ≤ 64 → ~~~(BitVec.allOnes 64 >>> k) =
          BitVec.ofNat 64 ((2 ^ 64 - 1) - (2 ^ (64 - k) - 1)) := by decide +kernel
      by_cases e : k = 64
      · subst e
        values R [elem_both2, shift_in, beq_self_eq_true, ite_true, BitVec.setWidth_eq]
        simp [BitVec.ushiftRight_eq_zero]
      · values R [elem_both2, shift_in, beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ite_false,
          BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, ite_eq_left, mask]

theorem sim_aese : Sim (Term.Ins.vec d .aese 0 (.q d) (.q n) (.c 0)).rel (plain (.aes false d.toNat n.toNat)) :=
  sim_pack 32 (by decide) (f := E.aesColumn false fun k => .xor (el d.toNat 8 k) (el n.toNat 8 k))
    (by means []) fun s t R j hj => by
      refine Eq.symm ((congrArg _ (aes_column_eval (s.vregs d ^^^ s.vregs n) _
        (fun k hk => ?_) j hj)).trans ?_)
      · show val s t _ = _
        values R []
        simp [elem, BitVec.extractLsb'_xor]
      · simp [elem, Term.FQ.eval, aese, Fips197.ADDROUNDKEY, read_q]

theorem sim_aesmc : Sim (Term.Ins.vec d .aesmc 0 (.q n) (.c 0) (.c 0)).rel (plain (.aesmc false d.toNat n.toNat)) :=
  sim_pack 32 (by decide) (f := fun j => .op1 (.mixColumn false) (el n.toNat 32 j))
    (by means []) fun s t R j hj => by
      rw [E.op1, val_op, R.el n (by decide) hj, elem, elem, bits_at, bits_at,
        BitVec.setWidth_eq, BitVec.setWidth_eq, mix_column_eval _ j hj]
      simp [Term.FQ.eval, aesmc, read_q]

theorem sim_eor3 : Sim (Term.Ins.vec d .eor3 0 (.q n) (.q m) (.q a)).rel
    (plain (.sha3 .eor3 d.toNat n.toNat m.toNat a.toNat 0)) :=
  sim_vec (e := fun l => .xor (lane n.toNat l) (.xor (lane m.toNat l) (lane a.toNat l))) (by means [])
    fun s t R l hl => by values R [BitVec.extractLsb'_xor, BitVec.xor_assoc]

theorem sim_bcax : Sim (Term.Ins.vec d .bcax 0 (.q n) (.q m) (.q a)).rel
    (plain (.sha3 .bcax d.toNat n.toNat m.toNat a.toNat 0)) :=
  sim_vec (e := fun l => .xor (lane n.toNat l) (.and (lane m.toNat l) (lane a.toNat l).not)) (by means [])
    fun s t R l hl => by values R [BitVec.extractLsb'_xor, BitVec.extractLsb'_and, extract_not]

theorem extract_join (f : W → W) (x : BitVec 128) {l : Nat} (hl : l < 2) :
    (glue (f (bits_at x 64 64)) (f (bits_at x 0 64)) : BitVec 128).extractLsb' (64 * l) 64 =
      f (x.extractLsb' (64 * l) 64) := by
  simpa [elem, each2_eq] using elem_each2 f x hl

theorem extract_rotate_xor (x y : BitVec 128) {l : Nat} (hl : l < 2) :
    (rotate_xor x y).extractLsb' (64 * l) 64 =
      x.extractLsb' (64 * l) 64 ^^^ (y.extractLsb' (64 * l) 64).rotateLeft 1 := by
  simpa only [bits_at, BitVec.setWidth_eq] using bits_at_rotate_xor x y l hl

theorem extract_xor_rotate (k : Nat) (x y : BitVec 128) {l : Nat} (hl : l < 2) :
    (xor_rotate k x y).extractLsb' (64 * l) 64 =
      (x.extractLsb' (64 * l) 64 ^^^ y.extractLsb' (64 * l) 64).rotateRight k := by
  simpa only [bits_at, BitVec.setWidth_eq] using bits_at_xor_rotate k x y l hl

theorem sim_rax1 : Sim (Term.Ins.vec d .rax1 0 (.q n) (.q m) (.c 0)).rel
    (plain (.sha3 .rax1 d.toNat n.toNat m.toNat 0 0)) :=
  sim_vec (e := fun l => .xor (lane n.toNat l) (.op2 .rol (lane m.toNat l) (.nat 1))) (by means [])
    fun s t R l hl => by
      values R [extract_rotate_xor]
      rfl

theorem sim_xar (k : BitVec 6) : Sim (Term.Ins.vec d .xar k.toNat (.q n) (.q m) (.c 0)).rel
    (plain (.sha3 .xar d.toNat n.toNat m.toNat 0 k.toNat)) :=
  sim_vec (e := fun l => if k.toNat == 0 then .xor (lane n.toNat l) (lane m.toNat l)
      else .op2 .rol (.xor (lane n.toNat l) (lane m.toNat l)) (.nat (64 - k.toNat)))
    (by means [eq_false (Nat.not_le.2 (show k.toNat < 64 from k.isLt))]) fun s t R l hl => by
      have := k.isLt
      by_cases e : k.toNat = 0
      · values R [extract_xor_rotate, e, beq_self_eq_true, ite_true]
        exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, -BitVec.getLsbD_eq_getElem]
      · values R [extract_xor_rotate, beq_eq_false_iff_ne.2 e,
          Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight,
          Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt (show 64 - k.toNat < 64 by omega)]
        grind

end FrodoAsm.Bridge.Arm

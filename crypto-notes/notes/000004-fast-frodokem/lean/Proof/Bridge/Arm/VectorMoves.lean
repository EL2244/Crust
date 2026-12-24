import Proof.Bridge.Arm.Vector

/-!
# Moves and permutations of elements on aarch64
-/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 FrodoAsm.Arm

variable (d n m : BitVec 5)

theorem sim_dupxh : Sim (Term.Ins.vec d .dupxh 0 (Term.zsrc n) (.c 0) (.c 0)).rel (plain (.dupGen ⟨16, 8⟩ d.toNat n.toNat)) := by
  have rd32 : rd (max 32 16) n.toNat = some (if n = 31 then .c 0 else (zreg n).trunc 32) := by
    revert n; decide
  refine sim_pack 16 (by decide) (f := fun _ => (if n = 31 then .c 0 else (zreg n).trunc 32).trunc 16)
    (by means [ne32, rd32]) fun s t R j hj => ?_
  have := eval_zreg R n (fun _ => 0) s.PC fun _ => 0
  values R [Nat.reduceEqDiff, ite_false, elem_duplicate, ← this]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  split
  next h => subst h; simp [zreg, E.trunc, E.ext, E.op1, E.c, E.eval, Src.eval, Op.eval, getLsbD_ext]
  next =>
    simp [E.trunc, E.ext, E.op1, E.eval, Op.eval, getLsbD_ext, hk, show k < 32 by omega,
      -BitVec.getLsbD_eq_getElem]

theorem sim_dupxd : Sim (Term.Ins.vec d .dupxd 0 (Term.zsrc n) (.c 0) (.c 0)).rel (plain (.dupGen ⟨64, 2⟩ d.toNat n.toNat)) :=
  sim_pack 64 (by decide) (f := fun _ => zreg n) (by means [ne32, show max 32 64 = 64 from rfl, rd_z])
    fun s t R j hj => by
      values R [ite_true, elem_duplicate, BitVec.setWidth_eq]
      exact (eval_zreg R ..).symm

theorem sim_duph {i : Nat} (hi : i < 8) :
    Sim (Term.Ins.vec d .duph i (.q n) (.c 0) (.c 0)).rel (plain (.dupEl ⟨16, 8⟩ d.toNat n.toNat i)) :=
  sim_pack 16 (by decide) (f := fun _ => el n.toNat 16 i)
    (by means [eq_false (show ¬ 128 / 16 ≤ i by omega)]) fun s t R j hj => by
      values R [elem_duplicate]
      simp [elem]

theorem sim_insd {i : Nat} (hi : i < 2) :
    Sim (Term.Ins.vec d .insd (64 * i) (.q d) (Term.zsrc n) (.c 0)).rel (plain (.insGen 64 d.toNat i n.toNat)) :=
  sim_pack 64 (by decide) (f := fun j => if j == i then zreg n else el d.toNat 64 j)
    (by means [ne32, show max 32 64 = 64 from rfl, rd_z, eq_false (show ¬ 128 / 64 ≤ i by omega)]) fun s t R j hj => by
      have z : val s t (zreg n) = ((Term.zsrc n).read s).x := eval_zreg R ..
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals
        values R [Nat.reduceBEq, ite_true, Bool.false_eq_true, ite_false, z, BitVec.setWidth_eq]
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [elem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', getLsbD_put_bits]
        grind

theorem sim_umov {d : BitVec 5} (hd : d ≠ 31#5) (n : BitVec 5) {i : Nat} (hi : i < 2) :
    Sim (Term.Ins.gen d .half i (.q n) (.c 0)).rel (plain (.umov 64 d.toNat n.toNat i)) :=
  sim_gen (e := el n.toNat 64 i) (by means [ne32, wr_x hd, eq_false (show ¬ 128 / 64 ≤ i by omega)])
    fun s t R => by
      values R [BitVec.setWidth_eq]
      simp [elem]

theorem sim_movi (x : Nat) : Sim (Term.Ins.vec d .movi 0 (.c x) (.c 0) (.c 0)).rel (plain (.movi true d.toNat (BitVec.ofNat 64 x))) :=
  sim_vec (e := fun _ => .c (BitVec.ofNat 64 x)) (by means []) fun _ _ _ _ hl => extract_join (fun _ => BitVec.ofNat 64 x) 0 hl

/-- The element that a permutation puts at place `j`. -/
def moved (op : V3) (w : Nat) (n m : BitVec 5) (j : Nat) : E :=
  (permute op ⟨w, 128 / w⟩ n.toNat m.toNat j).getD (.c 0)

theorem forall_lt_succ {P : Nat → Prop} {k : Nat} (h : ∀ j, j < k → P j) (hk : P k) :
    ∀ j, j < k + 1 → P j := fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) (· ▸ hk)

/-- Compares the two sides at each place. -/
macro "places" R:ident : tactic => `(tactic| (
  simp only [Nat.reduceDiv]
  repeat' first | apply forall_lt_succ | exact fun _ h => absurd h (Nat.not_lt_zero _)
  all_goals
    values $R [moved, permute, Option.getD, Nat.reduceMod, Nat.reduceBEq, Nat.reduceDiv, Nat.reduceLT,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true]
    simp (disch := decide) only [elem, Nat.reduceEqDiff, ite_true, ite_false, transpose, unzip,
      bits_at_join_low, bits_at_join_high,
      bits_at_bits_at, bits_at_of_lanes_inside, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceMod]
    simp (disch := omega) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]))

theorem sim_trn1_8 : Sim (Term.Ins.vec d .trn1b 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn1 ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 8 (by decide) (f := moved .trn1 8 n m) (by means []) fun s t R => by places R

theorem sim_trn1_16 : Sim (Term.Ins.vec d .trn1h 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn1 ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := moved .trn1 16 n m) (by means []) fun s t R => by places R

theorem sim_trn1_32 : Sim (Term.Ins.vec d .trn1s 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn1 ⟨32, 4⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 32 (by decide) (f := moved .trn1 32 n m) (by means []) fun s t R => by places R

theorem sim_trn1_64 : Sim (Term.Ins.vec d .trn1d 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn1 ⟨64, 2⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 64 (by decide) (f := moved .trn1 64 n m) (by means []) fun s t R => by places R

theorem sim_trn2_8 : Sim (Term.Ins.vec d .trn2b 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn2 ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 8 (by decide) (f := moved .trn2 8 n m) (by means []) fun s t R => by places R

theorem sim_trn2_16 : Sim (Term.Ins.vec d .trn2h 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn2 ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := moved .trn2 16 n m) (by means []) fun s t R => by places R

theorem sim_trn2_32 : Sim (Term.Ins.vec d .trn2s 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn2 ⟨32, 4⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 32 (by decide) (f := moved .trn2 32 n m) (by means []) fun s t R => by places R

theorem sim_trn2_64 : Sim (Term.Ins.vec d .trn2d 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .trn2 ⟨64, 2⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 64 (by decide) (f := moved .trn2 64 n m) (by means []) fun s t R => by places R

theorem sim_uzp1_8 : Sim (Term.Ins.vec d .uzp1b 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .uzp1 ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 8 (by decide) (f := moved .uzp1 8 n m) (by means []) fun s t R => by places R

theorem sim_uzp1_16 : Sim (Term.Ins.vec d .uzp1h 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .uzp1 ⟨16, 8⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 16 (by decide) (f := moved .uzp1 16 n m) (by means []) fun s t R => by places R

theorem sim_uzp1_32 : Sim (Term.Ins.vec d .uzp1s 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .uzp1 ⟨32, 4⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 32 (by decide) (f := moved .uzp1 32 n m) (by means []) fun s t R => by places R

theorem sim_uzp2_8 : Sim (Term.Ins.vec d .uzp2b 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .uzp2 ⟨8, 16⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 8 (by decide) (f := moved .uzp2 8 n m) (by means []) fun s t R => by places R

theorem sim_uzp2_32 : Sim (Term.Ins.vec d .uzp2s 0 (.q n) (.q m) (.c 0)).rel
    (plain (.v3 .uzp2 ⟨32, 4⟩ d.toNat n.toNat m.toNat)) :=
  sim_pack 32 (by decide) (f := moved .uzp2 32 n m) (by means []) fun s t R => by places R

end FrodoAsm.Bridge.Arm

import Proof.X86.LaneRun

/-!
# The 32 lanes of a state as a list

`regs32 l` reads register `j` as entry `j` of a list `l` of 32 words. With the lanes of a state
written this way, a run of `Proof/X86/LaneRun.lean` is evaluated by `simp` register by register,
since a register write becomes a list with one entry changed. The file also gives the two
`truth_table` truth tables that the Keccak routine uses.
-/

namespace FrodoAsm.X86

/-- The lanes that the list is: lane `j` is entry `j`. -/
def regs32 (l : List (BitVec 64)) : BitVec 5 → BitVec 64 := fun j => l.getD j.toNat 0

/-- Writing lane `d` of `regs32 l` gives the list with entry `d` replaced. -/
theorem upd_regs32 (l : List (BitVec 64)) (d : BitVec 5) (x : BitVec 64) (h : l.length = 32) :
    upd (regs32 l) d x = regs32 (l.set d.toNat x) := by
  have hd : d.toNat < l.length := h ▸ d.isLt
  funext j
  by_cases hj : j = d
  · subst hj
    rw [upd_same, regs32, List.getD_eq_getElem?_getD, List.getElem?_set_self hd, Option.getD_some]
  · have hne : d.toNat ≠ j.toNat := fun h => hj (BitVec.eq_of_toNat_eq h.symm)
    rw [upd_ne _ _ _ _ hj, regs32, regs32, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne hne]

/-- The lanes of any state are those of a list. -/
theorem regs32_eta (L : BitVec 5 → BitVec 64) :
    L = regs32 [L 0#5, L 1#5, L 2#5, L 3#5, L 4#5, L 5#5, L 6#5, L 7#5, L 8#5, L 9#5, L 10#5,
      L 11#5, L 12#5, L 13#5, L 14#5, L 15#5, L 16#5, L 17#5, L 18#5, L 19#5, L 20#5, L 21#5,
      L 22#5, L 23#5, L 24#5, L 25#5, L 26#5, L 27#5, L 28#5, L 29#5, L 30#5, L 31#5] := by
  have key : ∀ n : Nat, n < 32 → L (BitVec.ofNat 5 n) =
      regs32 [L 0#5, L 1#5, L 2#5, L 3#5, L 4#5, L 5#5, L 6#5, L 7#5, L 8#5, L 9#5, L 10#5,
        L 11#5, L 12#5, L 13#5, L 14#5, L 15#5, L 16#5, L 17#5, L 18#5, L 19#5, L 20#5, L 21#5,
        L 22#5, L 23#5, L 24#5, L 25#5, L 26#5, L 27#5, L 28#5, L 29#5, L 30#5, L 31#5]
        (BitVec.ofNat 5 n) := by
    intro n hn
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _
    | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
    | n + 32, hn => exact absurd hn (by omega)
  funext j
  have h := key j.toNat j.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- The truth table `0x96` is the exclusive or of the three. -/
theorem truth_table_xor (x y z : BitVec 64) : truth_table 0x96#8 x y z = x ^^^ y ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_truth_table, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- The truth table `0xd2` is `χ` of Keccak: the first with the bits that the third has and the
second has not exclusive-ored in. -/
theorem truth_table_chi (x y z : BitVec 64) :
    truth_table 0xd2#8 x y z = x ^^^ (~~~y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_truth_table, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

end FrodoAsm.X86

import Proof.Bridge.Arm.Base
import Proof.Common.Subword

/-!
# An instruction that writes one register

`sim_pack` reduces a vector instruction to one equation for each element of its result.
-/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

/-- Element `j` of `w` bits. -/
def elem (x : BitVec 128) (w j : Nat) : BitVec w := bits_at x (w * j) w

theorem getLsbD_ext (x : W) (lo len k : Nat) :
    (x.ext lo len).getLsbD k = (decide (k < len) && x.getLsbD (lo + k)) := by
  by_cases h : k < 64
  · rw [W.ext, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [h, BitVec.getLsbD]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h), BitVec.getLsbD_of_ge x (lo + k) (by omega)]

theorem getLsbD_orAll (s : ArmState) (t : State) (l : List E) (k : Nat) :
    (val s t (A64.orAll l)).getLsbD k = l.any fun e => (val s t e).getLsbD k := by
  induction l using A64.orAll.induct with
  | case1 => simp [A64.orAll, val, E.c, E.eval, Src.eval]
  | case2 e => simp [A64.orAll]
  | case3 e r h ih =>
    rw [A64.orAll, List.any_cons, ← ih]
    · exact BitVec.getLsbD_or ..
    · exact h

theorem sim_pack (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {d : BitVec 5}
    {g : Term.FQ} {n : Nat} {a b c : Term.Src} {f : Nat → E} {i : Instr}
    (hm : Instr.effect i = some { sets := A64.vset d.toNat 128 (A64.pack w f) })
    (h : ∀ s t, Rel s t → ∀ j, j < 128 / w →
      elem (g.eval n (a.read s) (b.read s) (c.read s)) w j = (val s t (f j)).setWidth w) :
    Sim (Term.Ins.vec d g n a b c).rel i := by
  refine sim_vec hm fun s t R l hl => ?_
  by_cases h64 : w = 64
  · subst h64
    simpa [elem, A64.pack] using h s t R l hl
  have lt : w < 64 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have part (a : E) (q : Nat) (hq : q < 64 / w) : (val s t ((a.trunc w).shl (q * w))).getLsbD k =
      (decide (q = k / w) && (val s t a).getLsbD (k % w)) := by
    have : q * w < 64 := by rcases hw with rfl | rfl | rfl | rfl <;> omega
    simp only [val, E.trunc, lt, ite_true, E.shl, E.ext, E.op1, E.op2, E.nat, E.eval, Src.eval, Op.eval,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q * w < 2 ^ 64 by omega), this,
      BitVec.getLsbD_shiftLeft, getLsbD_ext, hk, decide_true, Bool.true_and, Nat.zero_add]
    by_cases e : q = k / w
    · have : k - q * w = k % w ∧ ¬ k < q * w ∧ k % w < w := by
        rcases hw with rfl | rfl | rfl | rfl <;> omega
      simp [← e, this]
    · have : k < q * w ∨ ¬ k - q * w < w := by rcases hw with rfl | rfl | rfl | rfl <;> omega
      rcases this with h | h <;> simp [e, h]
  have hq : k / w < 64 / w ∧ l * (64 / w) + k / w < 128 / w ∧ k % w < w ∧
      w * (l * (64 / w) + k / w) + k % w = 64 * l + k := by
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  have := congrArg (·.getLsbD (k % w)) (h s t R _ hq.2.1)
  simp only [elem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hq.2.2.1, hq.2.2.2,
    decide_true, Bool.true_and] at this
  rw [A64.pack, ite_eq_right (by simpa using h64), getLsbD_orAll, List.any_map, BitVec.getLsbD_extractLsb',
    this, Bool.eq_iff_iff]
  simp only [hk, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, Function.comp]
  constructor
  · exact fun b => ⟨_, hq.1, by rw [part _ _ hq.1, b]; simp⟩
  · rintro ⟨q, a, b⟩
    rw [part _ _ a, Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.1 ▸ b.2

variable {s : ArmState} {t : State}

theorem Rel.lane (R : Rel s t) (n : BitVec 5) {l : Nat} (hl : l < 2) :
    val s t (A64.lane n.toNat l) = (s.vregs n).extractLsb' (64 * l) 64 := (R.vec n l hl).symm

theorem Rel.el (R : Rel s t) (n : BitVec 5) {w j : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hj : j < 128 / w) :
    val s t (A64.el n.toNat w j) = (elem (s.vregs n) w j).setWidth 64 := by
  by_cases h64 : w = 64
  · subst h64
    simpa [elem, A64.el] using R.lane n hj
  have hq : j * w / 64 < 2 ∧ 64 * (j * w / 64) + j * w % 64 = w * j ∧ j * w % 64 + w ≤ 64 := by
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  rw [A64.el, ite_eq_right (by simpa using h64)]
  show W.ext (val s t (A64.lane ..)) _ _ = _
  rw [R.lane n hq.1]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_ext, elem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hk]
  by_cases e : k < w
  · simp [e, show j * w % 64 + k < 64 by omega, ← Nat.add_assoc, hq.2.1]
  · simp [e]

end FrodoAsm.Bridge.Arm

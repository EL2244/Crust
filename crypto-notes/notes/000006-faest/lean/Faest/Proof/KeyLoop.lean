import Faest.Spec.KeyLoop
import Faest.Proof.ProbBasic
import Faest.Proof.AvgReg
/-! The theorem of `Faest/Spec/KeyLoop.lean`. -/
namespace Faest
open Prog hiding pure bind

theorem avg_reject {n : Nat} (hn : 2 ≤ n) (c : Rat) (g : BitVec n → Rat) :
    (avg fun k : BitVec n => if k.getLsbD 0 && k.getLsbD 1 then c else g k) =
      (3 * (avg fun t : Fin 3 => avg fun hi : BitVec (n - 2) => g (BitVec.ofNat n (4 * hi.toNat + t.val))) + c) / 4 := by
  have hp : 2 ^ n = 4 * 2 ^ (n - 2) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, Nat.pow_add, Nat.add_sub_cancel_left]
  have r : Reg fun p : Fin 4 × BitVec (n - 2) => BitVec.ofNat n (4 * p.2.toNat + p.1.val) := by
    refine .of_inj_card (by rw [card_prod, card_fin, card_bitVec, card_bitVec, hp]) fun a b h => ?_
    have := congrArg BitVec.toNat h
    have := a.2.isLt; have := b.2.isLt; have := a.1.isLt; have := b.1.isLt
    simp only [BitVec.toNat_ofNat] at *
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
    exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  have low (h : Nat) (t : Fin 4) :
      ((BitVec.ofNat n (4 * h + t.val)).getLsbD 0 && (BitVec.ofNat n (4 * h + t.val)).getLsbD 1) = true ↔ t = 3 := by
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have three (f : Fin 3 → Rat) : avg f = (f 0 + f 1 + f 2) / 3 := by
    show (f 0 + (f 1 + (f 2 + 0))) / 3 = _; grind
  have four (f : Fin 4 → Rat) : avg f = (f 0 + f 1 + f 2 + f 3) / 4 := by
    show (f 0 + (f 1 + (f 2 + (f 3 + 0)))) / 4 = _; grind
  rw [← r, avg_prod]
  simp only [low]
  rw [four, three]
  simp only [Fin.reduceEq, ite_false, ite_true, avg_const]
  exact (by grind : ∀ x y z : Rat, (x + y + z + c) / 4 = (3 * ((x + y + z) / 3) + c) / 4) _ _ _

theorem quarter_step (n : Nat) (a b : Rat) : (3 * b + (1 / 4 ^ n * a + (1 - 1 / 4 ^ n) * b)) / 4 =
    1 / 4 ^ (n + 1) * a + (1 - 1 / 4 ^ (n + 1)) * b := by
  have : (1 : Rat) / 4 ^ (n + 1) = 1 / 4 ^ n / 4 := by
    simp only [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.mul_comm]
  rw [this]; generalize (1 : Rat) / 4 ^ n = u; grind

theorem Ctx.keyLoop_law (C : Ctx) (hl : 2 ≤ C.P.lam) (n) (f : Option (C.Key × PK C.P) → Rat) :
    (C.keyLoop n).expect f = 1 / 4 ^ n * f none + (1 - 1 / 4 ^ n) * C.keyGen.expect fun kp => f (some kp) := by
  induction n with
  | zero => simp only [keyLoop, expect_pure]; grind
  | succ n ih =>
    rw [← quarter_step, ← ih, keyLoop, expect_bind, expect_bits]
    simp only [keyGen, expect_unif, expect_bind, expect_bits, expect_pure]
    rw [← avg_reject hl _ fun k => avg fun x => f (some (k, ⟨x, C.owf x k⟩))]
    refine avg_congr fun k => ?_
    split
    · rfl
    · simp only [expect_bind, expect_bits, expect_pure]

theorem keyLoop : KeyLoop := fun s T b n f =>
  Ctx.keyLoop_law _ (by show 2 ≤ s.params.lam; clear f T; cases s <;> decide) n f

end Faest

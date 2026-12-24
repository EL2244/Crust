import Aggregate.Circuit.Statement.Fidelity.Run
import Aggregate.Honest.Statement.Permutation
import Aggregate.Outer.Proof.Keccak.Steps
/-! # The rounds on machine words are those of the relation -/
open Aggregate.Iop.Fidelity Aggregate.Iop.Keccak

open Finset

namespace Aggregate.Honest.Permutation

open Aggregate.Iop.Fields

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bz_xor (a b : Bool) : bz (a ^^ b) = bz a + bz b := by cases a <;> cases b <;> decide
theorem bz_and (a b : Bool) : bz (a && b) = bz a * bz b := by cases a <;> cases b <;> decide
theorem bz_not (a : Bool) : bz (!a) = bz a + 1 := by cases a <;> decide

def bits (a : Lanes) : State (ZMod 2) := fun x y z => bz ((a x y).getLsbD z)

theorem get_keep (f : Lanes) : get (keep f) = f := by
  funext x y
  have h : x.val + 5 * y.val < 25 := by omega
  have e1 : Fin.ofNat 5 (x.val + 5 * y.val) = x := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e2 : Fin.ofNat 5 ((x.val + 5 * y.val) / 5) = y := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [get, keep, Array.getD, Array.size_ofFn, h, dite_true, Array.getInternal_eq_getElem,
    Array.getElem_ofFn, e1, e2]

theorem rot (w : BitVec 64) (r z : Fin 64) : (w.rotateLeft r.val).getLsbD z = w.getLsbD (z - r).val := by
  have hr := r.isLt
  have hz := z.isLt
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr, Fin.sub_def]
  by_cases h : z.val < r.val
  · simp only [h, decide_true, cond_true, if_true]; congr 1; omega
  · simp only [h, hz, decide_false, decide_true, cond_false, Bool.true_and, if_false]; congr 1; omega

theorem bits_theta (a : Lanes) : bits (theta a) = Iop.Keccak.theta (bits a) := by
  funext x y z
  have h : ∀ w : BitVec 64, (w.rotateLeft 1).getLsbD z = w.getLsbD (z - 1).val := fun w => rot w 1 z
  simp only [bits, theta, Iop.Keccak.theta, col, BitVec.getLsbD_xor, h, bz_xor, Fin.sum_univ_five, add_assoc]

theorem offs_eq : ∀ x y : Fin 5, offs.getD (x.val + 5 * y.val) 0 = (RHO x y).val := by decide

theorem bits_rho (a : Lanes) : bits (rho a) = rhoStep (bits a) := by
  funext x y z; simp only [bits, rho, rhoStep, offs_eq, rot]

theorem bits_chi (a : Lanes) : bits (chi a) = Iop.Keccak.chi (bits a) := by
  funext x y z
  simp only [bits, chi, Iop.Keccak.chi, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, z.isLt,
    decide_true, Bool.true_and, bz_xor, bz_and, bz_not]

theorem bits_iota (rc : ℕ) (a : Lanes) : bits (iota rc a) = Iop.Keccak.iota rc (bits a) := by
  funext x y z
  simp only [bits, iota, Iop.Keccak.iota, BitVec.getLsbD_xor, bz_xor]
  split_ifs
  · rw [BitVec.getLsbD_ofNat]; simp [bz, bitOf]
  · simp [bz]

theorem consts_eq : ∀ j < 2, ∀ i < 6, consts.getD (6 * j + i) 0 = Iop.Keccak.rc j i := by decide

theorem bits_round (rc : ℕ) (v : Array (BitVec 64)) : bits (get (round rc v)) =
    Iop.Keccak.iota rc (Iop.Keccak.chi (piStep (rhoStep (Iop.Keccak.theta (bits (get v)))))) := by
  have p : ∀ a, bits (pi a) = piStep (bits a) := fun _ => rfl
  simp only [round, get_keep, bits_iota, bits_chi, p, bits_rho, bits_theta]

theorem bits_run {j : ℕ} (hj : j < 2) (v : Array (BitVec 64)) :
    ∀ i ≤ 6, bits (get (run j v i)) = Iop.Keccak.run j (bits (get v)) i
  | 0, _ => rfl
  | i + 1, h => by
    rw [run, bits_round, bits_run hj v i (by omega), consts_eq j hj i (by omega), Iop.Keccak.run]

theorem bits_unit (a : Lanes) (x y : Fin 5) (z : Fin 64) :
    bz (((run 1 (run 0 (keep a) 6) 6).getD (x.val + 5 * y.val) 0).getLsbD z) =
      Iop.Keccak.run 1 (Iop.Keccak.run 0 (bits a) 6) 6 x y z := by
  have h := bits_run (by omega : 1 < 2) (run 0 (keep a) 6) 6 le_rfl
  rw [bits_run (j := 0) (by omega) (keep a) 6 le_rfl, get_keep] at h
  rw [← h]
  generalize run 1 (run 0 (keep a) 6) 6 = o
  rfl

theorem bit_wd (w : UInt64) (z : Fin 64) : Iop.bit β (wd w) z = bz (w.toBitVec.getLsbD z) := bit_word _ _

theorem unit_sound {t : ℕ → UInt64} {id : ℕ} (h : unit t id = true) :
    UnitRel limbs (fun v => wd (t v)) id := by
  intro c h49 h64
  have hc := beq_iff_eq.1 (List.all_eq_true.1 h (c - 49) (List.mem_range.2 (by omega)))
  rw [show 49 + (c - 49) = c by omega] at hc
  refine eq_ofBits fun z => ?_
  set l := if c < 56 then c - 49 else c - 39 with hl
  have e : (if c - 49 < 7 then c - 49 else c - 49 + 10) =
      (Fin.ofNat 5 l).val + 5 * (Fin.ofNat 5 (l / 5)).val := by
    simp only [Fin.val_ofNat, hl]; split_ifs <;> omega
  rw [bit_wd, hc, e, bits_unit, ← half_form one_lt_two, ← half_form two_pos]
  refine congrArg (fun A => half 1 (half 0 A) (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)) z) ?_
  funext x y z
  have : lane x y < 25 := by unfold lane; omega
  change bz ((if lane x y < 16 then (t (unitCol id (lane x y))).toBitVec else if 17 ≤ lane x y then
    (t (unitCol id (lane x y - 1))).toBitVec else 0).getLsbD z) = _
  generalize lane x y = n at this ⊢
  beta_reduce
  by_cases a : n < 16
  · rw [if_pos a, if_pos a, if_pos (by omega), bit_wd]
  by_cases b : 17 ≤ n
  · rw [if_neg a, if_neg a, if_pos b, if_pos b, if_pos (by omega), bit_wd]
  · rw [if_neg a, if_neg a, if_neg b, if_neg b]; simp [bz]

end Aggregate.Honest.Permutation

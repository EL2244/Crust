import Routines.Proof.Arith
import Routines.Code.Ntt
import Routines.Code.Pack
/-! The hints: HintBitPack step by step, and HighBits and LowBits on numbers. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf
open MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
open Classical
open Sig.Encode (packRows packRow weightTo weight hintBitPack)
open Sig.Polys (hintBit)
/-- The inner loop of Algorithm 20 after j places. -/
def rowTo (h : Nat → Bool) (st : List Nat × Nat) (j : Nat) : List Nat × Nat :=
  (List.range j).foldl (fun st j => if h j then (st.1.set st.2 j, st.2 + 1) else st) st
theorem rowTo_succ (h : Nat → Bool) (st : List Nat × Nat) (j : Nat) : rowTo h st (j + 1) =
    if h j then ((rowTo h st j).1.set (rowTo h st j).2 j, (rowTo h st j).2 + 1) else rowTo h st j := by
  rw [rowTo, foldl_range_succ]; rfl
theorem packRows_succ (h : Nat → Nat → Bool) (i : Nat) : packRows h (i + 1) =
    ((rowTo (h i) (packRows h i) 256).1.set (55 + i) (rowTo (h i) (packRows h i) 256).2, (rowTo (h i) (packRows h i) 256).2) := rfl
theorem packRows_weight (h : Nat → Nat → Bool) (i : Nat) : (packRows h i).2 = weightTo h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show (packRow (h i) (packRows h i)).2 = weightTo h i + (Sig.Encode.ones (h i)).length
    unfold packRow
    rw [show packRows h i = ((packRows h i).1, weightTo h i) by rw [← ih], Sig.Encode.fold_eq]; rfl

theorem high_low (x : Nat) (hx : x < 8380417) :
    Rounding.highBits 261888 x = (((x + 261887) / 523776 % 16 : Nat) : Int) ∧
      (0 < Rounding.lowBits 261888 x ↔ (x + 261887) / 523776 * 523776 < x) := by
  have a := Rounding.decompose_cases Sig.Polys.valid (x : Int)
  generalize Rounding.highBits 261888 x = r1 at *
  generalize Rounding.lowBits 261888 x = r0 at *
  simp only [Int.reduceSub, Int.reduceMul] at a
  omega
theorem toList_wr (a : Vec) (i v : Nat) : (wr a i v).toList = a.toList.set i v := by simp [wr]

end MlDsa.Code

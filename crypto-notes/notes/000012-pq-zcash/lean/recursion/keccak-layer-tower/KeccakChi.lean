import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! Keccak chi on one 5-bit row, and its inverse of AND depth 2. -/
namespace LayeredSumcheck.KeccakChi

def chi (a : ZMod 5 → ZMod 2) : ZMod 5 → ZMod 2 := fun i => a i + (1 + a (i+1)) * a (i+2)

/-- a_i = b_i + (1+b_{i+1}) t_{i+2},  t_i = b_i + (1+b_{i+1}) b_{i+2}. -/
def chiInv (b : ZMod 5 → ZMod 2) : ZMod 5 → ZMod 2 :=
  fun i => b i + (1 + b (i+1)) * (fun j => b j + (1 + b (j+1)) * b (j+2)) (i+2)

theorem chiInv_chi : ∀ a, chiInv (chi a) = a := by decide +kernel
theorem chi_chiInv : ∀ b, chi (chiInv b) = b := by decide +kernel

/-- The intermediate word t is chi b. -/
theorem chiInv_eq (b : ZMod 5 → ZMod 2) (i : ZMod 5) :
    chiInv b i = b i + (1 + b (i+1)) * chi b (i+2) := rfl

end LayeredSumcheck.KeccakChi
#print axioms LayeredSumcheck.KeccakChi.chiInv_chi
#print axioms LayeredSumcheck.KeccakChi.chi_chiInv

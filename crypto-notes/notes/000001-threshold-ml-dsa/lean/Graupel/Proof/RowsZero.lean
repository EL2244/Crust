import Common.Tools.Prog
import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.RowsSpec
import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Function
open Graupel.Reshare.Range (chance rpow_lt_nat real_rpow_pow)
open Graupel (RQ)

theorem bits {Q : ℕ} {a b : ℝ} (p p' : ℕ) (ha : a * (20 : ℕ) = p) (hb : b * (20 : ℕ) = p') (h : 2 ^ p < Q ^ 20 ∧ Q ^ 20 < 2 ^ p') :
    Bits Q a b := ⟨rpow_lt_nat Q p 20 (by norm_num) ha h.1,
  lt_of_pow_lt_pow_left₀ 20 (by positivity) (by rw [real_rpow_pow hb]; exact_mod_cast h.2)⟩

end Graupel.Proof.Rows

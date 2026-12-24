import Refine.Flat203.Proof.Same.RegAbs
import Refine.Flat203.Proof.Own.Twist
import Refine.Flat203.Proof.Model.Registered
/-! # The suite of the registered form and the fields of this build -/
noncomputable section
namespace Refine.Flat203.Code
open Aggregate.Iop Refine.Flat aggregate_flat_verify_203
open Refine.Flat203.Listed (suite tag)

theorem ofWords_limbs (w : ℕ → Word) : ofWords w = suite.limbs fun i => w i := limbs fun l => Fields.word (w l)
theorem suited : Flat203.Reg.Suited suite := Flat203.Reg.suited_three
theorem suite_d : suite.d = nw := rfl
theorem suite_hw : suite.hw = hw := rfl
theorem suite_Y : suite.Y = twist := rfl
theorem suite_g : suite.g₂ ≤ 11 := by decide
theorem labels_eq : roundLabel = "aggregate/flat-" ++ tag ++ "-round" ∧ treeLabel = "aggregate/flat-" ++ tag ++ "-tree" ∧
    keyLabel = "aggregate/flat-" ++ tag ++ "-key" ∧ listLabel = "aggregate/flat-" ++ tag ++ "-list" := by decide

end Refine.Flat203.Code

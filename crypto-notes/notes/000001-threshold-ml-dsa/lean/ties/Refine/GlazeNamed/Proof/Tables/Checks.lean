import Refine.GlazeNamed.Proof.Tables.Curve
import Refine.Glaze.Proof.Tables.Fine
/-! # The tables against the fine series -/
noncomputable section
namespace Refine.Glaze.Tb
open Aeneas Aeneas.Std Rust glaze

/-- Row i of a table lies within 2^-85 of the fine series, and its slope is at most 2^i up to |2 x| = 3. -/
def fits (i : ℕ) (c r : List ℤ) : Bool := monos c fun a => ders a fun d => decide (c.length = 32 ∧
  size (add (scale (2 ^ 38) c) (scale (-1) r)) ≤ 2 ^ 65 ∧ value 3 (d.map (|·|)) ≤ 2 ^ 113 * 2 ^ i)
def Fits (rows : Std.Array (Std.Array I128 32#usize) 7#usize) (r : List (List ℤ)) : Prop :=
  ∀ i < 7, fits i (ints (rows.val[i]!).val) (r.getD i []) = true
instance (rows r) : Decidable (Fits rows r) := by unfold Fits; infer_instance

theorem normal_fits : Fits tables.NORMAL fineNormal := by unfold tables.NORMAL; decide +kernel
theorem high_fits : Fits tables.RADIUS_HIGH fineHigh := by unfold tables.RADIUS_HIGH; decide +kernel
theorem low_fits : Fits tables.RADIUS_LOW fineLow := by unfold tables.RADIUS_LOW; decide +kernel
/-- Where the curves begin and end. -/
theorem marks : monos (fineNormal.getD 0 []) (fun a => monos (fineNormal.getD 7 []) fun b => monos (fineHigh.getD 0 []) fun c =>
    monos (fineHigh.getD 7 []) fun d => monos (fineLow.getD 0 []) fun e => monos (fineLow.getD 7 []) fun f => ders c fun c' => ders e fun e' =>
    decide (value (-2) a = 0 ∧ 17 * 2 ^ 151 ≤ value 2 b ∧ value (-2) c = value (-2) e ∧ 17 * 2 ^ 151 ≤ value 2 d ∧
      value 2 f ≤ 16 * 2 ^ 151 ∧ |value (-2) c' + value (-2) e'| * 2 ^ 100 ≤ value (-2) c')) = true := by decide +kernel

end Refine.Glaze.Tb

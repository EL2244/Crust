import Refine.Glaze.Proof.Tables.Cosines
/-! # KEEP and LOG2 against Taylor polynomials, in cosines -/
noncomputable section
namespace Refine.Glaze.Tb
open Aeneas Aeneas.Std Rust glaze Nat

/-- The first 30 terms of exp(w / 16), over 16^29 29!. -/
def expTerm (m : ℕ) : ℤ := 16 ^ (29 - m) * ((29)! / m ! : ℕ)
theorem keep_size : size (add (scale (16 ^ 29 * (29)!) (ints tables.KEEP.val)) (scale (-2 ^ 112) (horner 4 (-7) ((List.range 30).map expTerm)))) ≤
    16 ^ 29 * (29)! * (71 * 2 ^ 30) ∧ (ints tables.KEEP.val).length = 16 := by
  unfold tables.KEEP; decide +kernel
/-- The first 110 terms of -ln(1 - w / 8), over 8^110 110!. -/
def logTerm (m : ℕ) : ℤ := if m = 0 then 0 else 8 ^ (110 - m) * ((110)! / m : ℕ)
/-- The same sum at w = 4, which is near ln 2. -/
def lnTwo : ℤ := ((List.range 111).map fun m => logTerm m * 4 ^ m).sum
theorem scale_add (k : ℤ) : ∀ a b, scale k (add a b) = add (scale k a) (scale k b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => congrArg₂ List.cons (mul_add k x y) (scale_add k a b)
theorem scale_comm (k j : ℤ) (a : List ℤ) : scale k (scale j a) = scale j (scale k a) := by
  simp only [scale, List.map_map, Function.comp_def, mul_left_comm]
theorem scale_twice (k : ℤ) : ∀ a, scale k (twice a) = twice (scale k a)
  | [] => rfl
  | x :: c => by rw [twice, scale_add, scale_add]; simp only [scale, List.map, mul_zero, twice]
theorem horner_scale (α β k : ℤ) : ∀ a, horner α β (scale k a) = scale k (horner α β a)
  | [] => rfl
  | x :: a => by
    rw [horner, scale_add, scale_add, scale_comm k α, scale_comm k β, scale_twice, ← horner_scale α β k a]; rfl
theorem log_size : size (add (scale lnTwo (ints tables.LOG2.val)) (scale (-2 ^ 112) (horner (-1) 2 ((List.range 111).map logTerm)))) ≤
    8 ^ 110 * (110)! * (237 * 2 ^ 19) ∧ (ints tables.LOG2.val).length = 32 ∧ size (ints tables.LOG2.val) ≤ 2 ^ 113 := by
  -- The terms share the factor 2^99; the polynomial is computed without it.
  rw [show (List.range 111).map logTerm = scale (2 ^ 99) ((List.range 111).map (logTerm · / 2 ^ 99)) by decide +kernel,
    horner_scale]
  unfold tables.LOG2 lnTwo; decide +kernel

end Refine.Glaze.Tb

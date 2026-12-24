import RimeCapped.Proof.Rows.OffersProgram
import RimeCapped.Statement.Rows
/-! # The kernel runs the program on the eight rows -/
namespace RimeCapped.Rows.Packed

/-- The tilt in the unit 2^-24, its normaliser in the unit 2^-32, and the number of doublings, for each row. -/
def tilts : List (ℕ × ℕ × ℕ) :=
  [(16737203, 97712801528, 15), (16737301, 97717120515, 15), (16739887, 126775730865, 15), (16739887, 126775730865, 15),
   (16763181, 134199477312, 17), (16755049, 126233077096, 16), (16761158, 133919169411, 17), (16770438, 179029656668, 18)]
def rowOk (r : Ints) : Bool := let x := tilts.getD (r.number - 1) default
  decide (0 < r.L) && check r.L (fun b => min ((r.edge b - r.d0) ^ 3) r.cap) r.S0 x.1 x.2.1 x.2.2
theorem rows_ok : ∀ r ∈ rows, rowOk r = true := by decide +kernel
/-- A control: the test fails at the second row once the bound on the score is higher by 4. -/
theorem control : check 24 (fun b => min ((min b (24 - b) - 6) ^ 3) 140) 31340 16737301 97717120515 15 = false := by decide +kernel
end RimeCapped.Rows.Packed

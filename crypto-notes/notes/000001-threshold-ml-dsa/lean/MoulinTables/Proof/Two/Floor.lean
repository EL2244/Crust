import MoulinTables.Statement.Claims

/-! # The floor of a row is at most that of three rounds -/
namespace MoulinTables
open MoulinCores (bits)

theorem Row.floor_le (r : Row) (Q h m : ℕ) : r.floor Q h m ≤ MoulinTables.floor Q h m := by
  have : bits r.farBits ≤ bits Row.three.farBits := Real.rpow_le_rpow_of_exponent_le one_le_two (by cases r <;> norm_num [Row.farBits])
  simp only [MoulinTables.floor, Row.floor]
  gcongr

end MoulinTables

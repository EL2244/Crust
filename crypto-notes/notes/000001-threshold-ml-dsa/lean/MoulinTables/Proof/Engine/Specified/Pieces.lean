import MoulinTables.Statement.Engine.Specified
import MoulinTables.Statement.Two.Engine.Specified

/-! # Refused strings under one seed -/
namespace MoulinTables
theorem prime_strings : prime * ((2 ^ 64 - 1) / prime) = 18446391881109819807 := by decide +kernel
theorem Run.pieceFigure : Run.PieceFigure := by
  unfold Run.PieceFigure; rw [prime_strings]; norm_num [Common.q]
theorem Two.Run.pieceFigure : Two.Run.PieceFigure := by
  unfold Two.Run.PieceFigure; rw [prime_strings]; norm_num [Common.q]
end MoulinTables

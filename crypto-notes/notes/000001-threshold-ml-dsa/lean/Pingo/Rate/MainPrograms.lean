import Pingo.Rate.Proof.Programs

/-! # Pingo: forgery under the integer programs, with a number for the rate -/
namespace Pingo.Rate
theorem roundedPrograms : RoundedPrograms := rounded_programs
theorem rangedPrograms : RangedPrograms := ranged_programs
theorem stockPrograms : StockPrograms := stock_programs
theorem programBits : ProgramBits := program_bits
end Pingo.Rate

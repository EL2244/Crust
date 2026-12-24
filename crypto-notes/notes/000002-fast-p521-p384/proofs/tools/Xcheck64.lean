import Isa.A64.CrossCheck
/-- xcheck64 [--each] [--cc=COMPILER] [compiler flags] FILES: the AArch64 parser against GNU as (Isa/A64/CrossCheck.lean) -/
def main (args : List String) : IO UInt32 := Isa.A64.CrossCheck.main args

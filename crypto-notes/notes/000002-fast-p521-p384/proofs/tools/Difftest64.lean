import Isa.A64.DiffTest
/-- difftest64 FORMS: the AArch64 model against records of a processor (Isa/A64/DiffTest.lean) -/
def main (args : List String) : IO UInt32 := Isa.A64.DiffTest.main args

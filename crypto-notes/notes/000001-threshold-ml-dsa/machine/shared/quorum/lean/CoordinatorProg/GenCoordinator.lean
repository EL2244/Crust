import CoordinatorProg.PhaseEntry
import CoordinatorProg.Plain
/-! Tool: prints the program of the coordinator. It is built as a native program. No theorem uses it. -/
def main (args : List String) : IO UInt32 := Threshold.Lang.Plain.main Threshold.JCode.shippedR args

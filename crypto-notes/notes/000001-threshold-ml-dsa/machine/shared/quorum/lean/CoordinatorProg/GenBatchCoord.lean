import CoordinatorProg.BatchEntry
import CoordinatorProg.Plain
/-! Tool: prints the program of the coordinator of a batch. It is built as a native program. No theorem uses it. -/
def main (args : List String) : IO UInt32 := Threshold.Lang.Plain.main Threshold.JCode.shippedL args

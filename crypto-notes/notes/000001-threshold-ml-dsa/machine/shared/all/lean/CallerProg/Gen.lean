import CallerProg.Code
import CallerProg.Typed
/-! Tool: prints the tests of the calling program. No theorem uses it. -/
def main (args : List String) : IO UInt32 := Threshold.Lang.Typed.main Threshold.CCode.shipped args

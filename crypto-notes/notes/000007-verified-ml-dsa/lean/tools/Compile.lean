import OnBinary.ToolBuild
import OnProgram.Code
/-! Compile DIR x64|a64 writes the binary, and the Lean modules that hold its bytes and the hints for the validator. It is not trusted. -/
open MlDsa.PCode in
def main (args : List String) : IO UInt32 :=
  Small.Tool.mainW [keygen, sign, sign_mu, quick, quick_mu, verify] (fun S C => (C.wide (S.L.map (·.1))).vec) args

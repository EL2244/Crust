import BlakeMatrices.RowGenerator
open GeneratorSemantics
set_option Elab.async false
set_option maxRecDepth 100000
theorem GeneratorSemantics.cm0 : chkMain 0 4 = true := by decide +kernel
theorem GeneratorSemantics.cm24 : chkMain 24 4 = true := by decide +kernel
theorem GeneratorSemantics.cm48 : chkMain 48 4 = true := by decide +kernel
theorem GeneratorSemantics.cm72 : chkMain 72 4 = true := by decide +kernel
theorem GeneratorSemantics.cm96 : chkMain 96 4 = true := by decide +kernel
theorem GeneratorSemantics.cm120 : chkMain 120 4 = true := by decide +kernel
theorem GeneratorSemantics.cm144 : chkMain 144 4 = true := by decide +kernel
theorem GeneratorSemantics.cm168 : chkMain 168 4 = true := by decide +kernel
theorem GeneratorSemantics.cm192 : chkMain 192 4 = true := by decide +kernel
theorem GeneratorSemantics.cm216 : chkMain 216 4 = true := by decide +kernel
theorem GeneratorSemantics.cm240 : chkMain 240 4 = true := by decide +kernel
theorem GeneratorSemantics.cm264 : chkMain 264 4 = true := by decide +kernel
theorem GeneratorSemantics.cm288 : chkMain 288 4 = true := by decide +kernel
theorem GeneratorSemantics.cm312 : chkMain 312 4 = true := by decide +kernel
theorem GeneratorSemantics.cOut : chkOut = true := by decide +kernel
theorem GeneratorSemantics.cT1 : chkTail 168 12 = true := by decide +kernel
theorem GeneratorSemantics.cT2 : chkTail 184 72 = true := by decide +kernel
theorem GeneratorSemantics.cConst : Dump.consts = [166, 167, 168, 176, 180, 184, 188, 189, 190, 191, 192, 193, 56] := by decide

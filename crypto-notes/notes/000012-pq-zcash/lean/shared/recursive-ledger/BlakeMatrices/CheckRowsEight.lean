import BlakeMatrices.RowGenerator
open GeneratorSemantics
set_option Elab.async false
set_option maxRecDepth 100000
theorem GeneratorSemantics.cm8 : chkMain 8 4 = true := by decide +kernel
theorem GeneratorSemantics.cm32 : chkMain 32 4 = true := by decide +kernel
theorem GeneratorSemantics.cm56 : chkMain 56 4 = true := by decide +kernel
theorem GeneratorSemantics.cm80 : chkMain 80 4 = true := by decide +kernel
theorem GeneratorSemantics.cm104 : chkMain 104 4 = true := by decide +kernel
theorem GeneratorSemantics.cm128 : chkMain 128 4 = true := by decide +kernel
theorem GeneratorSemantics.cm152 : chkMain 152 4 = true := by decide +kernel
theorem GeneratorSemantics.cm176 : chkMain 176 4 = true := by decide +kernel
theorem GeneratorSemantics.cm200 : chkMain 200 4 = true := by decide +kernel
theorem GeneratorSemantics.cm224 : chkMain 224 4 = true := by decide +kernel
theorem GeneratorSemantics.cm248 : chkMain 248 4 = true := by decide +kernel
theorem GeneratorSemantics.cm272 : chkMain 272 4 = true := by decide +kernel
theorem GeneratorSemantics.cm296 : chkMain 296 4 = true := by decide +kernel
theorem GeneratorSemantics.cm320 : chkMain 320 4 = true := by decide +kernel

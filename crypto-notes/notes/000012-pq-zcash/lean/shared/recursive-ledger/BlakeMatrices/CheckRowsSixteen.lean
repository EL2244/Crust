import BlakeMatrices.RowGenerator
open GeneratorSemantics
set_option Elab.async false
set_option maxRecDepth 100000
theorem GeneratorSemantics.cm16 : chkMain 16 4 = true := by decide +kernel
theorem GeneratorSemantics.cm40 : chkMain 40 4 = true := by decide +kernel
theorem GeneratorSemantics.cm64 : chkMain 64 4 = true := by decide +kernel
theorem GeneratorSemantics.cm88 : chkMain 88 4 = true := by decide +kernel
theorem GeneratorSemantics.cm112 : chkMain 112 4 = true := by decide +kernel
theorem GeneratorSemantics.cm136 : chkMain 136 4 = true := by decide +kernel
theorem GeneratorSemantics.cm160 : chkMain 160 4 = true := by decide +kernel
theorem GeneratorSemantics.cm184 : chkMain 184 4 = true := by decide +kernel
theorem GeneratorSemantics.cm208 : chkMain 208 4 = true := by decide +kernel
theorem GeneratorSemantics.cm232 : chkMain 232 4 = true := by decide +kernel
theorem GeneratorSemantics.cm256 : chkMain 256 4 = true := by decide +kernel
theorem GeneratorSemantics.cm280 : chkMain 280 4 = true := by decide +kernel
theorem GeneratorSemantics.cm304 : chkMain 304 4 = true := by decide +kernel
theorem GeneratorSemantics.cm328 : chkMain 328 4 = true := by decide +kernel

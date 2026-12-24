import NistP.Inversion.Tree
/-! Small cases of the long searches, some true and some false: again.py controls asks both programs for the same verdicts. -/
open NistP.Inversion
axiom a._native.control.ax_1 : Tree.checkBits {} halfDelta 16 30 1 0 1 0 = true
axiom b._native.control.ax_1 : Tree.checkBits {} halfDelta 16 36 3 0 1 0 = true
axiom c._native.control.ax_1 : Tree.checkBits {} halfDelta 16 42 1 1 2 1 = true
axiom d._native.control.ax_1 : Tree.checkBits {P := 8, beta := 20} periodThree 24 58 1 0 1 0 = true
axiom e._native.control.ax_1 : Tree.checkBits {P := 8, beta := 20} periodThree 24 70 1 0 1 0 = true

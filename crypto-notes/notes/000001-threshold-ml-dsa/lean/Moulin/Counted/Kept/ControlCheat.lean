import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Term
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
namespace Cost.Kept.Control
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)

def keyB : Code := .pair (.num 0) (.ite (ap .sub .fst .fst) (.pair (.num 0) (.pair (.num 1) (.num 0))) (.num 0))
def keyA : Code := .pair (.num 0) (.num 0)
def cheat (R : Code) : Code := .ite (.comp .fst (.comp .ask keyB)) (.ite (.comp .fst (.comp .ask keyA)) R (.num 0)) R
end Cost.Kept.Control

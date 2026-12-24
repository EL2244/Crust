import MoulinProg.StaticTab
import Lang.LogicRefl
/-! Tables for the static checks. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

def allE : List Proc := entries.map entry
def plainL : List Proc := plainT.onto []
def linkL : List Proc := linkT.onto []
def usedAt (k : Nat) (hi : Bool) : Bool := Nat.testBit levelBits (2 * (k % levelMod) + hi.toNat)
def costOf (k : Nat) : Nat := (costT.find k).getD 0
def topOk (p : Proc) : Bool := okHere usedAt p.body (p.head.env true) && (p.head.env true).arr 1 && (p.head.env true).arr 4 &&
  (p.head.env true).arr 5 && bareHere p.body && (costHere costOf p.body).any (· < 2 ^ 31) && !(p.head.env true).arr 0
end Threshold.JPf

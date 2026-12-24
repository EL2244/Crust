import Aggregate.Circuit.Statement.Slot

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

def fwF (i : ℕ) : ℕ := if i < 384 then (1 + i / 16) * 256 + (240 + i % 16) else if i < 1152 then 6016 + i else 0

theorem fr_eq : fr = (List.range 1152).map fwF := by decide +kernel

theorem fw_eq : fw = fwF := by
  funext i
  unfold fw
  rw [fr_eq]
  by_cases h : i < 1152
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    unfold fwF
    rw [if_neg (by omega), if_neg h]

def sLF : SibLayout8 where
  xof i := if i.val < 17 then st i.val tXof else st (i.val - 17) tU
  d i := fwF (96 + i.val)
  cw i := fwF (128 + i.val)
  th i := fwF (160 + i.val)
  sw i := fwF (181 + i.val)
  jb i := fwF (293 + i.val)
  eq i := fwF (300 + i.val)
  col := fwF 452
  sp := fwF 453
  sibOut := 2 ^ tl - 16

theorem sL_eq : sL = sLF := by
  unfold sL sLF
  rw [fw_eq]

end Aggregate.Circuit.Rounds.Circ.Slot

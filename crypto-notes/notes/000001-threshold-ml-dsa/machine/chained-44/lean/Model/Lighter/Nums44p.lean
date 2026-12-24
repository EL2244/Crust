import Model.Lighter.Nums
import Model.Lighter.Rows44p
/-! The constants of the proof for the row of rank one for ML-DSA-44. -/
namespace Lighter
def num44p : Num where
  eps := mq 7114 10 17
  pmax := mq 76901 10 5
  plo := mq 7542 10 4
  d0 := mq 44 10 17
  d1 := mq 6 10 9
  xt := mq 1054 10 10
  epsW := mq 2052 10 22
  dW := mq 1 2 228
  fj := mq 2288 10 12
  w := mq 10000005967 10 10
  cA := mq 69701 10 26
  cB := mq 1649 10 26
  Bt := fun i => if i then mq 2277 10 6 else mq 141 10 5
  f := fun i => if i then mq 1195 10 12 else mq 195 10 11
  r := fun i => if i then mq 11 10 17 else mq 96 10 17
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 125 10 16 else mq 281 10 16
  l' := fun i => if i then mq 13 1 0 else mq 8 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 15 10 5 else mq 67 10 7) else if l then mq 25 10 5 else mq 15 10 6
  τ := fun i l => if i then (if l then mq 19 2 206 else mq 13 2 72) else if l then mq 25 2 205 else mq 89 2 74
  l := fun i l => if i then (if l then mq 99 1 0 else mq 16 1 0) else if l then mq 37 1 0 else mq 9 1 0
  m := fun i l => if i then (if l then mq 549 2 207 else mq 1 2 67) else if l then mq 549 2 207 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 774, 1100, 1350, 1560, 1740, 1910, 2060, 2210, 2340, 2470, 2590, 2710, 2820, 2930, 3040, 3140, 3240, 3330, 3430, 3520, 3610, 3700, 3780, 3870, 3950, 4030, 4110, 4190, 4270, 4340, 4420, 4490] k 0) 10 15
    else mq (List.getD [0, 108, 152, 186, 215, 241, 264, 285, 305, 323, 341, 358, 374, 389, 404, 419, 433, 446, 459, 472, 485, 497, 509, 520, 532, 543, 554, 565, 576, 586, 596, 607, 617] k 0) 10 14
  sj := fun k => mq (List.getD [2011, 133000, 187700, 229900, 265700, 297400, 326000, 351800, 376800, 399000, 421200, 442000, 462000, 480600, 499200, 517800, 535000, 551400, 567200, 583600, 599400, 614400, 629400, 643100, 658100, 671700, 685300, 698900, 712500, 725300, 737500, 751100, 763300] k 0) 10 17
  om := fun k => mq (List.getD [6116, 6020, 5922, 5822, 5721, 5618, 5513, 5406, 5297, 5185, 5071, 4955, 4835, 4713, 4587, 4458, 4325, 4187, 4045, 3898, 3745, 3586, 3419, 3244, 3058, 2861, 2649, 2418, 2163, 1873, 1529, 1082, 0] k 0) 10 6
def p44p : Rat := mq 3844623078745731058951 10 22
end Lighter

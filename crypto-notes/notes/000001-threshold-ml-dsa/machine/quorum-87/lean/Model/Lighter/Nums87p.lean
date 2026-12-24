import Model.Lighter.Nums
import Model.Lighter.Rows87p
/-! The constants of the proof for the row of rank one for ML-DSA-87. -/
namespace Lighter
def num87p : Num where
  eps := mq 4794 10 17
  pmax := mq 76179 10 5
  plo := mq 7504 10 4
  d0 := mq 11 10 16
  d1 := mq 56 10 9
  xt := mq 162 10 9
  epsW := mq 1996 10 22
  dW := mq 1 2 356
  fj := mq 1488 10 12
  w := mq 10000009413 10 10
  cA := mq 34273 10 26
  cB := mq 8554 10 27
  Bt := fun i => if i then mq 2547 10 6 else mq 1418 10 6
  f := fun i => if i then mq 1326 10 12 else mq 6726 10 13
  r := fun i => if i then mq 21 10 17 else mq 5 10 17
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 955 10 17 else mq 318 10 17
  l' := fun i => if i then mq 15 1 0 else mq 8 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 27 10 5 else mq 51 10 7) else if l then mq 98 10 6 else mq 17 10 7
  τ := fun i l => if i then (if l then mq 123 2 339 else mq 93 2 75) else if l then mq 75 2 336 else mq 89 2 74
  l := fun i l => if i then (if l then mq 492 1 0 else mq 18 1 0) else if l then mq 100 1 0 else mq 9 1 0
  m := fun i l => if i then (if l then mq 549 2 335 else mq 1 2 67) else if l then mq 549 2 335 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 717, 1020, 1250, 1440, 1610, 1770, 1910, 2050, 2170, 2290, 2400, 2510, 2620, 2720, 2820, 2910, 3010, 3100, 3180, 3270, 3350, 3430, 3510, 3590, 3670, 3750, 3820, 3890, 3970, 4040, 4110, 4180] k 0) 10 15
    else mq (List.getD [0, 289, 409, 502, 579, 648, 710, 768, 821, 871, 919, 964, 1010, 1050, 1090, 1130, 1170, 1210, 1240, 1280, 1310, 1340, 1380, 1410, 1440, 1470, 1500, 1530, 1560, 1580, 1610, 1640, 1670] k 0) 10 15
  sj := fun k => mq (List.getD [2011, 77350, 110000, 134800, 155300, 173600, 190800, 206000, 220900, 233900, 246900, 258700, 270700, 282400, 293100, 303900, 313800, 324500, 334000, 342900, 352400, 360900, 369800, 378400, 386900, 395500, 404000, 411600, 419300, 427400, 435000, 442700, 450300] k 0) 10 17
  om := fun k => mq (List.getD [7283, 7169, 7052, 6934, 6813, 6690, 6565, 6438, 6308, 6175, 6039, 5900, 5758, 5612, 5463, 5309, 5150, 4987, 4818, 4642, 4460, 4270, 4072, 3863, 3642, 3407, 3154, 2879, 2575, 2230, 1821, 1288, 0] k 0) 10 6
def p87p : Rat := mq 3808529488927965510097 10 22
end Lighter

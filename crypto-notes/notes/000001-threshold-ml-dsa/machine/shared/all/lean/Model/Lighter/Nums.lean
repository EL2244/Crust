import Model.Lighter.Model
import Model.Lighter.Coin
/-! The constants of the proof for the four rows. -/
namespace Lighter
def num65 : Num where
  eps := mq 8022 10 17
  pmax := mq 69336 10 5
  plo := mq 6821 10 4
  d0 := mq 12 10 15
  d1 := mq 67 10 8
  xt := mq 724 10 9
  epsW := mq 2571 10 22
  dW := mq 1 2 292
  fj := mq 1273 10 12
  w := mq 1000003193 10 9
  cA := mq 53316 10 26
  cB := mq 1232 10 26
  Bt := fun i => if i then mq 4601 10 6 else mq 3553 10 6
  f := fun i => if i then mq 1011 10 12 else mq 7722 10 13
  r := fun i => if i then mq 23 10 17 else mq 83 10 19
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 176 10 16 else mq 172 10 16
  l' := fun i => if i then mq 40 1 0 else mq 25 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 52 10 5 else mq 94 10 7) else if l then mq 46 10 5 else mq 92 10 7
  τ := fun i l => if i then (if l then mq 1 2 270 else mq 67 2 76) else if l then mq 41 2 274 else mq 107 2 76
  l := fun i l => if i then (if l then mq 1891 1 0 else mq 52 1 0) else if l then mq 740 1 0 else mq 32 1 0
  m := fun i l => if i then (if l then mq 549 2 271 else mq 1 2 67) else if l then mq 549 2 271 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 819, 1160, 1430, 1650, 1850, 2030, 2190, 2350, 2490, 2630, 2770, 2890, 3020, 3140, 3250, 3360, 3470, 3580, 3680, 3780, 3880, 3980, 4080, 4170, 4260, 4350, 4440, 4530, 4620, 4710, 4790, 4880] k 0) 10 15
    else mq (List.getD [0, 474, 670, 822, 950, 1070, 1170, 1270, 1360, 1440, 1520, 1590, 1670, 1740, 1810, 1870, 1930, 2000, 2060, 2120, 2170, 2230, 2290, 2340, 2390, 2440, 2500, 2550, 2600, 2650, 2690, 2740, 2790] k 0) 10 15
  sj := fun k => mq (List.getD [2011, 94670, 134100, 165000, 190500, 213800, 234400, 253300, 271600, 287800, 303900, 319500, 333900, 348700, 362600, 375100, 387600, 400600, 413200, 424800, 436000, 447700, 459300, 470500, 480800, 491100, 501900, 512200, 522500, 532800, 542600, 552000, 562300] k 0) 10 17
  om := fun k => mq (List.getD [10890, 10720, 10550, 10370, 10190, 10000, 9813, 9623, 9428, 9230, 9027, 8819, 8607, 8389, 8165, 7935, 7698, 7454, 7201, 6939, 6667, 6383, 6086, 5774, 5443, 5092, 4714, 4304, 3849, 3334, 2722, 1925, 0] k 0) 10 6
def num65p : Num where
  eps := mq 7982 10 17
  pmax := mq 69377 10 5
  plo := mq 6825 10 4
  d0 := mq 13 10 15
  d1 := mq 67 10 8
  xt := mq 7198 10 10
  epsW := mq 2571 10 22
  dW := mq 1 2 292
  fj := mq 1715 10 12
  w := mq 100000319 10 8
  cA := mq 84365 10 26
  cB := mq 1975 10 26
  Bt := fun i => if i then mq 4587 10 6 else mq 3543 10 6
  f := fun i => if i then mq 2512 10 13 else mq 1696 10 12
  r := fun i => if i then mq 24 10 18 else mq 99 10 18
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 653 10 17 else mq 655 10 17
  l' := fun i => if i then mq 40 1 0 else mq 25 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 2 10 4 else mq 35 10 7) else if l then mq 18 10 5 else mq 35 10 7
  τ := fun i l => if i then (if l then mq 65 2 276 else mq 67 2 76) else if l then mq 83 2 275 else mq 107 2 76
  l := fun i l => if i then (if l then mq 1868 1 0 else mq 52 1 0) else if l then mq 733 1 0 else mq 32 1 0
  m := fun i l => if i then (if l then mq 549 2 271 else mq 1 2 67) else if l then mq 549 2 271 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 225, 318, 391, 452, 506, 555, 600, 643, 683, 721, 757, 792, 826, 859, 890, 921, 951, 980, 1010, 1040, 1070, 1090, 1120, 1150, 1170, 1200, 1220, 1250, 1270, 1290, 1320, 1340] k 0) 10 15
    else mq (List.getD [0, 123, 174, 213, 246, 275, 302, 326, 349, 371, 391, 411, 430, 448, 465, 482, 499, 515, 530, 546, 561, 575, 589, 603, 617, 631, 644, 657, 670, 683, 695, 707, 720] k 0) 10 14
  sj := fun k => mq (List.getD [2011, 125100, 177000, 216700, 250200, 279700, 307200, 331600, 355000, 377400, 397700, 418100, 437400, 455700, 473000, 490300, 507600, 523900, 539100, 555400, 570700, 585000, 599200, 613500, 627800, 641900, 655300, 668400, 681700, 694900, 707100, 719400, 732600] k 0) 10 17
  om := fun k => mq (List.getD [10880, 10710, 10540, 10360, 10180, 9990, 9803, 9613, 9419, 9221, 9018, 8811, 8598, 8381, 8157, 7927, 7691, 7446, 7194, 6932, 6660, 6377, 6080, 5768, 5438, 5087, 4710, 4299, 3845, 3330, 2719, 1923, 0] k 0) 10 6
def num87 : Num where
  eps := mq 4793 10 17
  pmax := mq 76183 10 5
  plo := mq 7505 10 4
  d0 := mq 11 10 16
  d1 := mq 56 10 9
  xt := mq 162 10 9
  epsW := mq 1949 10 22
  dW := mq 1 2 356
  fj := mq 8717 10 13
  w := mq 10000009416 10 10
  cA := mq 14784 10 26
  cB := mq 3919 10 27
  Bt := fun i => if i then mq 2547 10 6 else mq 1417 10 6
  f := fun i => if i then mq 5333 10 13 else mq 6892 10 13
  r := fun i => if i then mq 28 10 18 else mq 1 10 17
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 56 10 16 else mq 541 10 17
  l' := fun i => if i then mq 15 1 0 else mq 8 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 22 10 5 else mq 3 10 6) else if l then mq 2 10 4 else mq 29 10 7
  τ := fun i l => if i then (if l then mq 123 2 339 else mq 93 2 75) else if l then mq 75 2 336 else mq 89 2 74
  l := fun i l => if i then (if l then mq 492 1 0 else mq 18 1 0) else if l then mq 100 1 0 else mq 9 1 0
  m := fun i l => if i then (if l then mq 549 2 335 else mq 1 2 67) else if l then mq 549 2 335 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 250, 354, 433, 501, 560, 614, 664, 711, 754, 796, 836, 874, 910, 945, 979, 1020, 1050, 1080, 1110, 1140, 1170, 1200, 1230, 1250, 1280, 1310, 1330, 1360, 1380, 1410, 1430, 1460] k 0) 10 15
    else mq (List.getD [0, 242, 342, 418, 483, 541, 592, 640, 685, 727, 766, 804, 840, 875, 909, 941, 972, 1010, 1040, 1070, 1090, 1120, 1150, 1170, 1200, 1230, 1250, 1270, 1300, 1320, 1350, 1370, 1390] k 0) 10 15
  sj := fun k => mq (List.getD [2011, 34860, 49280, 60230, 69640, 77910, 85340, 92270, 98770, 104800, 110600, 116100, 121300, 126300, 131200, 135900, 141000, 145800, 150000, 154300, 157800, 162100, 166300, 169900, 173400, 177600, 181200, 184000, 188200, 191100, 195300, 198100, 201700] k 0) 10 17
  om := fun k => mq (List.getD [7285, 7170, 7054, 6935, 6814, 6692, 6567, 6439, 6309, 6176, 6040, 5902, 5759, 5614, 5464, 5310, 5151, 4988, 4819, 4643, 4461, 4271, 4073, 3864, 3643, 3407, 3155, 2880, 2576, 2231, 1822, 1288, 0] k 0) 10 6
def num44 : Num where
  eps := mq 7113 10 17
  pmax := mq 76902 10 5
  plo := mq 7542 10 4
  d0 := mq 44 10 17
  d1 := mq 6 10 9
  xt := mq 1054 10 10
  epsW := mq 2004 10 22
  dW := mq 1 2 228
  fj := mq 187 10 11
  w := mq 10000005968 10 10
  cA := mq 54822 10 26
  cB := mq 1255 10 26
  Bt := fun i => if i then mq 2277 10 6 else mq 141 10 5
  f := fun i => if i then mq 8245 10 13 else mq 1677 10 12
  r := fun i => if i then mq 37 10 17 else mq 13 10 16
  z := fun i => if i then mq 1 2 46 else mq 1 2 46
  ro := fun i => if i then mq 262 10 16 else mq 283 10 16
  l' := fun i => if i then mq 13 1 0 else mq 8 1 0
  m' := fun i => if i then mq 1 2 58 else mq 1 2 58
  κ := fun i l => if i then (if l then mq 31 10 5 else mq 14 10 6) else if l then mq 3 10 4 else mq 15 10 6
  τ := fun i l => if i then (if l then mq 19 2 206 else mq 13 2 72) else if l then mq 25 2 205 else mq 89 2 74
  l := fun i l => if i then (if l then mq 99 1 0 else mq 16 1 0) else if l then mq 37 1 0 else mq 9 1 0
  m := fun i l => if i then (if l then mq 549 2 207 else mq 1 2 67) else if l then mq 549 2 207 else mq 1 2 67
  s := fun i k => if i then mq (List.getD [0, 680, 962, 1180, 1370, 1530, 1680, 1810, 1940, 2060, 2170, 2280, 2380, 2480, 2580, 2670, 2760, 2840, 2930, 3010, 3090, 3170, 3250, 3320, 3400, 3470, 3540, 3610, 3680, 3750, 3820, 3880, 3950] k 0) 10 15
    else mq (List.getD [0, 105, 148, 182, 210, 235, 257, 278, 297, 316, 333, 349, 365, 380, 394, 408, 422, 435, 448, 461, 473, 485, 496, 508, 519, 530, 541, 551, 562, 572, 582, 592, 602] k 0) 10 14
  sj := fun k => mq (List.getD [2011, 125200, 176600, 217000, 250800, 280500, 307200, 331900, 354900, 377300, 397600, 417000, 435900, 453900, 471100, 487800, 504400, 519700, 535500, 550700, 565200, 579600, 593200, 607000, 620600, 633700, 646700, 658900, 672000, 684200, 696400, 708000, 720200] k 0) 10 17
  om := fun k => mq (List.getD [6116, 6020, 5922, 5823, 5721, 5618, 5513, 5406, 5297, 5185, 5071, 4955, 4835, 4713, 4587, 4458, 4325, 4188, 4046, 3899, 3746, 3586, 3419, 3244, 3058, 2861, 2649, 2418, 2163, 1873, 1529, 1082, 0] k 0) 10 6
end Lighter

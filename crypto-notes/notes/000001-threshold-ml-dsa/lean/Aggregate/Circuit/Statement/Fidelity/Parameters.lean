import Aggregate.Circuit.Statement.Fidelity.Opening
import Aggregate.Circuit.Statement.Fidelity.PathConstants
import Aggregate.Circuit.Statement.Fidelity.Rows
/-! # Constants of the three size classes of the inner proof

This module fixes the numbers of each size class (nu = 8, 10 and 12) of the inner proof with the ring digest. They are
the parameters and generated data of section 1 of specs/aggregate-inner-proof.md, with the digest length, first
nonce, hash domains and row lengths of section 1 of specs/two-layer-variants.md. The record `Cls` holds the numbers
that depend on the size class, and `c8`, `c10` and `c12` give its three values. The functions in namespace `Cls` add
the numbers that all size classes share, such as the digest length and the first nonce. They derive the parameter list
`par`, the transcript padding and the shapes that the transcript, the arithmetic table (section 6 of specs/aggregate-inner-proof.md) and the opening (section 9 there) use. -/
open Aggregate.Iop.Fidelity.Opening

namespace Aggregate.Iop.Fidelity.Pins

/-- The numbers that differ between the size classes of the inner proof with the ring digest. `n`, `queries`, `gReg` and
`capLog` are nu, t, gk and cap, `gR0` is the grinding of round R0, `dl` is the hash domain of the key table's rows,
`lw0` and `lw1` count the words of half 0 and half 1 in such a row, `vk` is a 7-word key of the inner verifier (in `c8`, `c10` and `c12` the module form's,
which `RingForm.Rec`, `High.Rec` and `Tree.Rec` replace by the keys of their own forms), and
`steps` holds the log2 arity of each step of the key table's tree. The fields `hc` to `cut` are the sizes and block
starts of the arithmetic table (`lm + cut` is lv), `clearAt` holds the offsets of the clear items, `clearEnd` is the
offset past them where Kw starts, `kw` holds each offset of Kw with its words in half 0 and half 1, `g0` and `g1` are
the row bits of groups 0 and 1, `c2` counts the columns of O2, `a` and `b` are the levels of the opening, and `pow0`
to `pow2` are its grinding bits. -/
structure Cls where
  (n queries gReg capLog gR0 dl lw0 lw1 : Nat)
  (vk steps : List Nat)
  (hc kb lr le lc we wk ck mc lmc mult lm wkc cut clearEnd : Nat)
  clearAt : List Nat
  kw : List (Nat × Nat × Nat)
  (g0 g1 c2 : Nat)
  (a b : Lvl)
  (pow0 pow1 pow2 : Nat)

/-- The indices of the 39 sent columns of O3 among 52 columns (g, w, h): TAU with w < 5, KP, EH with w < 5 and CLEAR, with
g outermost and h < 2 innermost (section 6 of specs/aggregate-inner-proof.md). Indices 0 to 25 are the 10 columns of
TAU and the 16 columns of KP. The even indices from 26 to 50 are the 13 columns of EH and CLEAR with h = 0. -/
def kept : List Nat := List.range 26 ++ (List.range 13).map fun i => 26 + 2 * i

/-- Row `i` of a table of 64 words for undoing the Frobenius map. Entry `z` is the word of X^z in the field K, squared (64
- i) mod 64 times. Since 64 squarings fix K, this is the inverse of `frob^i` applied to X^z. -/
def unfrob (i : Nat) : List Nat := (List.range 64).map fun z =>
  (Nat.repeat (fun x => kmul x x) ((64 - i) % 64) (2 ^ z : Nat).toUInt64).toNat

namespace Cls
variable (c : Cls)

/-- The number of words of a shard's commitment `com`: one word for `n_sh`, then 2^`capLog` digests of seven words
(section 3 of specs/aggregate-inner-proof.md). -/
def coms : Nat := 1 + 7 * 2 ^ c.capLog
/-- The seven words `par` = (nu, 512, t, gk, cap, 2, 1) of the size class, with the fields `n`, `queries`, `gReg` and
`capLog` in the places of nu, t, gk and cap (section 1 of specs/aggregate-inner-proof.md). -/
def par : List Nat := [c.n, 512, c.queries, c.gReg, c.capLog, 2, 1]
/-- The nine words that precede `com` in a shard's descriptor: nu, the constant 3, then `par` (step 7 of registration in
specs/moraine-two-layer.md). -/
def descPre : List Nat := [c.n, 3] ++ c.par

/-- The number of zero words that the inner transcript absorbs after the statement, so that the count of words absorbed
before the digest words is a multiple of 16. The count always takes the 7 words of `vk`, the length word, and the
statement's prefix word, `par`, commitment, bitmap and count s. It adds the 7 words of the message digest, which end
the statement, when `each` is true (section 4 of specs/aggregate-inner-proof.md), and the 27 words of the one
message, which come before the length word, when `each` is false. -/
def pad (each : Bool) : Nat :=
  (16 - (7 + 1 + (8 + c.coms + 2 ^ c.n / 64 + 1) + if each then 7 else 27) % 16) % 16

/-- The constants of the inner verifier with the ring digest for this size class and the stack of tables `S`, where `each`
chooses a message digest (true) or one message for all signers (false). They include the statement's prefix 131075 = 3
+ 2^17 followed by `par`, the padding `pad each`, the 2,928 digest words, and the grinding widths, with 17 bits before
the first draw of the ring check (section 1 of specs/two-layer-variants.md). They also hold the query count, cap, hash
domains and row lengths of the key table, the offsets `clearAt`, the sent columns `kept` of O3 and the sizes of the
arithmetic table's blocks. -/
def top (each : Bool) (S : Stack) : Top.Pins :=
  { n := c.n, tag := 1, pad := c.pad each, clearWords := 2928, saltWords := 4, vk := c.vk
    pre := 131075 :: c.par, gW := 17, gR := 21, gSlot := 13, gPhi := 16, gReg := c.gReg, gRound := 13
    gR0 := c.gR0, queries := c.queries, capLog := c.capLog, lnc := 9, innerTag := 1, dl := c.dl
    dn := c.dl + 1, lw0 := c.lw0, lw1 := c.lw1, steps := c.steps, cap1 := 128, cap2 := 128
    cap3 := 128, logWords := 13, logMsg := c.g1, kappa := 7, clearEnd := c.clearEnd, lr := c.lr
    half := 6, piRows := c.hc - c.n, clearAt := c.clearAt, kept := kept, lc := c.lc, lmc := c.lmc
    lm := c.lm, lv1 := c.lm + c.cut, l3 := 3 + c.le + 2, ty0 := 8, stack := S }

/-- The layout of the rows of the arithmetic table for this size class (section 6 of specs/aggregate-inner-proof.md). It
holds the bit counts `lr`, `le`, `lc` and `hc`, the blocks WE, WK, CK and MC, the base MULT with ONE equal to `mult`,
the cells `wec` = 0 and `wkc`, and the exponent width `kb`. The offsets and words of `Kw` are split into `kw0` for
half 0 and `kw1` for half 1. -/
def rows : Rows.Shape :=
  { n := c.n, hc := c.hc, kb := c.kb, lr := c.lr, le := c.le, lc := c.lc, we := c.we, wk := c.wk
    ck := c.ck, lck := 2, mc := c.mc, lmc := c.lmc, mult := c.mult, lm := c.lm, one := c.mult
    wec := 0, wkc := c.wkc, cut := c.cut, lclear := 14
    kw0 := c.kw.map fun x => (x.1, x.2.1), kw1 := c.kw.map fun x => (x.1, x.2.2) }

/-- The schedule of the opening for this size class (section 9 of specs/aggregate-inner-proof.md). Group 0 has 6 column
bits, `g0` row bits, rate 4 and 104 queries, and sends columns 0 to 54 and 56 to 63 of `O1`. Group 1 has 7 column
bits, `g1` row bits, rate 6 and 72 queries, and sends columns 0 to `c2` - 1 of `O2` and columns 64 to 102 for `O3`;
the levels `a` and `b`, the grinding widths, the first 64 elements of the Cantor basis and `unfrob` complete it. -/
def sched : Sched :=
  { g0 := ⟨6, c.g0, 4, 104, [List.range 55 ++ List.range' 56 8]⟩
    g1 := ⟨7, c.g1, 6, 72, [List.range c.c2, List.range' 64 39]⟩
    a := c.a, b := c.b, pow0 := c.pow0, pow1 := c.pow1, pow2 := c.pow2, tag := 1, dl := 1, dn := 2
    basis := Paths.cantor.take 64, unfrob := unfrob }

end Cls

/-- The constants of the size class nu = 8, of at most 256 keys in one shard. Its numbers match the column nu = 8 of
section 1 of specs/aggregate-inner-proof.md, with levels (3, 6, 72) and (4, 8, 52) and grinding 16, 12, 13. -/
def c8 : Cls where
  n := 8; queries := 25; gReg := 19; capLog := 4; gR0 := 22; dl := 362506; lw0 := 160; lw1 := 86
  vk := [1707547044078988817, 13209044034927462422, 10215141989218130835, 6092552297852309705,
    1022670588853571717, 2960130679497073153, 14405177304083348736]
  steps := [2, 2, 2, 2, 2, 2, 2, 2, 2]
  hc := 11; kb := 36; lr := 12; le := 12; lc := 13; we := 2048; wk := 1792; ck := 3416
  mc := 3072; lmc := 10; mult := 3072; lm := 9; wkc := 1024; cut := 5; clearEnd := 8912
  clearAt := [0, 5, 10, 15, 20, 25, 30, 35, 40, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 197, 202,
    207, 212, 217, 222, 227, 232, 237, 242, 247, 252, 257, 262, 267, 272, 277, 282, 287, 292, 297,
    302, 307, 312, 317, 322, 327, 332, 337, 342, 347, 352, 357, 362, 367, 372, 377, 382, 387, 392,
    397, 402, 407, 412, 417, 422, 427, 432, 437, 442, 447, 452, 457, 462, 467, 472, 477, 482, 487,
    492, 497, 502, 507, 512, 517, 522, 527, 532, 537, 542, 547, 552, 557, 562, 567, 572, 577, 582,
    587, 592, 597, 602, 607, 612, 617, 622, 627, 632, 637, 642, 647, 652, 657, 662, 667, 672, 677,
    682, 687, 692, 697, 702, 707, 712, 717, 722, 727, 732, 737, 742, 747, 752, 757, 762, 767, 772,
    777, 782, 787, 792, 797, 802, 807, 812, 817, 822, 827, 832, 837, 842, 847, 852, 857, 862, 867,
    872, 877, 882, 887, 892, 897, 902, 907, 912, 917, 922, 927, 932, 937, 942, 947, 952, 957, 962,
    967, 972, 977, 982, 987, 992, 997, 1002, 1007, 1012, 1017, 1022, 1027, 1032, 1037, 1042, 1047,
    1052, 1057, 1062, 1067, 1072, 1077, 1082, 1087, 1092, 1097, 1102, 1107, 1112, 1117, 1122,
    1127, 1132, 1137, 1142, 1147, 1152, 1157, 1162, 1167, 1172, 1177, 1182, 1187, 1192, 1197,
    1202, 1207, 1212, 1217, 1222, 1227, 1232, 1237, 1242, 1247, 1252, 1257, 1262, 1267, 1272,
    1277, 1282, 1287, 1292, 1297, 1302, 1307, 1312, 1317, 1322, 1327, 1332, 1337, 1342, 1347,
    1352, 1357, 1362, 1367, 1372, 1377, 1382, 1387, 1392, 1397, 1402, 1407, 1412, 1417, 1422,
    1427, 1432, 1437, 1442, 1447, 1452, 1457, 1462, 1467, 1472, 1488, 1493, 1498, 1504, 1520,
    1525, 1530, 1536, 1552, 1557, 1562, 1568, 1584, 1589, 1594, 1600, 1616, 1621, 1626, 1632,
    1648, 1653, 1658, 1664, 1680, 1685, 1690, 1696, 1712, 1717, 1722, 1728, 1744, 1749, 1754,
    1759, 1764, 1769, 1774, 1779, 1784, 1789, 1794, 1799, 1804, 1809, 1814, 1819, 1824, 1829,
    1840, 1856, 2048, 2304, 2560, 2816, 3072, 3328, 3584, 3840, 4096, 4352, 4608, 4864, 5120,
    5376, 5632, 5888, 6144, 6400, 6656, 6912, 7168, 7424, 7680, 7936, 8192, 8448, 8453, 8464,
    8480, 8485, 8496, 8512, 8517, 8528, 8544, 8549, 8560, 8576, 8581, 8592, 8608, 8613, 8624,
    8640, 8645, 8656, 8672, 8677, 8688, 8704, 8709, 8720, 8736, 8741, 8752, 8768, 8773, 8784,
    8800, 8805, 8816, 8832, 8837, 8848, 8864, 8869, 8880, 8896, 8901]
  kw := [(8912, 0, 0), (8913, 0, 0), (8914, 0, 0), (8915, 0, 0), (8916, 0, 0), (8920, 8380416, 8257536),
    (8921, 0, 0), (8922, 0, 0), (8923, 0, 0), (8924, 0, 0), (8928, 8380415, 8257535), (8929, 0, 0),
    (8930, 0, 0), (8931, 0, 0), (8932, 0, 0), (8936, 4294967296, 4294967296), (8937, 0, 0), (8938, 0, 0),
    (8939, 0, 0), (8940, 0, 0), (8944, 0, 0), (8945, 1, 1), (8946, 0, 0), (8947, 0, 0), (8948, 0, 0),
    (8952, 0, 0), (8953, 4294967296, 4294967296), (8954, 0, 0), (8955, 0, 0), (8956, 0, 0), (8960, 0, 0),
    (8961, 0, 0), (8962, 1, 1), (8963, 0, 0), (8964, 0, 0), (8968, 0, 0), (8969, 0, 0),
    (8970, 4294967296, 4294967296), (8971, 0, 0), (8972, 0, 0), (8976, 0, 0), (8977, 0, 0), (8978, 0, 0),
    (8979, 1, 1), (8980, 0, 0), (8984, 0, 0), (8985, 0, 0), (8986, 0, 0), (8987, 4294967296, 4294967296),
    (8988, 0, 0), (8992, 0, 0), (8993, 0, 0), (8994, 0, 0), (8995, 0, 0), (8996, 1, 1), (9000, 8191, 131071),
    (9001, 0, 0), (9002, 0, 0), (9003, 0, 0), (9004, 0, 0), (9008, 1, 1), (9009, 0, 0), (9010, 0, 0),
    (9011, 0, 0), (9012, 0, 0), (9016, 1, 0), (9017, 0, 0), (9018, 0, 0), (9019, 0, 0), (9020, 0, 0),
    (9024, 8380353, 8257473), (9025, 0, 0), (9026, 0, 0), (9027, 0, 0), (9028, 0, 0),
    (9032, 8340041, 7234121), (9033, 0, 0), (9034, 0, 0), (9035, 0, 0), (9036, 0, 0), (9040, 1024, 1024),
    (9041, 0, 0), (9042, 0, 0), (9043, 0, 0), (9044, 0, 0), (9048, 8314881, 8192001), (9049, 0, 0),
    (9050, 0, 0), (9051, 0, 0), (9052, 0, 0), (9056, 557061, 729215), (9057, 0, 0), (9058, 0, 0), (9059, 0, 0),
    (9060, 0, 0), (9064, 261888, 258048), (9065, 0, 0), (9066, 0, 0), (9067, 0, 0), (9068, 0, 0),
    (9072, 7856326, 7733446), (9073, 0, 0), (9074, 0, 0), (9075, 0, 0), (9076, 0, 0)]
  g0 := 15; g1 := 12; c2 := 28; a := ⟨3, 6, 72⟩; b := ⟨4, 8, 52⟩
  pow0 := 16; pow1 := 12; pow2 := 13

/-- The constants of the size class nu = 10, of at most 1,024 keys in one shard. Its numbers match the column nu = 10 of
section 1 of specs/aggregate-inner-proof.md, with levels (4, 6, 72) and (4, 8, 52) and grinding 16, 12, 14. Here `mc`
is 0 and `wkc` is 0, since the block `WK` lies inside `MC`. -/
def c10 : Cls where
  n := 10; queries := 34; gReg := 17; capLog := 5; gR0 := 22; dl := 363018; lw0 := 176; lw1 := 102
  vk := [2296075554787120643, 10781571166661627540, 1418556404274756212, 17135335395643727599,
    10023236667871321567, 15186498883620231899, 9704779146866494303]
  steps := [2, 2, 2, 2, 2, 2, 2, 2, 1]
  hc := 12; kb := 36; lr := 13; le := 13; lc := 14; we := 4096; wk := 2048; ck := 1792
  mc := 0; lmc := 12; mult := 3072; lm := 9; wkc := 0; cut := 6; clearEnd := 11280
  clearAt := [0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224,
    240, 245, 250, 255, 260, 265, 270, 275, 280, 285, 290, 295, 300, 305, 310, 315, 320, 325, 330,
    335, 340, 345, 350, 355, 360, 365, 370, 375, 380, 385, 390, 395, 400, 405, 410, 415, 420, 425,
    430, 435, 440, 445, 450, 455, 460, 465, 470, 475, 480, 485, 490, 495, 500, 505, 510, 515, 520,
    525, 530, 535, 540, 545, 550, 555, 560, 565, 570, 575, 580, 585, 590, 595, 600, 605, 610, 615,
    620, 625, 630, 635, 640, 645, 650, 655, 660, 665, 670, 675, 680, 685, 690, 695, 700, 705, 710,
    715, 720, 725, 730, 735, 740, 745, 750, 755, 760, 765, 770, 775, 780, 785, 790, 795, 800, 805,
    810, 815, 820, 825, 830, 835, 840, 845, 850, 855, 860, 865, 870, 875, 880, 885, 890, 895, 900,
    905, 910, 915, 920, 925, 930, 935, 940, 945, 950, 955, 960, 965, 970, 975, 980, 985, 990, 995,
    1000, 1005, 1010, 1015, 1020, 1025, 1030, 1035, 1040, 1045, 1050, 1055, 1060, 1065, 1070,
    1075, 1080, 1085, 1090, 1095, 1100, 1105, 1110, 1115, 1120, 1125, 1130, 1135, 1140, 1145,
    1150, 1155, 1160, 1165, 1170, 1175, 1180, 1185, 1190, 1195, 1200, 1205, 1210, 1215, 1220,
    1225, 1230, 1235, 1240, 1245, 1250, 1255, 1260, 1265, 1270, 1275, 1280, 1285, 1290, 1295,
    1300, 1305, 1310, 1315, 1320, 1325, 1330, 1335, 1340, 1345, 1350, 1355, 1360, 1365, 1370,
    1375, 1380, 1385, 1390, 1395, 1400, 1405, 1410, 1415, 1420, 1425, 1430, 1435, 1440, 1445,
    1450, 1455, 1460, 1465, 1470, 1475, 1480, 1485, 1490, 1495, 1500, 1505, 1510, 1515, 1520,
    1536, 1541, 1546, 1552, 1568, 1573, 1578, 1584, 1600, 1605, 1610, 1616, 1632, 1637, 1642,
    1648, 1664, 1669, 1674, 1680, 1696, 1701, 1706, 1712, 1728, 1733, 1738, 1744, 1760, 1765,
    1770, 1776, 1792, 1797, 1802, 1808, 1824, 1829, 1834, 1840, 1856, 1861, 1866, 1871, 1876,
    1881, 1886, 1891, 1896, 1901, 1906, 1911, 1916, 1921, 1926, 1931, 1936, 1941, 1952, 1968,
    2048, 2304, 2560, 2816, 3072, 3328, 3584, 3840, 4096, 4352, 4608, 4864, 5120, 5376, 5632,
    5888, 6144, 6400, 6656, 6912, 7168, 7424, 7680, 7936, 8192, 8448, 8704, 8960, 9216, 9472,
    9728, 9984, 10240, 10496, 10752, 10757, 10768, 10784, 10789, 10800, 10816, 10821, 10832,
    10848, 10853, 10864, 10880, 10885, 10896, 10912, 10917, 10928, 10944, 10949, 10960, 10976,
    10981, 10992, 11008, 11013, 11024, 11040, 11045, 11056, 11072, 11077, 11088, 11104, 11109,
    11120, 11136, 11141, 11152, 11168, 11173, 11184, 11200, 11205, 11216, 11232, 11237, 11248,
    11264, 11269]
  kw := [(11280, 0, 0), (11281, 0, 0), (11282, 0, 0), (11283, 0, 0), (11284, 0, 0), (11288, 8380416, 8257536),
    (11289, 0, 0), (11290, 0, 0), (11291, 0, 0), (11292, 0, 0), (11296, 8380415, 8257535), (11297, 0, 0),
    (11298, 0, 0), (11299, 0, 0), (11300, 0, 0), (11304, 4294967296, 4294967296), (11305, 0, 0),
    (11306, 0, 0), (11307, 0, 0), (11308, 0, 0), (11312, 0, 0), (11313, 1, 1), (11314, 0, 0), (11315, 0, 0),
    (11316, 0, 0), (11320, 0, 0), (11321, 4294967296, 4294967296), (11322, 0, 0), (11323, 0, 0),
    (11324, 0, 0), (11328, 0, 0), (11329, 0, 0), (11330, 1, 1), (11331, 0, 0), (11332, 0, 0), (11336, 0, 0),
    (11337, 0, 0), (11338, 4294967296, 4294967296), (11339, 0, 0), (11340, 0, 0), (11344, 0, 0),
    (11345, 0, 0), (11346, 0, 0), (11347, 1, 1), (11348, 0, 0), (11352, 0, 0), (11353, 0, 0), (11354, 0, 0),
    (11355, 4294967296, 4294967296), (11356, 0, 0), (11360, 0, 0), (11361, 0, 0), (11362, 0, 0),
    (11363, 0, 0), (11364, 1, 1), (11368, 8191, 131071), (11369, 0, 0), (11370, 0, 0), (11371, 0, 0),
    (11372, 0, 0), (11376, 1, 1), (11377, 0, 0), (11378, 0, 0), (11379, 0, 0), (11380, 0, 0), (11384, 1, 0),
    (11385, 0, 0), (11386, 0, 0), (11387, 0, 0), (11388, 0, 0), (11392, 8380353, 8257473), (11393, 0, 0),
    (11394, 0, 0), (11395, 0, 0), (11396, 0, 0), (11400, 8340041, 7234121), (11401, 0, 0), (11402, 0, 0),
    (11403, 0, 0), (11404, 0, 0), (11408, 1024, 1024), (11409, 0, 0), (11410, 0, 0), (11411, 0, 0),
    (11412, 0, 0), (11416, 8314881, 8192001), (11417, 0, 0), (11418, 0, 0), (11419, 0, 0), (11420, 0, 0),
    (11424, 557061, 729215), (11425, 0, 0), (11426, 0, 0), (11427, 0, 0), (11428, 0, 0),
    (11432, 261888, 258048), (11433, 0, 0), (11434, 0, 0), (11435, 0, 0), (11436, 0, 0),
    (11440, 7856326, 7733446), (11441, 0, 0), (11442, 0, 0), (11443, 0, 0), (11444, 0, 0)]
  g0 := 17; g1 := 13; c2 := 56; a := ⟨4, 6, 72⟩; b := ⟨4, 8, 52⟩
  pow0 := 16; pow1 := 12; pow2 := 14

/-- The constants of the size class nu = 12 with the ring digest, whose shards hold up to 4,080 keys. The parameters
listed in section 1 of specs/aggregate-inner-proof.md match its column nu = 12, with levels (4, 7, 64) and (5, 9, 48)
and grinding 20, 16, 16. The field `wkc` is 0 because the block WK lies inside the block MC, which starts at row `mc`
= 0. -/
def c12 : Cls where
  n := 12; queries := 50; gReg := 19; capLog := 5; gR0 := 23; dl := 363530; lw0 := 208; lw1 := 134
  vk := [16712440144359437424, 9729350166233284451, 17276068777998347981, 4084168194059137406,
    3857092828812685083, 3725643331650054689, 16154094049044978177]
  steps := [2, 2, 2, 2, 2, 2, 2, 2, 1]
  hc := 14; kb := 37; lr := 15; le := 15; lc := 15; we := 16384; wk := 4096; ck := 1792
  mc := 0; lmc := 13; mult := 2048; lm := 10; wkc := 0; cut := 7; clearEnd := 15696
  clearAt := [0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 80, 96, 112, 128, 144, 160, 176, 192, 208,
    224, 240, 256, 272, 288, 293, 298, 303, 308, 313, 318, 323, 328, 333, 338, 343, 348, 353, 358,
    363, 368, 373, 378, 383, 388, 393, 398, 403, 408, 413, 418, 423, 428, 433, 438, 443, 448, 453,
    458, 463, 468, 473, 478, 483, 488, 493, 498, 503, 508, 513, 518, 523, 528, 533, 538, 543, 548,
    553, 558, 563, 568, 573, 578, 583, 588, 593, 598, 603, 608, 613, 618, 623, 628, 633, 638, 643,
    648, 653, 658, 663, 668, 673, 678, 683, 688, 693, 698, 703, 708, 713, 718, 723, 728, 733, 738,
    743, 748, 753, 758, 763, 768, 773, 778, 783, 788, 793, 798, 803, 808, 813, 818, 823, 828, 833,
    838, 843, 848, 853, 858, 863, 868, 873, 878, 883, 888, 893, 898, 903, 908, 913, 918, 923, 928,
    933, 938, 943, 948, 953, 958, 963, 968, 973, 978, 983, 988, 993, 998, 1003, 1008, 1013, 1018,
    1023, 1028, 1033, 1038, 1043, 1048, 1053, 1058, 1063, 1068, 1073, 1078, 1083, 1088, 1093,
    1098, 1103, 1108, 1113, 1118, 1123, 1128, 1133, 1138, 1143, 1148, 1153, 1158, 1163, 1168,
    1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238, 1243,
    1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1293, 1298, 1303, 1308, 1313, 1318,
    1323, 1328, 1333, 1338, 1343, 1348, 1353, 1358, 1363, 1368, 1373, 1378, 1383, 1388, 1393,
    1398, 1403, 1408, 1413, 1418, 1423, 1428, 1433, 1438, 1443, 1448, 1453, 1458, 1463, 1468,
    1473, 1478, 1483, 1488, 1493, 1498, 1503, 1508, 1513, 1518, 1523, 1528, 1533, 1538, 1543,
    1548, 1553, 1558, 1563, 1568, 1584, 1589, 1594, 1600, 1616, 1621, 1626, 1632, 1648, 1653,
    1658, 1664, 1680, 1685, 1690, 1696, 1712, 1717, 1722, 1728, 1744, 1749, 1754, 1760, 1776,
    1781, 1786, 1792, 1808, 1813, 1818, 1824, 1840, 1845, 1850, 1856, 1872, 1877, 1882, 1888,
    1904, 1909, 1914, 1920, 1936, 1941, 1946, 1952, 1968, 1973, 1978, 1983, 1988, 1993, 1998,
    2003, 2008, 2013, 2018, 2023, 2028, 2033, 2038, 2043, 2048, 2053, 2064, 2080, 2304, 2560,
    2816, 3072, 3328, 3584, 3840, 4096, 4352, 4608, 4864, 5120, 5376, 5632, 5888, 6144, 6400,
    6656, 6912, 7168, 7424, 7680, 7936, 8192, 8448, 8704, 8960, 9216, 9472, 9728, 9984, 10240,
    10496, 10752, 11008, 11264, 11520, 11776, 12032, 12288, 12544, 12800, 13056, 13312, 13568,
    13824, 14080, 14336, 14592, 14848, 15104, 15109, 15120, 15136, 15141, 15152, 15168, 15173,
    15184, 15200, 15205, 15216, 15232, 15237, 15248, 15264, 15269, 15280, 15296, 15301, 15312,
    15328, 15333, 15344, 15360, 15365, 15376, 15392, 15397, 15408, 15424, 15429, 15440, 15456,
    15461, 15472, 15488, 15493, 15504, 15520, 15525, 15536, 15552, 15557, 15568, 15584, 15589,
    15600, 15616, 15621, 15632, 15648, 15653, 15664, 15680, 15685]
  kw := [(15696, 0, 0), (15697, 0, 0), (15698, 0, 0), (15699, 0, 0), (15700, 0, 0), (15704, 8380416, 8257536),
    (15705, 0, 0), (15706, 0, 0), (15707, 0, 0), (15708, 0, 0), (15712, 8380415, 8257535), (15713, 0, 0),
    (15714, 0, 0), (15715, 0, 0), (15716, 0, 0), (15720, 4294967296, 4294967296), (15721, 0, 0),
    (15722, 0, 0), (15723, 0, 0), (15724, 0, 0), (15728, 0, 0), (15729, 1, 1), (15730, 0, 0), (15731, 0, 0),
    (15732, 0, 0), (15736, 0, 0), (15737, 4294967296, 4294967296), (15738, 0, 0), (15739, 0, 0),
    (15740, 0, 0), (15744, 0, 0), (15745, 0, 0), (15746, 1, 1), (15747, 0, 0), (15748, 0, 0), (15752, 0, 0),
    (15753, 0, 0), (15754, 4294967296, 4294967296), (15755, 0, 0), (15756, 0, 0), (15760, 0, 0),
    (15761, 0, 0), (15762, 0, 0), (15763, 1, 1), (15764, 0, 0), (15768, 0, 0), (15769, 0, 0), (15770, 0, 0),
    (15771, 4294967296, 4294967296), (15772, 0, 0), (15776, 0, 0), (15777, 0, 0), (15778, 0, 0),
    (15779, 0, 0), (15780, 1, 1), (15784, 8191, 131071), (15785, 0, 0), (15786, 0, 0), (15787, 0, 0),
    (15788, 0, 0), (15792, 1, 1), (15793, 0, 0), (15794, 0, 0), (15795, 0, 0), (15796, 0, 0), (15800, 1, 0),
    (15801, 0, 0), (15802, 0, 0), (15803, 0, 0), (15804, 0, 0), (15808, 8380353, 8257473), (15809, 0, 0),
    (15810, 0, 0), (15811, 0, 0), (15812, 0, 0), (15816, 8340041, 7234121), (15817, 0, 0), (15818, 0, 0),
    (15819, 0, 0), (15820, 0, 0), (15824, 1024, 1024), (15825, 0, 0), (15826, 0, 0), (15827, 0, 0),
    (15828, 0, 0), (15832, 8314881, 8192001), (15833, 0, 0), (15834, 0, 0), (15835, 0, 0), (15836, 0, 0),
    (15840, 557061, 729215), (15841, 0, 0), (15842, 0, 0), (15843, 0, 0), (15844, 0, 0),
    (15848, 261888, 258048), (15849, 0, 0), (15850, 0, 0), (15851, 0, 0), (15852, 0, 0),
    (15856, 7856326, 7733446), (15857, 0, 0), (15858, 0, 0), (15859, 0, 0), (15860, 0, 0)]
  g0 := 19; g1 := 15; c2 := 56; a := ⟨4, 7, 64⟩; b := ⟨5, 9, 48⟩
  pow0 := 20; pow1 := 16; pow2 := 16

end Aggregate.Iop.Fidelity.Pins

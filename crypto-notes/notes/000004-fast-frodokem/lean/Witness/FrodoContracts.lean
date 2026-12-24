import Witness.Frodo

/-!
# Cases of the contracts that hold and cases that do not

Each predicate of `Spec/Frodo.lean` on products, tables, samples and states, at small sizes: it
holds of an answer, and it fails when one byte of the first or of the last entries is changed. The
answers were computed by plain loops in Python. The kernel evaluates each check.
-/

namespace FrodoAsm.Witness.FrodoContracts

open Keccak Frodo

/-- `n` bytes without a short period. -/
def data (seed n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 ((i * i * 37 + i * seed + 11 * seed) % 251)

/-- The bytes of a list of numbers of 16 bits. -/
def bytes (l : List Nat) : List (BitVec 8) :=
  l.flatMap fun v => [BitVec.ofNat 8 (v % 256), BitVec.ofNat 8 (v / 256)]

/-- `P` holds of `l`, and fails when the entry at any one of the indices is changed. -/
def exactly {w : Nat} (P : List (BitVec w) → Prop) (l : List (BitVec w)) (ix : List Nat) : Prop :=
  P l ∧ ∀ i ∈ ix, ¬ P (l.set i (nth i l ^^^ 1))

instance {w : Nat} (P : List (BitVec w) → Prop) [DecidablePred P] (l : List (BitVec w))
    (ix : List Nat) : Decidable (exactly P l ix) := by
  unfold exactly; infer_instance

instance (m n : Nat) (P : Nat → Nat → Prop) [∀ a b, Decidable (P a b)] :
    Decidable (∀ a b, a < m → b < n → P a b) :=
  decidable_of_iff (∀ a, a < m → ∀ b, b < n → P a b)
    ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

instance (n : Nat) : Decidable (valid_n n) := by unfold valid_n; infer_instance
instance (w : Int) : Decidable (small w) := by unfold small; infer_instance
instance : DecidablePred all_small := fun _ => by unfold all_small; infer_instance
instance (n a first count s) : DecidablePred (is_as n a first count s) :=
  fun _ => by unfold is_as; infer_instance
instance (tiled n a s) : DecidablePred (is_sa tiled n a s) :=
  fun _ => by unfold is_sa; infer_instance
instance (n a first s) : DecidablePred (is_sa_tile n a first s) :=
  fun _ => by unfold is_sa_tile; infer_instance
instance (tiled n a first count s before) :
    DecidablePred (adds_rows tiled n a first count s before) :=
  fun _ => by unfold adds_rows; infer_instance
instance (layout table s n) : Decidable (holds_operand layout table s n) := by
  unfold holds_operand; split <;> infer_instance
instance (table before) : DecidablePred (samples table before) :=
  fun _ => by unfold samples; infer_instance
instance (before) : DecidablePred (permuted before) :=
  fun _ => by unfold permuted; infer_instance

/-! ## Sizes -/

theorem valid_n_sizes : (List.range 2048).filter (valid_n ·) = [640, 976, 1344] := by decide +kernel

theorem riding_blocks_of_sizes : [640, 976, 1344].map riding_blocks = [46, 116, 159] := by decide +kernel

theorem small_boundary_values : [0, 12, 13, 32768, 65523, 65524, 65535].map (decide <| small ·) =
    [true, true, false, false, false, true, true] := by decide +kernel

theorem all_small_exactly : exactly all_small (bytes [12, 0, 65524, 12]) [0, 1, 3, 6, 7] := by decide +kernel

/-! ## Inputs of the generators, where the low byte of an index wraps -/

theorem row_input_index_wraps : [255, 256, 65279].map (row_input [7]) = [[0xff, 0, 7], [0, 1, 7], [0xff, 0xfe, 7]] := by
  decide +kernel

theorem aes_input_index_wraps : [aes_input 255 65279, aes_input 65279 256] =
    [[0xff, 0, 0xff, 0xfe, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0xff, 0xfe, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel

/-! ## The products, at 16 columns -/

/-- A matrix of 16-bit entries. -/
def A (i j : Nat) : Int := ((977 * i * i + 4099 * j + 313 * i * j + 7) % 65536 : Nat)

/-- Eight rows of 16 words, and a ninth that no contract reads. -/
def S : List (BitVec 8) := data 2 288

/-- Rows 1 to 3 of the product with `S` of stored rows, 40 bytes apart. -/
theorem is_as_stored_rows_exactly : exactly (is_as 16 (stored (data 1 160) 40) 1 3 S) (bytes
    [20647, 60440, 29653, 35322, 22672, 50325, 44986, 22767, 22351, 53746, 39887, 15427, 54237,
     16348, 8708, 39788, 21677, 43111, 63859, 13794, 10753, 16260, 55672, 27311])
    [0, 1, 14, 32, 46, 47] := by
  decide +kernel

/-- `S A`, row by row. -/
theorem is_sa_by_rows_exactly : exactly (is_sa false 16 A S) (bytes
    [26044, 47356, 3132, 24444, 45756, 1532, 22844, 44156, 65468, 21244, 42556, 63868, 19644,
     40956, 62268, 18044, 62641, 6350, 15595, 24840, 34085, 43330, 52575, 61820, 5529, 14774,
     24019, 33264, 42509, 51754, 60999, 4708, 2756, 22670, 42584, 62498, 16876, 36790, 56704,
     11082, 30996, 50910, 5288, 25202, 45116, 65030, 19408, 39322, 41880, 2326, 28308, 54290,
     14736, 40718, 1164, 27146, 53128, 13574, 39556, 2, 25984, 51966, 12412, 38394, 27536, 45458,
     63380, 15766, 33688, 51610, 3996, 21918, 39840, 57762, 10148, 28070, 45992, 63914, 16300,
     34222, 10593, 3838, 62619, 55864, 49109, 42354, 35599, 28844, 22089, 15334, 8579, 1824,
     60605, 53850, 47095, 40340, 52515, 57844, 63173, 2966, 8295, 13624, 18953, 24282, 29611,
     34940, 40269, 45598, 50927, 56256, 61585, 1378, 47585, 29488, 11391, 58830, 40733, 22636,
     4539, 51978, 33881, 15784, 63223, 45126, 27029, 8932, 56371, 38274])
    [0, 1, 30, 224, 255] := by
  decide +kernel

/-- `S A`, in tiles. -/
theorem is_sa_in_tiles_exactly : exactly (is_sa true 16 A S) (bytes
    [26044, 47356, 3132, 24444, 45756, 1532, 22844, 44156, 62641, 6350, 15595, 24840, 34085,
     43330, 52575, 61820, 2756, 22670, 42584, 62498, 16876, 36790, 56704, 11082, 41880, 2326,
     28308, 54290, 14736, 40718, 1164, 27146, 27536, 45458, 63380, 15766, 33688, 51610, 3996,
     21918, 10593, 3838, 62619, 55864, 49109, 42354, 35599, 28844, 52515, 57844, 63173, 2966,
     8295, 13624, 18953, 24282, 47585, 29488, 11391, 58830, 40733, 22636, 4539, 51978, 65468,
     21244, 42556, 63868, 19644, 40956, 62268, 18044, 5529, 14774, 24019, 33264, 42509, 51754,
     60999, 4708, 30996, 50910, 5288, 25202, 45116, 65030, 19408, 39322, 53128, 13574, 39556, 2,
     25984, 51966, 12412, 38394, 39840, 57762, 10148, 28070, 45992, 63914, 16300, 34222, 22089,
     15334, 8579, 1824, 60605, 53850, 47095, 40340, 29611, 34940, 40269, 45598, 50927, 56256,
     61585, 1378, 33881, 15784, 63223, 45126, 27029, 8932, 56371, 38274])
    [0, 255] := by
  decide +kernel

/-- Columns 8 to 15 of `S A`. -/
theorem is_sa_tile_columns_exactly : exactly (is_sa_tile 16 A 8 S) (bytes
    [65468, 21244, 42556, 63868, 19644, 40956, 62268, 18044, 5529, 14774, 24019, 33264, 42509,
     51754, 60999, 4708, 30996, 50910, 5288, 25202, 45116, 65030, 19408, 39322, 53128, 13574,
     39556, 2, 25984, 51966, 12412, 38394, 39840, 57762, 10148, 28070, 45992, 63914, 16300,
     34222, 22089, 15334, 8579, 1824, 60605, 53850, 47095, 40340, 29611, 34940, 40269, 45598,
     50927, 56256, 61585, 1378, 33881, 15784, 63223, 45126, 27029, 8932, 56371, 38274])
    [0, 1, 14, 112, 127] := by
  decide +kernel

/-- Columns 5 to 8 of `S` by four rows, added row by row. -/
theorem adds_rows_by_rows_exactly : exactly (adds_rows false 16 A 5 4 S (data 3 256)) (bytes
    [33186, 47105, 6802, 44880, 28987, 24659, 31645, 50196, 14776, 57737, 46727, 47282, 59151,
     17049, 53328, 35636, 7300, 31353, 1184, 48116, 42357, 48163, 65283, 28683, 3397, 56492,
     54336, 65025, 21492, 55311, 36188, 27350, 7805, 5072, 14155, 35832, 2258, 47065, 37901,
     40302, 54017, 13761, 51886, 34760, 30479, 37512, 57641, 22268, 44099, 59358, 20897, 59286,
     43955, 41218, 48766, 3372, 35330, 14346, 3647, 5793, 18224, 43500, 14554, 64240, 53992,
     17757, 58372, 45267, 43476, 53250, 10333, 44517, 24730, 16257, 19600, 35537, 61759, 35290,
     20135, 16796, 53583, 4629, 34056, 9261, 61818, 60153, 5797, 27262, 61572, 41911, 33564,
     36782, 52845, 14937, 54130, 39352, 40600, 43707, 59659, 21640, 60722, 45582, 42007, 49997,
     5296, 37696, 16125, 5868, 8456, 21329, 47047, 18794, 63084, 42820, 35150, 37765, 52974,
     14463, 52802, 38701, 34634, 43412, 63504, 29876, 7562, 63629, 64445, 12570])
    [0, 1, 30, 224, 255] := by
  decide +kernel

/-- The same, added in tiles. -/
theorem adds_rows_in_tiles_exactly : exactly (adds_rows true 16 A 5 4 S (data 3 256)) (bytes
    [33186, 47105, 6802, 44880, 28987, 24659, 31645, 50196, 63775, 59815, 1884, 21054, 51538,
     28051, 17409, 18332, 30788, 36787, 54100, 17442, 59165, 46917, 45983, 56865, 2508, 64022,
     4749, 23857, 54279, 30981, 20277, 19858, 53188, 33664, 25956, 30842, 46013, 8493, 48074,
     33684, 65044, 5039, 23415, 52076, 28046, 15330, 15710, 26124, 37335, 1378, 42773, 29946,
     28935, 40518, 62386, 31312, 16571, 60302, 48782, 50107, 61717, 20636, 56405, 39734, 1658,
     47189, 38498, 41623, 56062, 16530, 55379, 40257, 38011, 64383, 37035, 22281, 17812, 26188,
     45878, 11848, 42556, 13351, 62527, 57481, 64251, 16799, 47728, 23406, 16088, 42649, 14988,
     64428, 61177, 3955, 23834, 55278, 34972, 46031, 4399, 39868, 21366, 14178, 18555, 34497,
     8520, 45914, 29337, 24074, 31656, 49523, 14699, 56976, 58567, 53444, 60915, 13135, 43485,
     20115, 8059, 9099, 34634, 43412, 63504, 29876, 7562, 63629, 64445, 12570])
    [0, 255] := by
  decide +kernel

/-! ## The operand in the table, at 8 columns -/

/-- In words: column `i` is at byte `32 i + 16`. -/
theorem holds_operand_mla_exactly : exactly (fun table => holds_operand .Mla table (bytes
    [3114, 57232, 40412, 16659, 50731, 13865, 34573, 48850, 44600, 25981, 680, 32953, 58544,
     13197, 25424, 31220, 33395, 6295, 36769, 60561, 13415, 23843, 27840, 24904, 33755, 62430,
     20167, 35478, 44107, 46305, 41570, 30404, 45429, 1367, 14879, 21960, 22108, 15825, 2609,
     47218, 4412, 16376, 21407, 19756, 11674, 61166, 39469, 11341, 39216, 42699, 39249, 29368,
     12554, 53565, 23638, 51285, 21329, 16331, 4400, 50294, 25250, 57780, 19372, 38538]) 8)
    (data 4 512) [16, 17, 30, 240, 255] := by
  decide +kernel

/-- In low bytes, four columns to 128 bytes, and the sums of the rows in the last 16 bytes. -/
theorem holds_operand_dot_exactly : exactly (fun table => holds_operand .Dot table (bytes
    [14328, 24837, 54615, 39155, 42333, 291, 41523, 37517, 52446, 21784, 10391, 17765, 44086,
     25129, 25190, 44269, 17789, 10463, 21904, 52363, 37571, 41699, 338, 42251, 39120, 54628,
     24898, 14186, 22286, 49499, 31474, 32216, 51932, 26269, 19624, 31746, 62989, 49031, 53840,
     13411, 56225, 53647, 5831, 41038, 31168, 40044, 3682, 50594, 51999, 8250, 47775, 41811,
     54833, 22538, 9261, 15002, 39505, 18841, 16944, 34065, 5974, 61020, 6572, 35147]) 8)
    (data 4 496 ++ bytes [17280, 53760, 15616, 2432, 13568, 14976, 9856, 59904])
    [64, 67, 92, 195, 223, 496, 497, 511] := by
  decide +kernel

/-! ## Samples -/

/-- Table 5 of the draft at `n = 976`. -/
def table_976 : List (BitVec 8) :=
  bytes [5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767, 32767]

theorem samples_table_976_exactly :
    exactly (samples table_976 (bytes [0, 11279, 65534, 65535])) (bytes [0, 65535, 10, 65526])
    [0, 1, 2, 6, 7] := by
  decide +kernel

theorem samples_length_mismatch_fails : ¬ samples table_976 (bytes [0]) (bytes [0, 0]) := by decide +kernel

/-! ## States -/

theorem lanes_of_range_bytes : lanes_of ((List.range 208).map (BitVec.ofNat 8)) =
    [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918,
     0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938,
     0x4746454443424140, 0x4f4e4d4c4b4a4948, 0x5756555453525150, 0x5f5e5d5c5b5a5958,
     0x6766656463626160, 0x6f6e6d6c6b6a6968, 0x7776757473727170, 0x7f7e7d7c7b7a7978,
     0x8786858483828180, 0x8f8e8d8c8b8a8988, 0x9796959493929190, 0x9f9e9d9c9b9a9998,
     0xa7a6a5a4a3a2a1a0, 0xafaeadacabaaa9a8, 0xb7b6b5b4b3b2b1b0, 0xbfbebdbcbbbab9b8,
     0xc7c6c5c4c3c2c1c0] := by
  decide +kernel

/-- A block adds to the lanes that it covers whole. -/
theorem xor_block_covers_whole_lanes : (xor_block (List.replicate 25 1) (List.replicate 23 0xff)).take 4 =
    [0xfffffffffffffffe, 0xfffffffffffffffe, 1, 1] := by
  decide +kernel

/-- The permutation of the state of zeros (`Witness/Keccak.lean`). -/
def once : List (BitVec 64) :=
  [0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
    0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
    0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
    0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f, 0x05e5635a21d9ae61,
    0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
    0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b,
    0xeaf1ff7b5ceca249]

/-- The permutation of that state. -/
def twice : List (BitVec 64) :=
  [0x2d5c954df96ecb3c, 0x6a332cd07057b56d, 0x093d8d1270d76b6c, 0x8a20d9b25569d094,
    0x4f9c4f99e5e7f156, 0xf957b9a2da65fb38, 0x85773dae1275af0d, 0xfaf4f247c3d810f7,
    0x1f1b9ee6f79a8759, 0xe4fecc0fee98b425, 0x68ce61b6b9ce68a1, 0xdeea66c4ba8f974f,
    0x33c43d836eafb1f5, 0xe00654042719dbd9, 0x7cf8a9f009831265, 0xfd5449a6bf174743,
    0x97ddad33d8994b40, 0x48ead5fc5d0be774, 0xe3b8c8ee55b7b03c, 0x91a0226e649e42e9,
    0x900e3129e7badd7b, 0x202a9ec5faa3cce8, 0x5b3402464e1c3db6, 0x609f4e62a44c1059,
    0x20d06cd26a8fbf5c]

/-- Lane `(1, 2)` is entry 11, and lane `(3, 0)` is entry 3. -/
theorem bit_lane_entries_once : ∀ z, z < 64 → bit once 1 2 z = (0xa9a6e6260d712103#64).getLsbD z ∧
    bit once 3 0 z = (0xbd1547306f80494d#64).getLsbD z := by
  decide +kernel

theorem group_range_second : group ((List.range 100).map (BitVec.ofNat 64)) 2 =
    (List.range 25).map fun i => BitVec.ofNat 64 (50 + i) := by
  decide +kernel

/-- One byte short of a block, and one byte into the second block. -/
theorem shake128_block_boundary : (shake128 [0, 1, 2] 167).length = 167 ∧
    (shake128 [0, 1, 2] 169).drop 167 = [0x2c, 0x51] := by
  simp only [FrodoTests.shake128_lanes]
  decide +kernel

/-- Two states, each permuted. -/
theorem permuted_two_states_exactly :
    exactly (permuted (List.replicate 25 0 ++ once)) (once ++ twice) [0, 24, 25, 49] := by
  simp only [exactly, permuted, keccak_f_eq]
  decide +kernel

theorem permuted_empty_fails : ¬ permuted [] [0] := by decide +kernel

end FrodoAsm.Witness.FrodoContracts

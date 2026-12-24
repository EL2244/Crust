import Refine.RimeCapped.Statement.Session
import Whiteout.Proof.Table
/-! # The challenge and the places of the run pass the filters and are admitted -/
namespace Refine.RimeCapped.Witness
open Finset Fips204
open Whiteout (cosine quarter)
set_option maxRecDepth 100000

/-- Row 1. -/
def row : Row := rows.head (by decide)
/-- The bytes of SampleInBall, the places of 1 and of -1 in its challenge, and the spectrum. -/
def ballBytes : Bytes := [165, 77, 202, 24, 37, 48, 187, 29, 129, 54, 9, 22, 111, 107, 17, 61, 23, 141, 108, 15, 211, 144, 31, 57,
  161, 160, 149, 15, 147, 149, 101, 12, 56, 11, 142, 219, 34, 74, 107, 36, 138, 30, 146, 78, 143, 208, 174, 46,
  26, 148, 146, 163, 48, 95, 24, 140, 32]
def coef (i : ℕ) : ℤ := (if (0x10000800000000400a003df00000008800000044000340401045420800 : ℕ).testBit i then 1 else 0) -
  if (0x200200408010000000000010000040200001020800000002001000580809200 : ℕ).testBit i then 1 else 0
def chal : R := .ofFn fun i => coef i
def spec : List ℕ := [26121, 17098, 31692, 15697, 7366, 3840, 21246, 16517, 75414, 1444, 20657, 9845, 13285, 1693, 48220, 11850, 17070, 14141,
  4805, 11330, 2359, 2438, 1259, 13282, 16894, 3911, 34140, 12161, 4315, 18430, 4412, 9156, 2950, 8952, 9741, 11471,
  22165, 16734, 4488, 4205, 3774, 30943, 10540, 34030, 4768, 978, 12310, 14213, 18266, 269, 7891, 4600, 7143, 18113,
  23792, 605, 7375, 4050, 1383, 5658, 8680, 7436, 15525, 29996, 2229, 6565, 1020, 709, 4250, 31113, 13267, 33655,
  5512, 14065, 2816, 733, 49787, 13652, 7268, 16330, 8379, 17194, 3193, 24580, 1892, 11131, 1766, 5159, 15972, 11742,
  5453, 9188, 14376, 12918, 35125, 39018, 9322, 7876, 1059, 6602, 14350, 6173, 11039, 8208, 2367, 2098, 2599, 7022,
  17059, 2342, 19469, 910, 7637, 27777, 18572, 4, 199, 65676, 1873, 8074, 6393, 12660, 8870, 27411, 2978, 5517,
  18390, 9983]
/-- Each seventh place of a row, up to 231. -/
def taken (p : ℕ) : Bool := p % 256 % 7 = 0 ∧ p % 256 ≤ 231
def places : List ℕ := (List.range 1536).filter taken
/-- The cosines, in 32 bits each. -/
def cosines : ℕ := Nat.ofDigits (2 ^ 32) ((List.range 512).map fun m => (2 ^ 24 + if m ≤ 128 then quarter.getD m 0 else if m ≤ 256 then
  -quarter.getD (256 - m) 0 else if m ≤ 384 then -quarter.getD (m - 256) 0 else quarter.getD (512 - m) 0).toNat)
def cosAt (N m : ℕ) : ℤ := ((N >>> (32 * m)) % 2 ^ 32 : ℕ) - 2 ^ 24
theorem cosine_eq (m : ℕ) : cosine (m % 512) = cosAt cosines (m % 512) := by
  have : ∀ m < 512, (if m ≤ 128 then quarter.getD m 0 else if m ≤ 256 then -quarter.getD (256 - m) 0
    else if m ≤ 384 then -quarter.getD (m - 256) 0 else quarter.getD (512 - m) 0) = cosAt cosines m := by decide +kernel
  rw [Whiteout.cosines _ (Nat.mod_lt _ (by norm_num)), this _ (Nat.mod_lt _ (by norm_num))]
theorem ball_eq : sampleInBall ml65 ⟨fun _ i => ballBytes.getD i 0, fun _ i => ballBytes.getD i 0⟩ Mldsa.used (ballBytes.take 48) =
    some chal := by decide +kernel
theorem co_chal {i : ℕ} (h : i < 256) : co chal i = coef i := by simp [co, chal, h]
theorem spec_eq (t : ℕ) (h : t < 128) : Spec chal t = spec.getD t 0 := by
  have key : ∀ t < 128, (((∑ i ∈ range 256, coef i * cosAt cosines (i * (2 * t + 1) % 512)).natAbs + 49) ^ 2 +
    ((∑ i ∈ range 256, coef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512)).natAbs + 49) ^ 2) >>> 40 + 1 = spec.getD t 0 := by
    decide +kernel
  have e (i : Fin 256) : chal.get i = coef i := by simp [chal, Vector.get]; rfl
  rw [← key t h, Spec, Whiteout.spectrum, ← Fin.sum_univ_eq_sum_range (fun i => coef i * cosAt cosines (i * (2 * t + 1) % 512)),
    ← Fin.sum_univ_eq_sum_range (fun i => coef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512))]
  simp only [e, cosine_eq, Fin.val_ofNat, Nat.mod_eq_of_lt h]
theorem passes : Passes chal := by
  refine ⟨?_, fun t h => ?_⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, coef a * if j ≤ a then coef (a - j) else -coef (256 + a - j)) ^ 2 ≤ 2048 := by
      decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_chal ha, turn]
    split
    · rw [co_chal (by omega)]
    · rw [co_chal (by omega)]
  · rw [spec_eq t h]; revert t; decide +kernel
/-- The kernel at the distances 0, 7, 14 and so on, and the diagonal of the factor. -/
def kernel : List ℤ := [266510651910782976, 12158523024309408, -9694861558040800, -1991153915018144, 18180056344466560,
  14836122800736960, -26982432254246432, -15213007910306496, 7583792083394368, 13367208384114624,
  29430750495046432, 1869643650781504, -11354474985447680, 3720264482475648, -4840083540743680,
  8964817129064672, -30401948131081760, -10378474698601760, 18820074633823552, -17449298538633568,
  -11309110090758304, 23166763694142176, 24497640325539360, 1225747120664256, -2503962852944416,
  -16027012594631456, -4719889007777664, -23307152808603584, 4275396374543744, 10875336137282656,
  17930024578330880, 27030310276713152, -17933109835426112, 2081713461592160]
def diagonal : List ℕ := [941492706, 941404133, 941349725, 941346681, 941147531, 941005712, 940569375, 940408397, 940369166, 940239086,
  939738933, 939738614, 939658970, 939643895, 939638733, 939592578, 938947299, 938851829, 938595424, 938459094,
  938367557, 938103330, 937666529, 937658581, 937640232, 937478015, 937468874, 937130420, 937125734, 937081006,
  936890007, 936349717, 936218205, 936211939]
theorem inRow_places : ∀ r < 6, inRow places r = (List.range 34).map (7 * ·) := by decide +kernel
theorem factor_eq : factor (fun a b => (if a = b then (2 ^ 60 - 34 * 2 ^ 36 : ℤ) else 0) -
    kernel.getD (Nat.dist (if a < 34 then a else 0) (if b < 34 then b else 0)) 0) 34 = some diagonal := by decide +kernel
theorem every_of {α : Type} [Inhabited α] {n : ℕ} {f : ℕ → Option α} (h : ∀ i < n, (f i).isSome) :
    every n f = some fun i => (f i).getD default := if_pos h
theorem admits : Admits row places chal := by
  have eS : ∀ {f : ℕ → ℕ → ℕ}, (List.range 128).map (fun t => f t (Spec chal t)) = (List.range 128).map fun t => f t (spec.getD t 0) :=
    List.map_congr_left fun t ht => by rw [spec_eq t (List.mem_range.1 ht)]
  have eG (f : ℕ → ℕ → ℤ) : ∑ t ∈ range 128, f t (Spec chal t) = ∑ t ∈ range 128, f t (spec.getD t 0) :=
    sum_congr rfl fun t ht => by rw [spec_eq t (mem_range.1 ht)]
  unfold Admits
  extract_lets be y y1 y0 g kr A P1 P0
  have ek : ∀ j < 34, kr (7 * j) = kernel.getD j 0 := by
    have key : ∀ j < 34, (32 : ℤ) * ∑ t ∈ range 128, (((2 ^ 24 * be row.f2 (row.bB - row.bA) row.X2 * spec.getD t 0) ⌈/⌉
      (2 ^ 48 + (row.a2 : ℤ) * 2 ^ 33 - (be row.f2 row.bA row.X2 : ℕ) * (spec.getD t 0 : ℕ)).toNat : ℕ) : ℤ) *
        cosAt cosines (7 * j * (2 * t + 1) % 512) = kernel.getD j 0 := by decide +kernel
    intro j hj
    rw [← key j hj, show kr (7 * j) = 32 * ∑ t ∈ range 128, (g t : ℤ) * cosine (7 * j * (2 * t + 1) % 512) from rfl,
      sum_congr rfl fun t ht => by simp only [g, y0, y, spec_eq t (mem_range.1 ht), cosine_eq]; rfl]
  have eA : ∀ r < 6, factor (A r) row.m = some diagonal := fun r hr => by
    rw [← factor_eq]
    show factor (A r) 34 = _
    congr 1; funext a b
    have e (a : ℕ) : (inRow places r)[a]! = 7 * if a < 34 then a else 0 := by
      rw [inRow_places r hr]; split <;> simp [*]
    simp only [A, e, Nat.dist_mul_left]
    rw [ek _ (by unfold Nat.dist; split <;> split <;> omega)]; rfl
  have e1 : P1 = (9205222828261205473, 6081) := by
    rw [show P1 = product _ from congrArg product (eS (f := fun _ s => (2 ^ 48 + (row.a1 : ℤ) * 2 ^ 33 - (be row.f1 row.b1 row.X1 : ℕ) * s).toNat))]
    decide +kernel
  have e0 : P0 = (5486893178297910060, 6087) := by
    rw [show P0 = product _ from congrArg product (eS (f := fun _ s => (2 ^ 48 + (row.a2 : ℤ) * 2 ^ 33 - (be row.f2 row.bA row.X2 : ℕ) * s).toNat))]
    decide +kernel
  refine ⟨fun t ht => ?_, ?_, _, every_of fun r hr => by rw [eA r hr]; rfl, ?_⟩
  · simp only [y1, y0, y, spec_eq t ht]; revert t; decide +kernel
  · rw [show ∑ t ∈ range 128, g t = ∑ t ∈ range 128, (2 ^ 24 * be row.f2 (row.bB - row.bA) row.X2 * spec.getD t 0) ⌈/⌉
      (2 ^ 48 + (row.a2 : ℤ) * 2 ^ 33 - (be row.f2 row.bA row.X2 : ℕ) * (spec.getD t 0 : ℕ)).toNat from
      sum_congr rfl fun t ht => by simp only [g, y0, y, spec_eq t (mem_range.1 ht)]]
    decide +kernel
  · rw [List.flatMap_congr (g := fun _ => diagonal) fun r hr => by rw [eA r (List.mem_range.1 hr)]; rfl, e1, e0]
    extract_lets P
    rw [show P = (4622763361246266112, 6707) by decide +kernel,
      show (48 * 1408 + 180 * row.m - row.fe : ℤ) = (42 : ℕ) + 73634 by decide +kernel, zpow_add₀ two_ne_zero, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity) |>.trans_eq (congrArg _ (congrArg _ (by norm_num)))
    rw [show row.fm = 54736 from rfl]; norm_num
theorem round_zero : row.coarse.round 0 0 = some 0 := by decide +kernel
theorem finer_zero : row.finerAt 0 0 0 = some (0, 0) := by decide +kernel
theorem accepts : Accepts (2 ^ 65 * row.lm) 0 := .inr (by decide +kernel)
end Refine.RimeCapped.Witness

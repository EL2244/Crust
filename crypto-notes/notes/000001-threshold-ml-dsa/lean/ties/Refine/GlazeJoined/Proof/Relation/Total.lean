import Refine.GlazeJoined.Proof.Relation.Dual
/-! # The combination of the laws of a block, part by part -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

variable (L : Layout) (s : Input) (G : List ℤ) (m : Sent)
/-- The bit i, from the committed bit and the sent one. -/
def bitAt (i : ℕ) : Law := const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (L.bits + i)
def chal (x : F) : F := eval (residues s.c.toList) x
def turned (x : F) : Law := ∑ t ∈ range 256, x ^ t • onRow s.rotation t
theorem mixed_laws (γ : List F) : let g (i : ℕ) := γ.getD i 0; let bit := bitAt L m; let c := chal s; let f := turned s
    mixed (laws L s G m) γ = ∑ i ∈ range 215, g i • (times (L.bits + i) (L.bits + i) - entry (L.bits + i)) +
    (g 215 • (∑ i ∈ range 257, times (272 + i) (272 + i) + ranged bit 0 17 (2 ^ 17 - 1) - const (4101 ^ 2)) + g 216 • (∑ i ∈ range 63, bit (17 + i) - const 1) +
      g 217 • (entry 270 - ∑ u ∈ range 32, bit (17 + (31 + u))) +
      g 218 • (∑ i ∈ range 31, backAt i s.shifts.1 • bit (17 + i) + backAt 31 s.shifts.1 • entry 270 - entry 271) +
      g 219 • (∑ u ∈ range 32, backAt u s.shifts.2 • bit (17 + (31 + u)) - times 134 270) +
      g 220 • (entry 133 - ∑ i ∈ range 63, ((low[i]! : ℕ) : F) • bit (17 + i) - ranged bit 80 13 (2 ^ 13 - 1)) +
      g 221 • (∑ i ∈ range 63, ((high[i]! : ℕ) : F) • bit (17 + i) - entry 133 - ranged bit 93 13 (2 ^ 13 - 1))) +
    (g 222 • (∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 132 132 + ranged bit 106 17 (2 ^ 17 - 1) - const (s.row.b ^ 2)) +
      g 223 • ((2 : F) • entry 132 - ranged bit 106 17 (2 ^ 17 - 1) - ranged bit 123 17 (2 ^ 17 - 1)) +
      ∑ j ∈ range 128, g (224 + j) • (entry (136 + j) - part • (c (zeta j) • f (zeta j)⁻¹ + c (zeta j)⁻¹ • f (zeta j))) +
      g 352 • (entry 268 - onRow s.rotation 256)) +
    (g 353 • (∑ j ∈ range 128, times j (136 + j) + times 132 268 - (2 ^ 20 : F) • entry 269 - ranged bit 162 20 (2 ^ 20 - 1) + const (2 ^ 19)) +
      g 354 • (entry 269 - ranged bit 140 22 (2 * s.row.N1).toNat + const s.row.N1) +
      g 355 • (const (s.score - s.row.C) - entry (264 + s.attempt % 4) + (s.row.m0 : F) • times 133 269 + (s.row.m1 : F) • times 133 133 -
        ranged bit 182 33 (2 * s.row.slack).toNat + const s.row.slack)) +
    (∑ j : Fin 4, g (356 + j) • (entry (529 + j) + ∑ p ∈ range 4, s.lambda[p]! j • entry (264 + p) - const (s.link j)) +
      ∑ j : Fin 4, g (360 + j) • (entry (128 + j) + ∑ i ∈ range 128, (s.upsilon[j.val]!).getD i 0 • entry i - const (s.tie j))) +
    ∑ j ∈ range L.rows, g (364 + j) • (entry (533 + j) + onRow G j - const (m.z[j]! : ℤ)) := by
  simp only [laws, mixed_append, mixed_cons, mixed_nil, mixed_range, mixed_four, getD_drop, List.drop_drop, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, List.length_ofFn, Nat.reduceAdd, add_zero, add_assoc]
  unfold bitAt chal turned onRow backAt part
  with_reducible rfl

variable (bit : ℕ → Law) (g : ℕ → F)
theorem shell_eq (δ : ℕ × ℕ) : (∑ i ∈ range 257, g 0 • times (272 + i) (272 + i) - (g 0 * 4101 ^ 2 + g 1) • const 1 +
      (g 2 + g 3 * backAt 31 δ.1) • entry 270 + (-g 3) • entry 271 + (-g 4) • times 134 270 + (g 5 - g 6) • entry 133) +
    lifted bit (spreadOn 0 17 (2 ^ 17 - 1) (g 0) + ∑ i ∈ range 63, (g 1 + (if i < 31 then g 3 * backAt i δ.1 else g 4 * backAt (i - 31) δ.2 - g 2) +
      (g 6 * (high[i]! : ℕ) - g 5 * (low[i]! : ℕ))) • Pi.single (17 + i) 1 + spreadOn 80 13 (2 ^ 13 - 1) (-g 5) + spreadOn 93 13 (2 ^ 13 - 1) (-g 6)) =
    g 0 • (∑ i ∈ range 257, times (272 + i) (272 + i) + ranged bit 0 17 (2 ^ 17 - 1) - const (4101 ^ 2)) + g 1 • (∑ i ∈ range 63, bit (17 + i) - const 1) +
      g 2 • (entry 270 - ∑ u ∈ range 32, bit (17 + (31 + u))) + g 3 • (∑ i ∈ range 31, backAt i δ.1 • bit (17 + i) + backAt 31 δ.1 • entry 270 - entry 271) +
      g 4 • (∑ u ∈ range 32, backAt u δ.2 • bit (17 + (31 + u)) - times 134 270) +
      g 5 • (entry 133 - ∑ i ∈ range 63, ((low[i]! : ℕ) : F) • bit (17 + i) - ranged bit 80 13 (2 ^ 13 - 1)) +
      g 6 • (∑ i ∈ range 63, ((high[i]! : ℕ) : F) • bit (17 + i) - entry 133 - ranged bit 93 13 (2 ^ 13 - 1)) := by
  have cut : ∑ i ∈ range 63, (if i < 31 then g 3 * backAt i δ.1 else g 4 * backAt (i - 31) δ.2 - g 2) • bit (17 + i) =
      g 3 • ∑ i ∈ range 31, backAt i δ.1 • bit (17 + i) + (g 4 • ∑ u ∈ range 32, backAt u δ.2 • bit (17 + (31 + u)) - g 2 • ∑ u ∈ range 32, bit (17 + (31 + u))) := by
    rw [show 63 = 31 + 32 from rfl, sum_range_add, smul_sum, smul_sum, smul_sum, ← sum_sub_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i h => ?_) (sum_congr rfl fun u _ => ?_)
    · rw [if_pos (mem_range.1 h), mul_smul]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, sub_smul, mul_smul]
  rw [lifted_add, lifted_add, lifted_add, lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num),
    lifted_sum _ _ _ (by norm_num), const_smul (4101 ^ 2), ← smul_sum]
  simp only [add_smul _ _ (bit _), sub_smul _ _ (bit _), mul_smul _ _ (bit _), sum_add_distrib, sum_sub_distrib, cut, ← smul_sum]
  module
theorem dual_eq (R : List ℤ) (c : F → F) : ∑ t ∈ range 257, (if t < 256 then ∑ j ∈ range 256, dualAt g (fun j => c (zeta j)) j * zeta j ^ t else g 352) • onRow R t =
    ∑ j ∈ range 128, g (224 + j) • part • (c (zeta j) • ∑ t ∈ range 256, (zeta j)⁻¹ ^ t • onRow R t + c (zeta j)⁻¹ • ∑ t ∈ range 256, zeta j ^ t • onRow R t) +
      g 352 • onRow R 256 := by
  rw [sum_range_succ, if_neg (by omega), add_left_inj]
  simp only [smul_add, smul_sum, smul_smul, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun t h => ?_
  simp only [← add_smul]
  rw [if_pos (mem_range.1 h), ← sum_smul, show 256 = 128 + 128 from rfl, sum_range_add, ← sum_range_reflect (fun x => dualAt _ _ (128 + x) * _), ← sum_add_distrib]
  refine congrArg (fun x : F => x • onRow R t) (sum_congr rfl fun j hj => ?_)
  have hj := mem_range.1 hj
  rw [show 128 + (128 - 1 - j) = 255 - j by omega, dualAt, dualAt, if_pos hj, if_neg (by omega), show 255 - (255 - j) = j by omega, zeta_inv j (by omega)]
  ring
theorem roots_eq (b : ℤ) (R : List ℤ) (c : F → F) : let C (j : ℕ) := c (zeta j)
    (∑ j ∈ range 128, ((g 222 * C j * C (255 - j) * (part + part)) • times j j + g (224 + j) • entry (136 + j)) +
      g 222 • times 132 132 - (g 222 * b ^ 2) • const 1 + (g 223 + g 223) • entry 132 + g 352 • entry 268 +
      (-1 : F) • ∑ t ∈ range 257, (if t < 256 then ∑ j ∈ range 256, dualAt g C j * zeta j ^ t else g 352) • onRow R t) +
    lifted bit (spreadOn 106 17 (2 ^ 17 - 1) (g 222 - g 223) + spreadOn 123 17 (2 ^ 17 - 1) (-g 223)) =
    g 222 • (∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 132 132 + ranged bit 106 17 (2 ^ 17 - 1) - const (b ^ 2)) +
      g 223 • ((2 : F) • entry 132 - ranged bit 106 17 (2 ^ 17 - 1) - ranged bit 123 17 (2 ^ 17 - 1)) +
      ∑ j ∈ range 128, g (224 + j) • (entry (136 + j) - part • (c (zeta j) • ∑ t ∈ range 256, (zeta j)⁻¹ ^ t • onRow R t +
        c (zeta j)⁻¹ • ∑ t ∈ range 256, zeta j ^ t • onRow R t)) + g 352 • (entry 268 - onRow R 256) := by
  intro C
  have half : (part + part : F) = 128⁻¹ := by
    have : (2 : F) ≠ 0 := by decide
    rw [part, show (256 : F) = 2 * 128 by norm_num, mul_inv, ← add_mul, ← two_mul, mul_inv_cancel₀ this, one_mul]
  have sq : ∑ j ∈ range 128, (g 222 * C j * C (255 - j) * (part + part)) • times j j = g 222 • ∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j := by
    rw [smul_sum]
    refine sum_congr rfl fun j h => ?_
    have := mem_range.1 h
    simp only [C]
    rw [zeta_inv j (by omega), half, smul_smul, div_eq_mul_inv, mul_assoc, mul_assoc, mul_assoc]
  rw [lifted_add, lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), dual_eq, sum_add_distrib, sq, const_smul (b ^ 2 : F)]
  simp only [smul_sub (g (224 + _)), sum_sub_distrib]
  module
theorem score_eq (x : Numbers) (a : ℕ) (o : F) : (∑ j ∈ range 128, g 0 • times j (136 + j) + g 0 • times 132 268 +
      (g 1 - g 0 * 2 ^ 20) • entry 269 - (-(g 0 * 2 ^ 19 + g 1 * x.N1)) • const 1 + (-g 2) • entry (264 + a % 4) +
      (g 2 * x.m0) • times 133 269 + (g 2 * x.m1) • times 133 133 - (g 2 * (x.C - x.slack - o)) • const 1) +
    lifted bit (spreadOn 162 20 (2 ^ 20 - 1) (-g 0) + spreadOn 140 22 (2 * x.N1).toNat (-g 1) + spreadOn 182 33 (2 * x.slack).toNat (-g 2)) =
    g 0 • (∑ j ∈ range 128, times j (136 + j) + times 132 268 - (2 ^ 20 : F) • entry 269 - ranged bit 162 20 (2 ^ 20 - 1) + const (2 ^ 19)) +
      g 1 • (entry 269 - ranged bit 140 22 (2 * x.N1).toNat + const x.N1) +
      g 2 • (const (o - x.C) - entry (264 + a % 4) + (x.m0 : F) • times 133 269 + (x.m1 : F) • times 133 133 -
        ranged bit 182 33 (2 * x.slack).toNat + const x.slack) := by
  rw [lifted_add, lifted_add, lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), ← smul_sum,
    const_smul (2 ^ 19), const_smul (x.N1 : F), const_smul (o - x.C), const_smul (x.slack : F)]
  module
theorem bits_eq (B : ℕ → F) : ∑ i ∈ range 215, (g i • times (L.bits + i) (L.bits + i) +
      (B i - B i * (m.flips[i]! : ℕ) - B i * (m.flips[i]! : ℕ) - g i) • entry (L.bits + i) - (-(B i * (m.flips[i]! : ℕ))) • const 1) =
    ∑ i ∈ range 215, g i • (times (L.bits + i) (L.bits + i) - entry (L.bits + i)) + lifted (bitAt L m) B := by
  rw [lifted, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [bitAt, const_smul ((m.flips[i]! : ℕ) : F)]
  module

end Refine.GlazeJoined.Rel

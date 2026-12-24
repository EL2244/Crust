import Refine.GlazeLasting.Proof.Relation.Dual
/-! # The combination of the laws of a block, part by part -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

variable (s : Input) (G : List ℤ) (m : Sent)
/-- The bit i, from the committed bit and the sent one. -/
def bitAt (i : ℕ) : Law := const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (595 + i)
def chal (x : F) : F := eval (residues s.c.toList) x
def turned (x : F) : Law := ∑ t ∈ range 256, x ^ t • onRow s.rotation t
theorem onRow_eq (M : List ℤ) (t : ℕ) : onRow M t = ∑ i ∈ range 257, (M[257 * t + i]! : F) • entry (338 + i) := (rfl)
theorem mixed_laws (γ : List F) : let g (i : ℕ) := γ.getD i 0; let bit := bitAt m; let c := chal s; let f := turned s
    mixed (laws s G m) γ = ∑ i ∈ range 215, g i • (times (595 + i) (595 + i) - entry (595 + i)) +
    (g 215 • (∑ i ∈ range 257, times (338 + i) (338 + i) + ranged bit 0 17 (2 ^ 17 - 1) - const (4101 ^ 2)) + g 216 • (∑ i ∈ range 63, bit (17 + i) - const 1) +
      g 217 • (entry 261 - ∑ u ∈ range 32, bit (17 + (31 + u))) +
      g 218 • (∑ i ∈ range 31, backAt i s.shifts.1 • bit (17 + i) + backAt 31 s.shifts.1 • entry 261 - entry 262) +
      g 219 • (∑ u ∈ range 32, backAt u s.shifts.2 • bit (17 + (31 + u)) - times 130 261) +
      g 220 • (entry 129 - ∑ i ∈ range 63, ((low[i]! : ℕ) : F) • bit (17 + i) - ranged bit 80 13 (2 ^ 13 - 1)) +
      g 221 • (∑ i ∈ range 63, ((high[i]! : ℕ) : F) • bit (17 + i) - entry 129 - ranged bit 93 13 (2 ^ 13 - 1))) +
    (g 222 • (∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 128 128 + ranged bit 106 17 (2 ^ 17 - 1) - const (s.row.b ^ 2)) +
      g 223 • ((2 : F) • entry 128 - ranged bit 106 17 (2 ^ 17 - 1) - ranged bit 123 17 (2 ^ 17 - 1)) +
      ∑ j ∈ range 128, g (224 + j) • (entry (131 + j) - part • (c (zeta j) • f (zeta j)⁻¹ + c (zeta j)⁻¹ • f (zeta j))) +
      g 352 • (entry 259 - onRow s.rotation 256)) +
    (g 353 • (∑ j ∈ range 128, times j (131 + j) + times 128 259 - (2 ^ 20 : F) • entry 260 - ranged bit 162 20 (2 ^ 20 - 1) + const (2 ^ 19)) +
      g 354 • (entry 260 - ranged bit 140 22 (2 * s.row.N1).toNat + const s.row.N1) +
      g 355 • (const (s.score - s.row.C) - entry 263 + (s.row.m0 : F) • times 129 260 + (s.row.m1 : F) • times 129 129 -
        ranged bit 182 33 (2 * s.row.slack).toNat + const s.row.slack)) +
    ∑ j : Fin 4, g (356 + j) • (entry (264 + j) + s.lambda j • entry 263 - const (s.link j)) +
    ∑ j ∈ range 70, g (360 + j) • (entry (268 + j) + onRow G j - const (m.z[j]! : ℤ)) +
    ∑ j ∈ range 128, g (430 + j) • (entry j - (coefficient 0 + ∑ t ∈ Ico 1 128, (zeta j ^ t - zeta j ^ (256 - t)) • coefficient t)) +
    ∑ i ∈ range 1286, g (558 + i) • (times (810 + i) (810 + i) - entry (810 + i)) := by
  simp only [laws, mixed_append, mixed_cons, mixed_nil, mixed_range, mixed_four, getD_drop, List.drop_drop, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, List.length_ofFn, Nat.reduceAdd, add_zero, add_assoc]
  unfold bitAt chal turned
  simp only [onRow_eq]
  unfold backAt part
  with_reducible rfl

variable (bit : ℕ → Law) (g : ℕ → F)
theorem shell_eq (δ : ℕ × ℕ) : (∑ i ∈ range 257, g 0 • times (338 + i) (338 + i) - (g 0 * 4101 ^ 2 + g 1) • const 1 +
      (g 2 + g 3 * backAt 31 δ.1) • entry 261 + (-g 3) • entry 262 + (-g 4) • times 130 261 + (g 5 - g 6) • entry 129) +
    lifted bit (spreadOn 0 17 (2 ^ 17 - 1) (g 0) + ∑ i ∈ range 63, (g 1 + (if i < 31 then g 3 * backAt i δ.1 else g 4 * backAt (i - 31) δ.2 - g 2) +
      (g 6 * (high[i]! : ℕ) - g 5 * (low[i]! : ℕ))) • Pi.single (17 + i) 1 + spreadOn 80 13 (2 ^ 13 - 1) (-g 5) + spreadOn 93 13 (2 ^ 13 - 1) (-g 6)) =
    g 0 • (∑ i ∈ range 257, times (338 + i) (338 + i) + ranged bit 0 17 (2 ^ 17 - 1) - const (4101 ^ 2)) + g 1 • (∑ i ∈ range 63, bit (17 + i) - const 1) +
      g 2 • (entry 261 - ∑ u ∈ range 32, bit (17 + (31 + u))) + g 3 • (∑ i ∈ range 31, backAt i δ.1 • bit (17 + i) + backAt 31 δ.1 • entry 261 - entry 262) +
      g 4 • (∑ u ∈ range 32, backAt u δ.2 • bit (17 + (31 + u)) - times 130 261) +
      g 5 • (entry 129 - ∑ i ∈ range 63, ((low[i]! : ℕ) : F) • bit (17 + i) - ranged bit 80 13 (2 ^ 13 - 1)) +
      g 6 • (∑ i ∈ range 63, ((high[i]! : ℕ) : F) • bit (17 + i) - entry 129 - ranged bit 93 13 (2 ^ 13 - 1)) := by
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
    (∑ j ∈ range 128, ((g 222 * C j * C (255 - j) * (part + part)) • times j j + g (224 + j) • entry (131 + j)) +
      g 222 • times 128 128 - (g 222 * b ^ 2) • const 1 + (g 223 + g 223) • entry 128 + g 352 • entry 259 +
      (-1 : F) • ∑ t ∈ range 257, (if t < 256 then ∑ j ∈ range 256, dualAt g C j * zeta j ^ t else g 352) • onRow R t) +
    lifted bit (spreadOn 106 17 (2 ^ 17 - 1) (g 222 - g 223) + spreadOn 123 17 (2 ^ 17 - 1) (-g 223)) =
    g 222 • (∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 128 128 + ranged bit 106 17 (2 ^ 17 - 1) - const (b ^ 2)) +
      g 223 • ((2 : F) • entry 128 - ranged bit 106 17 (2 ^ 17 - 1) - ranged bit 123 17 (2 ^ 17 - 1)) +
      ∑ j ∈ range 128, g (224 + j) • (entry (131 + j) - part • (c (zeta j) • ∑ t ∈ range 256, (zeta j)⁻¹ ^ t • onRow R t +
        c (zeta j)⁻¹ • ∑ t ∈ range 256, zeta j ^ t • onRow R t)) + g 352 • (entry 259 - onRow R 256) := by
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
theorem score_eq (x : Numbers) (o : F) : (∑ j ∈ range 128, g 0 • times j (131 + j) + g 0 • times 128 259 +
      (g 1 - g 0 * 2 ^ 20) • entry 260 - (-(g 0 * 2 ^ 19 + g 1 * x.N1)) • const 1 + (-g 2) • entry 263 +
      (g 2 * x.m0) • times 129 260 + (g 2 * x.m1) • times 129 129 - (g 2 * (x.C - x.slack - o)) • const 1) +
    lifted bit (spreadOn 162 20 (2 ^ 20 - 1) (-g 0) + spreadOn 140 22 (2 * x.N1).toNat (-g 1) + spreadOn 182 33 (2 * x.slack).toNat (-g 2)) =
    g 0 • (∑ j ∈ range 128, times j (131 + j) + times 128 259 - (2 ^ 20 : F) • entry 260 - ranged bit 162 20 (2 ^ 20 - 1) + const (2 ^ 19)) +
      g 1 • (entry 260 - ranged bit 140 22 (2 * x.N1).toNat + const x.N1) +
      g 2 • (const (o - x.C) - entry 263 + (x.m0 : F) • times 129 260 + (x.m1 : F) • times 129 129 -
        ranged bit 182 33 (2 * x.slack).toNat + const x.slack) := by
  rw [lifted_add, lifted_add, lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), lifted_range _ _ _ _ (by norm_num), ← smul_sum,
    const_smul (2 ^ 19), const_smul (x.N1 : F), const_smul (o - x.C), const_smul (x.slack : F)]
  module
theorem bits_eq (B : ℕ → F) : ∑ i ∈ range 215, (g i • times (595 + i) (595 + i) +
      (B i - B i * (m.flips[i]! : ℕ) - B i * (m.flips[i]! : ℕ) - g i) • entry (595 + i) - (-(B i * (m.flips[i]! : ℕ))) • const 1) =
    ∑ i ∈ range 215, g i • (times (595 + i) (595 + i) - entry (595 + i)) + lifted (bitAt m) B := by
  rw [lifted, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [bitAt, const_smul ((m.flips[i]! : ℕ) : F)]
  module
theorem kappa_eq (K : ℕ → Law) : ∑ j ∈ range 128, g j • entry j +
    ∑ t ∈ range 128, (-onKappa (fun t => ∑ j ∈ range 256, (if j < 128 then g j else 0) * zeta j ^ t) t) • K t =
    ∑ j ∈ range 128, g j • (entry j - (K 0 + ∑ t ∈ Ico 1 128, (zeta j ^ t - zeta j ^ (256 - t)) • K t)) := by
  have cut (t : ℕ) : ∑ j ∈ range 256, (if j < 128 then g j else 0) * zeta j ^ t = ∑ j ∈ range 128, g j * zeta j ^ t := by
    rw [show 256 = 128 + 128 from rfl, sum_range_add, sum_eq_zero (s := range 128) (f := fun x => ite (128 + x < 128) _ _ * _) fun i _ => by rw [if_neg (by omega), zero_mul],
      add_zero]
    exact sum_congr rfl fun i m => by rw [if_pos (mem_range.1 m)]
  simp only [cut, neg_smul, sum_neg_distrib, smul_sub (g _), sum_sub_distrib, ← sub_eq_add_neg]
  rw [sub_right_inj]
  rw [show ∑ x ∈ range 128, onKappa (fun t => ∑ j ∈ range 128, g j * zeta j ^ t) x • K x = ∑ x ∈ Ico 0 128, _ from by rw [← range_eq_Ico],
    sum_eq_sum_Ico_succ_bot (by norm_num), onKappa, if_pos rfl,
    sum_congr rfl (s₁ := Ico (0 + 1) 128) (g := fun t => (∑ j ∈ range 128, g j * (zeta j ^ t - zeta j ^ (256 - t))) • K t) fun t m => by
      have := mem_Ico.1 m
      rw [onKappa, if_neg (by omega), ← sum_sub_distrib]
      exact congrArg (fun x : F => x • K t) (sum_congr rfl fun i _ => by ring)]
  simp only [smul_add, smul_sum, smul_smul, sum_add_distrib, sum_smul, pow_zero, mul_one]
  rw [add_right_inj]
  exact sum_comm
theorem moved_mixed (W : ℕ) (l : List Law) (γ : List F) : mixed (l.map (moved W)) γ = moved W (mixed l γ) := by
  induction l generalizing γ with
  | nil => rw [List.map_nil, mixed_nil]; rfl
  | cons a l ih => rw [List.map_cons, mixed_cons, mixed_cons, ih]; rfl

end Refine.GlazeLasting.Rel

import Refine.MoulinUnaided.Proof.Program.MapsHot
import Refine.MoulinUnaided.Proof.Program.MapsSlots
import Refine.MoulinUnaided.Proof.Program.MapsMix
/-! # src/maps.rs: each map and its transpose -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset Maps
variable [X : Ext]

omit X in
theorem Maps.sum_runs (f : ℕ → Fp) (m : ℕ) : ∑ j ∈ range (256 * m), f j = ∑ b ∈ range m, ∑ k ∈ range 256, f (256 * b + k) := by
  induction m with
  | zero => rw [Nat.mul_zero, sum_range_zero, sum_range_zero]
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (n := m)]
omit X in
theorem Maps.n_word : (do let i ← Std.lift (UScalar.hcast .I64 moulin_core.ntt.N); moulin_core.field.Fp.from_i64 i) ⦃ f =>
    Word f (256 : Fp) ⦄ := by
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (fp_from_i64 _) fun f hf => hf.congr ?_
  rw [UScalar.hcast_val_eq, n_val]; rfl
theorem apply_spec {m : maps.Map} {n} (hm : Fits m n) {s : Slice U64} {x} (h : Fps s.val n x) :
    maps.Map.apply m s ⦃ r => Fps r.val n fun i => ∑ j ∈ range n, mat m i j * x j ⦄ := by
  unfold maps.Map.apply
  cases m
  · refine spec_mono (transform_spec hm h true) fun r hr => hr.congr fun i hi => ?_
    simp only [mat, ite_mul, zero_mul]
    exact (block_sum hm hi fun k j => psi ^ ((2 * (i % 256) + 1) * k) * x j).symm
  · refine spec_mono (transform_spec hm h false) fun r hr => hr.congr fun i hi => ?_
    simp only [mat, ite_mul, zero_mul]
    exact (block_sum hm hi fun k j => (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * k + 1) * (i % 256)) * x j).symm
  · obtain rfl : n = 11264 := hm
    refine spec_mono (hadamard_spec h false) fun r hr => hr.congr fun i _ => ?_
    rw [sum_runs _ 44]
    refine sum_congr rfl fun b _ => sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    simp only [mat, show (256 * b + k) / 256 = b by omega, show (256 * b + k) % 256 = k by omega]; rfl
  · obtain rfl : n = 128 := hm
    exact one_hot_spec h
theorem transpose_spec {m : maps.Map} {n} (hm : Fits m n) {s : Slice U64} {x} (h : Fps s.val n x) :
    maps.Map.transpose m s ⦃ r => Fps r.val n fun j => ∑ i ∈ range n, mat m i j * x i ⦄ := by
  unfold maps.Map.transpose
  cases m
  · have w := n_word
    simp only [Std.lift, bind_tc_ok] at w ⊢
    refine spec_bind w fun f hf => spec_bind (reverse_spec hf hm h) fun s1 h1 => ?_
    refine spec_mono (transform_spec hm h1 false) fun r hr => hr.congr fun j hj => ?_
    simp only [mat, ite_mul, zero_mul, eq_comm (b := j / 256)]
    rw [block_sum hm hj fun k i => psi ^ ((2 * k + 1) * (j % 256)) * x i, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [entry, if_neg Bool.false_ne_true, psi_turn (by omega), show 255 - (256 - 1 - k) = k by omega,
      show 256 * ((256 * (j / 256) + (256 - 1 - k)) / 256) + (255 - (256 * (j / 256) + (256 - 1 - k)) % 256) =
        256 * (j / 256) + k by omega, mul_comm (x _), mul_mul_mul_comm, inv_mul_cancel₀ ne256, one_mul]
  · have w := n_word
    simp only [Std.lift, bind_tc_ok] at w ⊢
    refine spec_bind (transform_spec hm h true) fun s1 h1 => spec_bind w fun f hf => spec_bind (fp_inv hf) fun g hg => ?_
    refine spec_mono (reverse_spec hg hm h1) fun r hr => hr.congr fun j hj => ?_
    simp only [mat, ite_mul, zero_mul, eq_comm (b := j / 256)]
    rw [block_sum hm hj fun k i => (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * (j % 256) + 1) * k) * x i, sum_mul,
      show (256 * (j / 256) + (255 - j % 256)) % 256 = 255 - j % 256 by omega,
      show (256 * (j / 256) + (255 - j % 256)) / 256 = j / 256 by omega]
    refine sum_congr rfl fun k _ => ?_
    rw [entry, if_pos rfl, psi_turn (Nat.mod_lt _ (by norm_num)), mul_comm _ (256 : Fp)⁻¹, mul_assoc]
  · obtain rfl : n = 11264 := hm
    refine spec_mono (hadamard_spec h true) fun r hr => hr.congr fun j _ => ?_
    rw [sum_runs _ 44]
    refine sum_congr rfl fun b _ => sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    simp only [mat, show (256 * b + k) / 256 = b by omega, show (256 * b + k) % 256 = k by omega, Nat.and_comm k]; rfl
  · obtain rfl : n = 128 := hm
    exact one_hot_transposed_spec h
end Refine.MoulinUnaided.Prog

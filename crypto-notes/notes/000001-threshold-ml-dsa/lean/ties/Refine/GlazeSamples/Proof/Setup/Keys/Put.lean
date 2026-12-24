import Refine.GlazeSamples.Proof.Setup.Keys.Small
import Refine.GlazeJoined.Proof.Sign.Commit
/-! # Differences in bytes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Keys.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (Runs strs text)
open GlazeJoined (cut)
open GlazeLasting (IsPrefix)
open GlazeLasting.Setup (Ask)
open GlazeLasting.Setup.Turns (back_val clone32 copied copy_ok filled slice_range vec_mut zd zm zn)
open GlazeLasting.Trees (Grown IsNames title)
open MoulinUnaided.Ring (big big_sub wrap_eq)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Tags (All Holds all_replicate columns_eq room sec_deref sec_mut sec_new)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 mul32 sub32)
open _root_.Refine.GlazeSamples.Tie (Residues)

/-- The 14 bits that the code writes for a value. -/
def low (x : ℤ) : ℕ := ((x + 2 ^ 13) % 2 ^ 14).toNat
theorem low_lt (x) : low x < 2 ^ 14 := by unfold low; omega
theorem half_spec : setup.keys.HALF ⦃ r => r.val = 2 ^ 13 ⦄ := by
  unfold setup.keys.HALF
  have : params.DIFFERENCE_BITS.val = 14 := by simp [params.DIFFERENCE_BITS]
  step as ⟨i, hi⟩; step as ⟨r, hr⟩
  rw [one_shl i.val (by omega) r hr, show i.val = 13 by omega]
theorem word_spec (x : Slice I32) (i : Usize) {f} (h : Holds (·.val = ·) x.val 9984 f) (hx : ∀ i < 9984, |f i| ≤ 2 ^ 30) (hi : i.val < 2496) :
    setup.keys.put_loop0_loop0 ⟨0#usize, 4#usize⟩ x i 0#u64 ⦃ w => w.val = ∑ l ∈ range 4, low (f (4 * i.val + l)) * 2 ^ (14 * l) ∧ w.val < 2 ^ 56 ⦄ := by
  have := h.1; have := room
  have d : params.DIFFERENCE_BITS.val = 14 := by simp [params.DIFFERENCE_BITS]
  obtain ⟨H, eH, hH⟩ := spec_imp_exists half_spec
  have cH : (IScalar.hcast .U64 H).val = 8192 := by have := MoulinUnaided.Ring.hcast64 H; rw [hH] at this; omega
  unfold setup.keys.put_loop0_loop0
  refine index_loop _ (fun k (w : U64) => w.val = ∑ l ∈ range k, low (f (4 * i.val + l)) * 2 ^ (14 * l) ∧ w.val < 2 ^ (14 * k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' w hl e ⟨q1, q2⟩
    have hl : l.val < 4 := hl
    simp only [setup.keys.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, eH]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨y, hy⟩; step as ⟨i9, h9⟩; step as ⟨m, hm⟩
    have ey : y.val = f (4 * i.val + l.val) := by rw [← h1, ← h2, hy]; exact h.2 _ _
    have b := abs_le.1 (ey ▸ hx _ (by omega))
    have cl : (UScalar.cast .U32 l).val = l.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
    have lo : (IScalar.hcast .U64 (core.num.I32.wrapping_add y H) &&& m).val = low y.val := by
      have := MoulinUnaided.Ring.hcast64 (core.num.I32.wrapping_add y H)
      rw [add32 _ _ (by rw [hH, abs_lt]; omega), hH] at this
      rw [UScalar.val_and, show m.val = 2 ^ 14 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, low]; omega
    step as ⟨sh, hsh⟩
    step as ⟨z, hz⟩
    have es : sh.val = 14 * l.val := by rw [hsh, d, cl]
    have lt := low_lt y.val
    have top : low y.val * 2 ^ (14 * l.val) + 2 ^ (14 * l.val) ≤ 2 ^ (14 * (l.val + 1)) := by
      rw [Nat.mul_succ, pow_add, mul_comm (2 ^ _), ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
    have cap : 2 ^ (14 * (l.val + 1)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ez : z.val = low y.val * 2 ^ (14 * l.val) := by
      rw [hz, lo, es, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have : 0 < 2 ^ (14 * l.val) := by positivity
                                                                    simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, ez, Nat.or_comm, MoulinUnaided.Ring.or_add q2, sum_range_succ, ← q1, ← ey]
    omega
  · intro it it' w e q
    simp only [setup.keys.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem le_length (n x) : (le n x).length = n := by simp [le]
theorem put_length (f) : (put f).length = 17472 := by
  rw [put, GlazeJoined.Sign.flat_length _ 7 _ fun _ _ => le_length ..]; simp
theorem put_spec (x : Slice I32) (out : alloc.vec.Vec U8) {f} (h : Holds (·.val = ·) x.val 9984 f) (hx : ∀ i < 9984, |f i| ≤ 2 ^ 30) (ho : out.val.length < 2 ^ 30) :
    setup.keys.put x out ⦃ r => r.val.length = out.val.length + 17472 ∧ (Fit 14 9984 f → bytes r.val = bytes out.val ++ put f) ⦄ := by
  have := h.1; have := room
  unfold setup.keys.put setup.keys.put_loop0
  step as ⟨n, hn⟩
  have hn : n.val = 2496 := by rw [hn]; simp [h.1]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 7 * k ∧ (Fit 14 9984 f → bytes r.val = bytes out.val ++
    (List.range k).flatMap fun i => le 7 (∑ l ∈ range 4, (f (4 * i + l) + 2 ^ 13).toNat * 2 ^ (14 * l)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨q1, q2⟩
    simp only [setup.keys.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (word_spec x i h hx (by omega)) fun w ⟨w1, w2⟩ => spec_bind (GlazeJoined.Sign.array_to _ 7#usize (by simp)) fun s hs => ?_
    have ls : s.val.length = 7 := by simp [hs]
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, q1, ls]; omega, fun fit => ?_⟩
    rw [hr, bytes_append, q2 fit, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton, hs, bytes_take, u64_to_le, w1]
    congr 2
    rw [sum_congr rfl fun l m => show low (f (4 * i.val + l)) * 2 ^ (14 * l) = (f (4 * i.val + l) + 2 ^ 13).toNat * 2 ^ (14 * l) by
      have := fit (4 * i.val + l) (by have := mem_range.1 m; omega); rw [low]; congr 1; omega]
    simp [le, List.range_succ]
  · intro it it' r e q
    simp only [setup.keys.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at q; exact q⟩

end Refine.GlazeSamples.Keys.Own

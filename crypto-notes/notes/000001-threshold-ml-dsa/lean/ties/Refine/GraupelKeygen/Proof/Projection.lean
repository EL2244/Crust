import Refine.GraupelKeygen.Proof.ProjectionSums
import Refine.GraupelKeygen.Proof.ProjectionTests
import Refine.GraupelKeygen.Proof.ProjectionBack
import Refine.MoulinUnaided.Proof.Mac
/-! # src/projection.rs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Proj
theorem projection_new_spec (h : Hashes U) (sid) (coin : Slice U64) (x : List Fp) (hc : Holding coin.val x) (hx : x.length = 12) :
    projection.Projection.new sid coin ⦃ m => MatrixIs m (U.projection (bytes sid.val) x) ⦄ := by
  generalize hrow : U.projection (bytes sid.val) x = row
  have := usize_big
  have hM := main_val
  have hP := projection_val
  generalize hC : (fun (t n : ℕ) => upto4 (fun k => code row (4 * (t / 61440) + k) (t % 61440)) n) = C
  have lt (t n) : C t n < 4 ^ n := hC ▸ upto4_lt (fun _ => code_lt ..) n
  unfold projection.Projection.new
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [hM, hP] at hi2
  step as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 × alloc.vec.Vec U8 => MatrixIs ⟨r.1, r.2⟩ row) ?_ fun r hr => (spec_ok _).2 hr
  unfold projection.Projection.new_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    bytes r.1.val = (List.range k).flatMap (fun k => (row k).first 15360) ∧ r.1.val.length = 15360 * k ∧
    nats r.2.val = upTo (128 * 61440) fun t => C t (min 4 (k - 4 * (t / 61440)))) _ _ _ _ (by simp)
    ⟨by simp, by simp, by rw [ho, nats, replicate, show i3.val = 128 * 61440 by omega, ← hC]; simp [upto4]⟩ ?_ ?_
  · rintro k it it' ⟨rows, cols⟩ hk en ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rw [hP] at hk
    unfold projection.Projection.new_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨n, hn⟩
    refine spec_bind (h.projection sid coin x k n hc hx hk (by omega)) fun y hy => ?_
    rw [hrow] at hy
    have ey : y.val.map byte = upTo 15360 (row k) := by rw [← Proj.first_eq]; exact hy
    have l1 := len ey
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec U8 => nats s.val = upTo (128 * 61440) fun t => C t (min 4 (k + 1 - 4 * (t / 61440)))) ?_ fun s hs => ?_
    · unfold projection.Projection.new_loop0_loop0
      refine index_loop _ (fun i (s : alloc.vec.Vec U8) => nats s.val = upTo (128 * 61440) fun t =>
        C t (min 4 ((if t % 61440 < i then k.val + 1 else k.val) - 4 * (t / 61440)))) _ _ _ _ (by simp) (by simpa using h3) ?_ ?_
      · intro i it it' s hi en hs
        rw [hM] at hi
        have l2 := len hs
        unfold projection.Projection.new_loop0_loop0.body
        simp only [en, bind_tc_ok, Std.lift]
        step as ⟨a1, e1⟩
        step as ⟨a2, e2⟩
        step as ⟨a3, e3⟩
        step as ⟨a4, e4⟩
        step as ⟨a5, e5⟩
        step as ⟨a7, e7⟩
        step as ⟨a8, e8⟩
        step as ⟨a9, e9⟩
        step as ⟨a10, e10⟩
        step as ⟨a11, e11⟩
        rw [hM] at e11
        step as ⟨a12, e12⟩
        step as ⟨z, back, hz, hback⟩
        refine ⟨_, rfl, ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq]
        refine put hs _ _ ?_ fun t ht ne => by congr 1; split_ifs <;> omega
        have d1 : a12.val / 61440 = k / 4 := by omega
        have d2 : a12.val % 61440 = i := by omega
        have ez : z.val = C a12 (k % 4) := by
          rw [hz]; refine (get hs _).trans ?_
          rw [d1, d2, if_neg (by omega)]; congr 1; omega
        have e6 : (a5 &&& 3#u8).val = code row k i := by
          have := get ey (i := a1.val) (by omega)
          rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e5, e4, e3, e2, code, ← e1, ← this, byte_val, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
        have cl := code_lt row k i
        have e9' : a9.val = code row k i * 2 ^ (2 * (k.val % 4)) := by
          rw [e9, e6, e8, e7, Nat.shiftLeft_eq]
          refine Nat.mod_eq_of_lt ?_
          have : code row k i * 2 ^ (2 * (k.val % 4)) ≤ 3 * 2 ^ 6 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact this.trans_lt (by simp [U8.size, U8.numBits])
        have lz : z.val < 2 ^ (2 * (k.val % 4)) := by rw [ez, pow_mul]; exact lt _ _
        rw [UScalar.val_or, e9', Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt lz, Nat.add_comm, Nat.mul_comm, ez, d1, d2, if_pos (by omega),
          show min 4 (k.val + 1 - 4 * (k.val / 4)) = k % 4 + 1 by omega, ← hC]
        simp only [upto4, Finset.sum_range_succ, d1, d2, pow_mul, Nat.div_add_mod, show 2 ^ 2 = 4 from rfl]
      · intro it it' s en hs
        unfold projection.Projection.new_loop0_loop0.body
        simp only [en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun t _ => by rw [if_pos (by omega)])⟩
    · refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun r hr => (spec_ok _).2 ?_
      refine ⟨_, rfl, ?_, by simp [hr, h2, l1]; omega, hs⟩
      rw [hr, bytes_append, h1, List.range_succ, List.flatMap_append, deref_val, hy]; simp
  · rintro it it' ⟨rows, cols⟩ en ⟨h1, _, h3⟩
    unfold projection.Projection.new_loop0.body
    simp only [en, bind_tc_ok]
    rw [hP] at h1 h3
    refine (spec_ok _).2 ⟨_, rfl, h1, (columns_iff _ _).2 (h3.trans (upTo_congr fun t ht => ?_))⟩
    rw [← hC, show min 4 (512 - 4 * (t / 61440)) = 4 by omega]
end Refine.GraupelKeygen

import NistP.Small.Aeneas.Extra.Items
/-! # The program that reads eight digests -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp

theorem or_above {x y k : ℕ} (h : x < 2 ^ k) : x ||| y <<< k = x + 2 ^ k * y := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; ring
theorem shifted {x k : ℕ} (h : x < 65536) (hk : k ≤ 48) : x <<< k % U64.size = x <<< k := Nat.mod_eq_of_lt (by
  rw [Nat.shiftLeft_eq, show U64.size = 2 ^ 16 * 2 ^ 48 by simp [U64.size, U64.numBits]]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_right two_pos hk) (by positivity))
theorem widened {x : Usize} {y : U64} (e : y = UScalar.cast .U64 x) (h : x.val < 65536) : y.val = x.val := by
  rw [e, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)

/-- The words for digest i -/
def digestWords (n unit l i : ℕ) : List ℕ := [2 + 2 ^ 8 * min l n + 2 ^ 16 * slot 19 + 2 ^ 48 * (l * i), 5 + (2 ^ 16 + 2 ^ 32) * slot 19 + 2 ^ 48 * slot 4,
  9 + 2 ^ 8 + 2 ^ 16 * (fieldAt + (568 + i) * unit) + 2 ^ 32 * slot 19]

theorem eight_digests_spec (f : field.Field) (l : Usize) (hl : l.val ≤ 65) {n} (hn : (f.bits.val + 7) / 8 = n) (hu : f.unit.val ≤ 12) :
    curve.public.eight_digests f l ⦃ q => nl q.val = (List.range 8).flatMap (digestWords n f.unit.val l.val) ++ [0] ⦄ := by
  have len (k) : ((List.range k).flatMap (digestWords n f.unit.val l.val)).length = 3 * k := by induction k <;> simp_all [List.range_succ, digestWords]; omega
  unfold curve.public.eight_digests curve.public.eight_digests_loop machine.SLOT machine.N
  step as ⟨i, ei⟩; step as ⟨i1, e1⟩; step as ⟨m, em⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨t, et⟩; step as ⟨i4, e4⟩; step as ⟨u, eu⟩
  have m2 : i1.val = min l.val n := by rw [← hn]; simp only [e1, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  replace em : m.val = min l.val n := (widened em (by omega)).trans m2
  replace et : t.val = 190 := (widened et (by scalar_tac)).trans (by scalar_tac)
  replace eu : u.val = 40 := (widened eu (by scalar_tac)).trans (by scalar_tac)
  refine range_loop (fun k (q : Std.Array U64 25#usize) => nl q.val = (List.range k).flatMap (digestWords n f.unit.val l.val) ++ .replicate (25 - 3 * k) 0) (by decide)
    (by unfold machine.END; rfl) (fun i r q _ lt nx hq => ?_) fun r q nx hq => ?_
  · have lt : i.val < 8 := lt
    have li : l.val * i.val ≤ 65 * 8 := Nat.mul_le_mul hl lt.le
    have : (568 + i.val) * f.unit.val ≤ 576 * 12 := Nat.mul_le_mul (by omega) hu
    simp only [curve.public.eight_digests_loop.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : machine.Run => r.at.val = 536) (by unfold curve.public.PARKED comb.run machine.CAPACITY; step*) fun r0 er => ?_
    step as ⟨j2, f2⟩; step as ⟨j3, f3⟩
    replace f3 : j3.val = 568 + i.val := by omega
    step as ⟨j4, f4⟩; step as ⟨j5, f5⟩; step as ⟨j6, f6⟩; step as ⟨z, fz⟩; step as ⟨j7, f7⟩
    refine spec_bind (Pₘ := fun c : U64 => c.val = 2) (by unfold machine.LOAD; step*) fun c ec => ?_
    step as ⟨j9, f9⟩; step as ⟨j10, f10⟩; step as ⟨j11, f11⟩; step as ⟨j12, f12⟩; step as ⟨j13, f13⟩; step as ⟨j14, f14⟩; step as ⟨j15, f15⟩; step as ⟨j16, f16⟩; step as ⟨o1, g1⟩
    refine spec_bind (Pₘ := fun c : U64 => c.val = 5) (by unfold machine.REDUCE; step*) fun c1 ec1 => ?_
    step as ⟨j18, f18⟩; step as ⟨j19, f19⟩; step as ⟨j20, f20⟩; step as ⟨j21, f21⟩; step as ⟨j22, f22⟩; step as ⟨j23, f23⟩; step as ⟨o2, g2⟩; step as ⟨j24, f24⟩
    refine spec_bind (Pₘ := fun c : U64 => c.val = 9) (by unfold machine.SET; step*) fun c2 ec2 => ?_
    step as ⟨j26, f26⟩; step as ⟨j27, f27⟩; step as ⟨j28, f28⟩; step as ⟨j29, f29⟩; step as ⟨j30, f30⟩; step as ⟨o3, g3⟩
    refine ⟨_, rfl, ?_⟩
    rw [f3] at f4
    have vz : z.val = 504 + (568 + i.val) * f.unit.val := (widened fz (by omega)).trans (by omega)
    have v13 : j13.val = l.val * i.val := (widened f13 (by omega)).trans f12
    have w0 : j16.val = 2 + 2 ^ 8 * min l.val n + 2 ^ 16 * 190 + 2 ^ 48 * (l.val * i.val) := by
      rw [f16, UScalar.val_or, f11, UScalar.val_or, f9, UScalar.val_or, f14, f10, f7, ec, em, et, v13, shifted (by omega) (by decide), shifted (by omega) (by decide), shifted (by omega) (by decide), or_above (k := 8) (by decide), or_above (k := 16) (by omega), or_above (k := 48) (by omega)]
    have w1 : j23.val = 5 + (2 ^ 16 + 2 ^ 32) * 190 + 2 ^ 48 * 40 := by rw [f23, UScalar.val_or, f20, UScalar.val_or, f18, UScalar.val_or, f21, f19, f10, ec1, et, eu]; simp [U64.size, U64.numBits]
    have w2 : j30.val = 9 + 2 ^ 8 + 2 ^ 16 * (504 + (568 + i.val) * f.unit.val) + 2 ^ 32 * 190 := by
      rw [f30, UScalar.val_or, f28, UScalar.val_or, f26, UScalar.val_or, f27, f24, f19, ec2, et, vz, shifted (by omega) (by decide), shifted (by omega) (by decide), shifted (by decide) (by decide), or_above (k := 8) (by decide), or_above (k := 16) (by decide), or_above (k := 32) (by omega), Nat.mul_one]
    have lk := len i.val
    simp only [nl] at hq
    simp only [nl, g3, g2, g1, Array.set_val_eq, List.map_set, hq, w0, w1, w2, f29, f22, f15, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), lk, show 25 - 3 * i.val = 25 - 3 * (i.val + 1) + 3 by omega]
    simp [digestWords, List.replicate_succ, slot, fieldAt]
  · simp only [curve.public.eight_digests_loop.body, nx, bind_tc_ok]; exact (spec_ok _).2 ⟨q, rfl, hq⟩

end NistP.Small.Aeneas

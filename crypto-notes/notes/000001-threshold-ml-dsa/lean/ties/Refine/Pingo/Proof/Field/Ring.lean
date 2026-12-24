import Refine.Pingo.Proof.Field.Words
/-! # Sums, differences and products modulo the prime -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar ControlFlow field Fd

theorem Fd.is_mod {r : Fe} {n : ℕ} (h : low r.val 4 = n % prime) : Is r (n : F) := by
  refine ⟨?_, ?_⟩
  · rw [Canon, whole_eq, h]; exact Nat.mod_lt _ (by unfold prime; norm_num)
  · rw [fe, whole_eq, h, ZMod.natCast_mod]
theorem Fd.fe_eq (x : Fe) : fe x = (low x.val 4 : F) := by rw [fe, whole_eq]
theorem Fd.canon_iff (x : Fe) : Canon x ↔ low x.val 4 < prime := by rw [Canon, whole_eq]
theorem Fd.two256 : (2 : F) ^ 256 = 38 := by
  have e : (2 ^ 256 : ℕ) = 38 + prime * 2 := by unfold prime; norm_num
  have : ((2 ^ 256 : ℕ) : F) = ((38 + prime * 2 : ℕ) : F) := by rw [e]
  rwa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_pow] at this
theorem Fd.zero_bang (N : Usize) (j : ℕ) : ((Array.repeat N 0#u64).val[j]!).val = 0 := by by_cases h : j < N.val <;> simp [h]

theorem zero_is : Is Fe.ZERO 0 := by
  have := is_mod (r := Fe.ZERO) (n := 0) (by unfold Fe.ZERO; exact low_zeros _ _)
  simpa using this
@[step] theorem small_spec (x : U64) : Fe.small x ⦃ r => Is r x.val ⦄ := by
  have := lt64 x
  refine (spec_ok _).2 (is_mod ?_)
  rw [low_four, Nat.mod_eq_of_lt (by unfold prime; omega)]; simp
theorem one_is : Is Fe.ONE 1 := by
  have := is_mod (r := Fe.ONE) (n := 1) (by unfold Fe.ONE; rw [low_four]; simp [prime])
  simpa using this

@[step] theorem add_spec (a b : Fe) (ha : Canon a) (hb : Canon b) : Fe.Insts.CoreOpsArithAddFeFe.add a b ⦃ r => Is r (fe a + fe b) ⦄ := by
  unfold Fe.Insts.CoreOpsArithAddFeFe.add
  rw [canon_iff] at ha hb
  refine spec_bind (Pₘ := fun r => low r.val 4 = low a.val 4 + low b.val 4) ?_ fun z hz => ?_
  · unfold Fe.Insts.CoreOpsArithAddFeFe.add_loop
    refine index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧
      low s.2.2.1.val k + 2 ^ (64 * k) * s.2.2.2.val = low a.val k + low b.val k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨_, _, l, c⟩ hi e ⟨rfl, rfl, h2⟩
      have hi : i.val < 4 := by simpa using hi
      simp only [Fe.Insts.CoreOpsArithAddFeFe.add_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨s, d, h4⟩
      step as ⟨l', hl⟩
      rw [bang] at hu hv
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hi), low_succ, low_succ, pow_next, ← hu, ← hv]
      exact carry_step h4 h2
    · rintro it it' ⟨_, _, l, c⟩ e ⟨-, -, h2⟩
      simp only [Fe.Insts.CoreOpsArithAddFeFe.add_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      change low l.val 4 + 2 ^ (64 * 4) * c.val = low a.val 4 + low b.val 4 at h2
      unfold prime at *; omega
  · step with once_spec z (by omega) as ⟨r, hr⟩
    rw [fe_eq, fe_eq, ← Nat.cast_add, ← hz]
    exact is_mod hr

@[step] theorem sub_spec (a b : Fe) (ha : Canon a) (hb : Canon b) : Fe.Insts.CoreOpsArithSubFeFe.sub a b ⦃ r => Is r (fe a - fe b) ⦄ := by
  unfold Fe.Insts.CoreOpsArithSubFeFe.sub
  rw [canon_iff] at ha hb
  refine spec_bind (Pₘ := fun r => r.2.val ≤ 1 ∧ low r.1.val 4 + low b.val 4 = low a.val 4 + 2 ^ (64 * 4) * r.2.val) ?_ ?_
  · unfold Fe.Insts.CoreOpsArithSubFeFe.sub_loop
    refine index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ s.2.2.2.val ≤ 1 ∧
      low s.2.2.1.val k + low b.val k = low a.val k + 2 ^ (64 * k) * s.2.2.2.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨_, _, l, c⟩ hi e ⟨rfl, rfl, h1, h2⟩
      have hi : i.val < 4 := by simpa using hi
      simp only [Fe.Insts.CoreOpsArithSubFeFe.sub_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨s, d, h3, h4⟩
      step as ⟨l', hl⟩
      rw [bang] at hu hv
      refine ⟨_, rfl, rfl, rfl, h3, ?_⟩
      rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hi), low_succ, low_succ, pow_next, ← hu, ← hv]
      exact borrow_step (h4 h1) h2
    · rintro it it' ⟨_, _, l, c⟩ e ⟨-, -, h2⟩
      simpa [Fe.Insts.CoreOpsArithSubFeFe.sub_loop.body, e] using h2
  · rintro ⟨l, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step with raised_spec l c h1 as ⟨r, hr⟩
    have := low_lt l.val 4
    have e : low r.val 4 + low b.val 4 = low a.val 4 + prime * c.val ∧ low r.val 4 < prime := by
      unfold prime at *
      rcases (by omega : c.val = 0 ∨ c.val = 1) with c0 | c0 <;> rw [c0] at h2 hr ⊢ <;> omega
    refine ⟨(canon_iff r).2 e.2, ?_⟩
    rw [fe_eq, fe_eq, fe_eq, eq_sub_iff_add_eq, ← Nat.cast_add, e.1]; simp
@[step] theorem neg_spec (a : Fe) (ha : Canon a) : Fe.Insts.CoreOpsArithNegFe.neg a ⦃ r => Is r (-fe a) ⦄ :=
  spec_mono (sub_spec _ a zero_is.1 ha) fun r hr => by rwa [zero_is.2, zero_sub] at hr

theorem Fd.of_wide_low (t : Std.Array U64 8#usize) : Fe.of_wide t ⦃ r => Is r (low t.val 8 : ℕ) ⦄ := by
  unfold Fe.of_wide
  let hi (k : ℕ) := ∑ i ∈ Finset.range k, (t.val[i + 4]!).val * 2 ^ (64 * i)
  refine spec_bind (Pₘ := fun r => r.2.val ≤ 38 ∧ low r.1.val 4 + 2 ^ (64 * 4) * r.2.val = low t.val 4 + 38 * hi 4) ?_ ?_
  · unfold Fe.of_wide_loop
    refine index_loop _ (fun k s => s.2.val ≤ 38 ∧ low s.1.val k + 2 ^ (64 * k) * s.2.val = low t.val k + 38 * hi k) _ _ _ _
      (by simp) (by simp [hi]) ?_ ?_
    · rintro i it it' ⟨l, c⟩ hk e ⟨h1, h2⟩
      have hk : i.val < 4 := by simpa using hk
      have := max128
      simp only [Fe.of_wide_loop.body, e, lift, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨j, hj⟩
      step as ⟨v, hv⟩
      have := lt64 u; have := lt64 v
      dsimp only at h1 h2
      step as ⟨p, hp⟩
      step as ⟨s, hs⟩
      step as ⟨x, hx⟩
      step as ⟨l', hl⟩
      step as ⟨y, hy⟩
      simp only [c128] at hp hs hx
      have hp : p.val = 38 * v.val := by simpa using hp
      rw [Nat.shiftRight_eq_div_pow] at hy
      rw [bang] at hu hv
      rw [hj] at hv
      have by' : y.val ≤ 38 := by omega
      refine ⟨_, rfl, by show (UScalar.cast .U64 y).val ≤ 38; rw [c64]; exact (Nat.mod_le _ _).trans by', ?_⟩
      show low l'.val _ + _ * (UScalar.cast .U64 y).val = _ + 38 * ∑ i ∈ Finset.range (i.val + 1), _
      rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hk), low_succ, Finset.sum_range_succ, pow_next, ← hu, ← hv,
        mul_add, ← mul_assoc]
      exact carry_step (by rw [c64, c64]; omega) h2
    · rintro it it' ⟨l, c⟩ e h
      simpa [Fe.of_wide_loop.body, e] using h
  · rintro ⟨l, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step with fold_spec l c (by omega) as ⟨r, hr⟩
    have e : low t.val 8 = low t.val 4 + 2 ^ 256 * hi 4 := by
      refine (Finset.sum_range_add _ 4 4).trans ?_
      rw [Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [mul_add, pow_add, add_comm 4]; ring)
    have := is_mod hr
    rw [show 256 = 64 * 4 from rfl, h2] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rw [e]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, two256]
@[step] theorem of_wide_spec (t : Std.Array U64 8#usize) : Fe.of_wide t ⦃ r => Is r (Nat.ofDigits (2 ^ 64) (nats t.val) : ℕ) ⦄ := by
  rw [digits_eq, show t.val.length = 8 by simp]; exact of_wide_low t

theorem Fd.low_update (l : List U64) {m n : ℕ} (v) (h : m < n) (hl : m < l.length) :
    low (l.set m v) n + (l[m]!).val * 2 ^ (64 * m) = low l n + v.val * 2 ^ (64 * m) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (by omega : m = n ∨ m < n) with rfl | c
    · rw [low_set_succ l v hl, low_succ]; ring
    · have := ih c; rw [low_succ, low_succ, set_ne l v (by omega)]; omega

theorem Fd.row_spec (a b : Fe) (t : Std.Array U64 8#usize) (i : Usize) (hi : i.val < 4) :
    Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0 ⟨0#usize, 4#usize⟩ a b t i 0#u64 ⦃ r => r.1 = a ∧ r.2.1 = b ∧
      (∀ j, i.val + 4 ≤ j → r.2.2.1.val[j]! = t.val[j]!) ∧ low r.2.2.1.val 8 + r.2.2.2.val * 2 ^ (64 * (i.val + 4)) =
        low t.val 8 + (a.val[i.val]!).val * 2 ^ (64 * i.val) * low b.val 4 ⦄ := by
  unfold Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0
  refine index_loop _ (fun k r => r.1 = a ∧ r.2.1 = b ∧ (∀ j, i.val + k ≤ j → r.2.2.1.val[j]! = t.val[j]!) ∧
    low r.2.2.1.val 8 + r.2.2.2.val * 2 ^ (64 * (i.val + k)) = low t.val 8 + (a.val[i.val]!).val * 2 ^ (64 * i.val) * low b.val k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨_, _, l, c⟩ hk e ⟨rfl, rfl, h1, h2⟩
    have hk : j.val < 4 := by simpa using hk
    have := max128
    simp only [Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0.body, e, lift, bind_tc_ok]
    dsimp only at h1 h2
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have uv : u.val * v.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by have := lt64 u; omega) (by have := lt64 v; omega)
    step as ⟨p, hp⟩
    step as ⟨m, hm⟩
    step as ⟨w, hw⟩
    have := lt64 w; have := lt64 c
    simp only [c128] at hp
    step as ⟨s, hs⟩
    step as ⟨x, hx⟩
    step as ⟨m', hm'⟩
    step as ⟨l', hl⟩
    step as ⟨y, hy⟩
    simp only [c128] at hs hx
    rw [Nat.shiftRight_eq_div_pow] at hy
    rw [bang] at hu hv hw
    rw [hm] at hw
    refine ⟨_, rfl, rfl, rfl, fun n hn => ?_, ?_⟩
    · show l'.val[n]! = _
      rw [hl, Array.set_val_eq, set_ne _ _ (by omega), h1 n (by omega)]
    · show low l'.val 8 + (UScalar.cast .U64 y).val * _ = _
      have h3 := low_update l.val (UScalar.cast .U64 x) (show i.val + j.val < 8 by omega) (by simp; omega)
      have h4 : (UScalar.cast .U64 x).val + 2 ^ 64 * (UScalar.cast .U64 y).val = u.val * v.val + w.val + c.val := by
        rw [c64, c64]; omega
      rw [hl, Array.set_val_eq, hm', low_succ _ j.val, ← add_assoc i.val, pow_next, ← hu, ← hv]
      rw [← hw] at h3
      rw [← hu] at h2
      rw [mul_add 64, pow_add] at h2 h3 ⊢
      zify at h2 h3 h4 ⊢
      linear_combination h2 + h3 + (2 ^ (64 * i.val) * 2 ^ (64 * j.val)) * h4
  · rintro it it' ⟨_, _, l, c⟩ e h
    simpa [Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0.body, e] using h

@[step] theorem mul_spec (a b : Fe) : Fe.Insts.CoreOpsArithMulFeFe.mul a b ⦃ r => Is r (fe a * fe b) ⦄ := by
  unfold Fe.Insts.CoreOpsArithMulFeFe.mul
  refine spec_bind (Pₘ := fun r => low r.val 8 = low a.val 4 * low b.val 4) ?_ fun z hz => ?_
  · unfold Fe.Insts.CoreOpsArithMulFeFe.mul_loop0
    refine index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ (∀ j, k + 4 ≤ j → (s.2.2.val[j]!).val = 0) ∧
      low s.2.2.val 8 = low a.val k * low b.val 4) _ _ _ _ (by simp) ⟨rfl, rfl, fun j _ => zero_bang _ j, (low_zeros _ _).trans (by simp)⟩ ?_ ?_
    · rintro i it it' ⟨_, _, l⟩ hi e ⟨rfl, rfl, h1, h2⟩
      have hi : i.val < 4 := by simpa using hi
      simp only [Fe.Insts.CoreOpsArithMulFeFe.mul_loop0.body, e, bind_tc_ok]
      refine spec_bind (row_spec _ _ l i hi) ?_
      rintro ⟨_, _, t, c⟩ ⟨rfl, rfl, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      step as ⟨m, hm⟩
      step as ⟨l', hl⟩
      refine ⟨_, rfl, rfl, rfl, fun n hn => ?_, ?_⟩
      · show (l'.val[n]!).val = _
        rw [hl, Array.set_val_eq, set_ne _ _ (by omega), h3 n (by omega), h1 n (by omega)]
      · show low l'.val 8 = _
        have h5 := low_update t.val c (show i.val + 4 < 8 by omega) (by simp; omega)
        rw [h3 _ le_rfl, h1 _ le_rfl, h4, h2] at h5
        rw [hl, Array.set_val_eq, hm, low_succ _ i.val, add_mul]
        simpa using h5
    · rintro it it' ⟨_, _, l⟩ e ⟨-, -, -, h⟩
      simpa [Fe.Insts.CoreOpsArithMulFeFe.mul_loop0.body, e] using h
  · refine spec_mono (of_wide_low z) fun r hr => ?_
    rwa [hz, Nat.cast_mul, ← fe_eq, ← fe_eq] at hr

end Refine.Pingo

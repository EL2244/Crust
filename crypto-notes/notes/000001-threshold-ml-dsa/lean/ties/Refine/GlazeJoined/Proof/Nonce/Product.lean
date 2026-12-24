import Refine.GlazeJoined.Proof.Nonce.Words
/-! # Products of polynomials on raised entries -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get!)

theorem slice_read {T : Type} [Inhabited T] (w : Slice T) (i : Usize) (h : i.val < w.val.length) : w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem repeat_get {T : Type} [Inhabited T] (N : Usize) (x : T) (j : ℕ) (h : j < N.val) : (Array.repeat N x).val[j]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]

theorem xor_low {k y : ℕ} (h : y < 2 ^ k) : 2 ^ k * 1 ^^^ y = 2 ^ k * 1 + y := by
  rw [Nat.two_pow_add_eq_or_of_lt h]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.mul_one, Nat.testBit_two_pow]
  by_cases c : k = i
  · subst c; simp [Nat.testBit_lt_two_pow h]
  · simp [c]
theorem raised_spec (x : I64) (h : |x.val| < 2 ^ 31) : nonce.raised x ⦃ r => (r.val : ℤ) = 2 ^ 31 + x.val ⦄ := by
  unfold nonce.raised
  have := abs_lt.1 h
  simp only [lift, bind_tc_ok]
  step as ⟨m, em⟩
  have em : m.val = 2 ^ 31 := by rw [em]; simp [U32.size, U32.numBits]
  have v : ((IScalar.hcast .U32 x).val : ℤ) = x.val % 2 ^ 32 := by
    rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
  rw [show ∀ y : U32, (UScalar.cast .U64 y).val = y.val from fun y => by simp, UScalar.val_xor, em]
  generalize (IScalar.hcast .U32 x).val = a at v
  have e : a ^^^ 2 ^ 31 = (a + 2 ^ 31) % 2 ^ 32 := by
    have la : a < 2 ^ 32 := by omega
    rcases Nat.lt_or_ge a (2 ^ 31) with c | c
    · rw [Nat.xor_comm, ← Nat.mul_one (2 ^ 31), xor_low c, Nat.mul_one]; omega
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [← Nat.mul_one (2 ^ 31), ← xor_low (k := 31) (y := y) (by omega), Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, xor_low (by omega)]; omega
  omega
theorem neg_spec (x : I64) (h : |x.val| < 2 ^ 31) : core.num.I64.wrapping_neg x ⦃ r => r.val = -x.val ⦄ := by
  have := abs_lt.1 h
  refine (spec_ok _).2 ?_
  show (-x.bv).toInt = _
  rw [BitVec.toInt_neg, IScalar.bv_toInt_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
/-- The words hold (-B, B), raised by 2^31. -/
def Laid (b : Std.Array U64 512#usize) (B : R) : Prop :=
  ∀ i < 256, ((b.val[i]!).val : ℤ) = 2 ^ 31 - B[i]! ∧ ((b.val[256 + i]!).val : ℤ) = 2 ^ 31 + B[i]! ∧ |B[i]!| < 2 ^ 31
theorem Laid.get {b B} (h : Laid b B) {i k : ℕ} (hi : i < 256) (hk : k < 256) :
    ((b.val[256 - i + k]!).val : ℤ) = 2 ^ 31 + Mldsa.shifted B i k ∧ (b.val[256 - i + k]!).val < 2 ^ 32 := by
  unfold Mldsa.shifted
  split_ifs with c
  · obtain ⟨-, a, s⟩ := h (k - i) (by omega)
    have := abs_lt.1 s
    rw [show 256 - i + k = 256 + (k - i) by omega]; omega
  · obtain ⟨a, -, s⟩ := h (k + 256 - i) (by omega)
    have := abs_lt.1 s
    rw [show 256 - i + k = k + 256 - i by omega]; omega
theorem via32 (x : U64) (h : x.val < 2 ^ 32) : UScalar.cast .U64 (UScalar.cast .U32 x) = x :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega)
theorem WIDTH_val : nonce.add_product.WIDTH.val = 16 := by simp [nonce.add_product.WIDTH]

section
variable (b : Std.Array U64 512#usize) (up : Std.Array U64 256#usize)
/-- The sum of 256 words of b from place k on. -/
def window (k : ℕ) : Z64 := ∑ m ∈ range 256, u64 b.val[k + m]!
theorem window_succ (k : ℕ) : window b (k + 1) = window b k + u64 b.val[256 + k]! - u64 b.val[k]! := by
  have h1 := sum_range_succ (fun m => u64 b.val[k + m]!) 256
  have h2 := sum_range_succ' (fun m => u64 b.val[k + m]!) 256
  simp only [window, show ∀ m, k + 1 + m = k + (m + 1) by omega, Nat.add_comm 256 k]
  rw [h1, Nat.add_zero] at h2
  linear_combination -h2
theorem sums_spec (B : R) (hb : Laid b B) (hu : ∀ i < 256, (up.val[i]!).val < 2 ^ 32) (t : Usize) (ht : t.val < 16) :
    nonce.add_product_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ b up t (Array.repeat 16#usize 0#u64) ⦃ s =>
      ∀ j < 16, u64 s.val[j]! = ∑ i ∈ range 256, u64 up.val[i]! * u64 b.val[256 - i + (16 * t.val + j)]! ⦄ := by
  have hN := N_val; have hW := WIDTH_val
  unfold nonce.add_product_loop1_loop0
  refine index_loop _ (fun k (s : Std.Array U64 16#usize) => ∀ j < 16, u64 s.val[j]! =
    ∑ i ∈ range k, u64 up.val[i]! * u64 b.val[256 - i + (16 * t.val + j)]!) _ _ _ _ (by simp) (fun j hj => ?_) ?_ ?_
  · rw [repeat_get _ _ _ hj]; simp [u64]
  · rintro i it it' s hi e a
    have hi : i.val < 256 := hN ▸ hi
    have lb : b.val.length = 512 := b.property
    simp only [nonce.add_product_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    rw [hW] at e2 e6
    step as ⟨p, ep, lp⟩
    have get (j : ℕ) (hj : j < 16) : p.val[j]! = b.val[256 - i.val + (16 * t.val + j)]! := by
      rw [ep, List.slice, show (Array.to_slice b).val = b.val by simp, getElem!_pos _ _ (by rw [List.length_take, List.length_drop]; omega),
        getElem!_pos _ _ (by omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    have inner : nonce.add_product_loop1_loop0_loop0 ⟨0#usize, nonce.add_product.WIDTH⟩ up s i p ⦃ r => ∀ j < 16,
        u64 r.val[j]! = u64 s.val[j]! + u64 up.val[i.val]! * u64 p.val[j]! ⦄ := by
      unfold nonce.add_product_loop1_loop0_loop0
      refine spec_mono (fill_loop _ (fun j v => u64 v = u64 s.val[j]! + u64 up.val[i.val]! * u64 p.val[j]!) _ _ _ (by simp) (by simp [hW]) ?_ ?_)
        fun r h j hj => h.1 j (by simp) (by omega)
      · intro j it it' x _ hj e _ h2
        have hj : j.val < 16 := hW ▸ hj
        simp only [nonce.add_product_loop1_loop0_loop0.body, e, bind_tc_ok, lift]
        step with read_spec x j (by simpa using hj) as ⟨y, ey⟩
        step with read_spec up i (by simpa using hi) as ⟨u, eu⟩
        step with slice_read p j (by simp at lp; omega) as ⟨v, ev⟩
        step as ⟨z, ez⟩
        refine ⟨_, ?_, by rw [ez]⟩
        rw [via32 u (eu ▸ hu _ hi), via32 v (by rw [ev, get _ hj]; exact (hb.get hi (by omega)).2), u64_add, u64_mul, ey, eu, ev, h2 _ (.inr le_rfl)]
      · intro it it' x e
        simp only [nonce.add_product_loop1_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    step with inner as ⟨r, er⟩
    exact ⟨_, rfl, fun j hj => by rw [er j hj, a j hj, sum_range_succ, get j hj]⟩
  · rintro it it' s e a
    simp only [nonce.add_product_loop1_loop0.body, e, bind_tc_ok]
    rw [hN] at a
    exact (spec_ok _).2 ⟨_, rfl, a⟩
end

theorem wraps : (0 : Z64) = (256 : ℕ) * 2 ^ 62 := by
  have : ((2 ^ 64 : ℕ) : Z64) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination -64 * this
theorem u64_int (x : U64) : u64 x = ((x.val : ℤ) : Z64) := (Int.cast_natCast _).symm
theorem add_product_spec (a : Ints) (ha : ∀ i < 256, |(a.val[i]!).val| < 2 ^ 31) (b) (B : R) (hb : Laid b B) (out : Ints) :
    nonce.add_product a b out ⦃ r => ∀ k < 256, i64 r.val[k]! = i64 out.val[k]! + ((intProduct B (ip a))[k]! : ℤ) ⦄ := by
  have hN := N_val; have hW := WIDTH_val
  have first : nonce.add_product_loop0 ⟨0#usize, glaze.ring.N⟩ a b (Array.repeat 256#usize 0#u64) 0#u64 ⦃ up both =>
      (∀ i < 256, ((up.val[i]!).val : ℤ) = 2 ^ 31 + (a.val[i]!).val) ∧ u64 both = ∑ i ∈ range 256, u64 up.val[i]! + window b 0 ⦄ := by
    unfold nonce.add_product_loop0
    refine index_loop _ (fun k (s : Std.Array U64 256#usize × U64) => (∀ i < k, ((s.1.val[i]!).val : ℤ) = 2 ^ 31 + (a.val[i]!).val) ∧
      u64 s.2 = ∑ i ∈ range k, (((2 ^ 31 + (a.val[i]!).val : ℤ) : Z64) + u64 b.val[i]!)) _ _ _ _ (by simp) ⟨fun i hi => absurd hi (Nat.not_lt_zero _), (sum_range_zero _).symm⟩ ?_ ?_
    · rintro i it it' ⟨up, both⟩ hi e ⟨a1, a2⟩
      have hi : i.val < 256 := hN ▸ hi
      simp only [nonce.add_product_loop0.body, e, bind_tc_ok, lift]
      step with read_spec a i (by simpa using hi) as ⟨x, ex⟩
      step with raised_spec x (ex ▸ ha _ hi) as ⟨y, ey⟩
      step as ⟨u, eu⟩
      step with read_spec u i (by simpa using hi) as ⟨z, ez⟩
      step with read_spec b i (by simp; omega) as ⟨w, ew⟩
      rw [eu, set_get _ _ _ _ (by simpa using hi), if_pos rfl] at ez
      refine ⟨_, rfl, fun j hj => ?_, ?_⟩
      · dsimp only
        rw [eu, set_get _ _ _ _ (by simpa using hi)]
        split_ifs with c
        · rw [ey, ex, c]
        · exact a1 j (by omega)
      · dsimp only at a2 ⊢
        rw [u64_add, u64_add, a2, sum_range_succ, ← ex, ← ey, ez, ew, add_assoc]; rfl
    · rintro it it' ⟨up, both⟩ e ⟨a1, a2⟩
      simp only [nonce.add_product_loop0.body, e, bind_tc_ok]
      rw [hN] at a1 a2
      refine (spec_ok _).2 ⟨_, rfl, a1, ?_⟩
      dsimp only at a1 a2 ⊢
      rw [a2, window, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [← a1 i (mem_range.1 hi), Nat.zero_add]; rfl
  unfold nonce.add_product
  step with first as ⟨up, both, h1, h2⟩
  step as ⟨n, en⟩
  rw [hN, hW] at en
  have hu (i : ℕ) (hi : i < 256) : (up.val[i]!).val < 2 ^ 32 := by have := h1 i hi; have := abs_lt.1 (ha i hi); omega
  have key (k : ℕ) (hk : k < 256) : ∑ i ∈ range 256, u64 up.val[i]! * u64 b.val[256 - i + k]! - (∑ i ∈ range 256, u64 up.val[i]! + window b (k + 1)) * 2 ^ 31 =
      ((intProduct B (ip a))[k]! : ℤ) := by
    rw [Glaze.Nonce.product_get _ _ _ hk, window, ← sum_range_reflect (fun m => u64 b.val[k + 1 + m]!), ← sum_add_distrib, sum_mul, ← sum_sub_distrib,
      Int.cast_sum, ← sub_zero (∑ i ∈ range 256, ((_ : ℤ) : Z64)), show (0 : Z64) = ∑ _i ∈ range 256, 2 ^ 62 by rw [sum_const, card_range, nsmul_eq_mul]; exact wraps, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [show k + 1 + (256 - 1 - i) = 256 - i + k by omega, u64_int, u64_int, h1 i hi, (hb.get hi hk).1, ip_get! _ _ hi]
    push_cast; ring
  unfold nonce.add_product_loop1
  refine index_loop _ (fun t (s : Ints × U64) => (∀ k < 256, i64 s.1.val[k]! = i64 out.val[k]! + if k < 16 * t then (((intProduct B (ip a))[k]! : ℤ) : Z64) else 0) ∧
    u64 s.2 = ∑ i ∈ range 256, u64 up.val[i]! + window b (16 * t)) _ _ _ _ (by simp) ⟨by simp, h2⟩ ?_ ?_
  · rintro t it it' ⟨o, c⟩ ht e ⟨a1, a2⟩
    have ht : t.val < 16 := by omega
    simp only [nonce.add_product_loop1.body, e, bind_tc_ok]
    step with sums_spec b up B hb hu t ht as ⟨s, es⟩
    have inner : nonce.add_product_loop1_loop1 ⟨0#usize, nonce.add_product.WIDTH⟩ b o c t s ⦃ o' c' =>
        (∀ k < 256, i64 o'.val[k]! = i64 out.val[k]! + if k < 16 * t.val + 16 then (((intProduct B (ip a))[k]! : ℤ) : Z64) else 0) ∧
        u64 c' = ∑ i ∈ range 256, u64 up.val[i]! + window b (16 * t.val + 16) ⦄ := by
      unfold nonce.add_product_loop1_loop1
      refine index_loop _ (fun j (x : Ints × U64) => (∀ k < 256, i64 x.1.val[k]! = i64 out.val[k]! +
        if k < 16 * t.val + j then (((intProduct B (ip a))[k]! : ℤ) : Z64) else 0) ∧
        u64 x.2 = ∑ i ∈ range 256, u64 up.val[i]! + window b (16 * t.val + j)) _ _ _ _ (by simp) ⟨a1, a2⟩ ?_ ?_
      · rintro j it it' ⟨o, c⟩ hj e ⟨b1, b2⟩
        have hj : j.val < 16 := hW ▸ hj
        dsimp only at b1 b2
        simp only [nonce.add_product_loop1_loop1.body, e, bind_tc_ok, lift]
        step as ⟨i, ei⟩
        step as ⟨p, ep⟩
        rw [hW] at ei
        have ep : p.val = 16 * t.val + j.val := by omega
        step as ⟨i1, e1⟩
        step with read_spec b i1 (by simp; omega) as ⟨x, ex⟩
        step with read_spec b p (by simp; omega) as ⟨y, ey⟩
        step with read_spec o p (by simp; omega) as ⟨z, ez⟩
        step with read_spec s j (by simpa using hj) as ⟨w, ew⟩
        have c1 : u64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add c x) y) = ∑ i ∈ range 256, u64 up.val[i]! + window b (p.val + 1) := by
          rw [u64_sub, u64_add, b2, window_succ, ex, ey, e1, hN, ep]; ring
        step as ⟨v, ev⟩
        have v1 : u64 v = u64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add c x) y) * 2 ^ 31 := by
          rw [u64, ev, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]; rfl
        step as ⟨o', eo⟩
        refine ⟨_, rfl, fun k hk => ?_, by rw [c1, ep]; rfl⟩
        dsimp only
        rw [eo, set_get _ _ _ _ (by simp; omega)]
        split_ifs with d1 d2 d3
        · rw [i64_add, i64_hcast, u64_sub, v1, c1, ez, ew, es _ hj, b1 _ (by omega), if_neg (by omega), ← ep, key _ (by omega), d1, add_zero]
        · omega
        · rw [b1 k hk, if_pos (by omega)]
        · rw [b1 k hk, if_neg (by omega)]
      · rintro it it' ⟨o, c⟩ e ⟨b1, b2⟩
        simp only [nonce.add_product_loop1_loop1.body, e, bind_tc_ok]
        rw [hW] at b1 b2
        exact (spec_ok _).2 ⟨_, rfl, b1, b2⟩
    step with inner as ⟨o', c', g1, g2⟩
    exact ⟨_, rfl, g1, g2⟩
  · rintro it it' ⟨o, c⟩ e ⟨a1, -⟩
    simp only [nonce.add_product_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [a1 k hk, if_pos (by omega)]⟩

end Refine.GlazeJoined.Fast

import Refine.GlazeSamples.Proof.Inner.Consts
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The weights of the way back to integers -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
open MoulinUnaided.Ring
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 4000
variable [L : Wide.Laws]

omit L in
theorem Q2_range : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 176 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
theorem down_spec (x : I192) (lo : 0 ≤ big x) (hi : big x < 2 ^ 180) : inner.primes.others_loop0_loop0_loop0 x ⦃ r => big r = big x % Q2 ⦄ := by
  unfold inner.primes.others_loop0_loop0_loop0
  have q := Q2_range
  refine loop.spec_decr_nat (fun y => (big y).toNat) (fun y => 0 ≤ big y ∧ big y < 2 ^ 180 ∧ big y % Q2 = big x % Q2) _ _ _ ?_ ⟨lo, hi, rfl⟩
  rintro y ⟨h0, h1, inv⟩
  simp only [inner.primes.others_loop0_loop0_loop0.body]
  refine spec_bind L.modulus fun m hm => spec_bind (less_spec _ _ (by rw [abs_lt]; omega)) fun w hw => ?_
  split
  · rename_i c
    have ge : ¬ big y < big m := fun d => by have := hw.1 d; rw [c] at this; simp at this
    refine spec_bind L.modulus fun m' hm' => spec_bind (big_sub _ _) fun z hz => (spec_ok _).2 ?_
    rw [wrap_eq (by rw [abs_lt]; omega), hm'] at hz
    exact ⟨⟨by omega, by omega, by rw [hz, Int.sub_emod_right, inv]⟩, by show (big z).toNat < (big y).toNat; omega⟩
  · rename_i c
    have lt : big y < big m := by by_contra d; exact c (UScalar.eq_of_val_eq (by simpa using hw.2 d))
    exact (spec_ok _).2 (show big y = _ by rw [← inv, Int.emod_eq_of_lt h0 (by omega)])
theorem bits_spec (k j : Usize) (hj : j.val < 8) (out : I192) (lo : 0 ≤ big out) (hi : big out < Q2) :
    inner.primes.others_loop0_loop0 k out j 27#i32 I192.ZERO ⦃ r => j.val ≠ k.val → big r = big out * P ⟨j.val, hj⟩ % Q2 ⦄ := by
  unfold inner.primes.others_loop0_loop0
  have q := Q2_range
  have pl := P_lt ⟨j.val, hj⟩
  refine loop.spec_decr_nat (fun s => s.1.val.toNat) (fun s => 0 ≤ s.1.val ∧ s.1.val ≤ 27 ∧ big s.2 = big out * (P ⟨j.val, hj⟩ / 2 ^ s.1.val.toNat : ℕ) % Q2)
    _ _ _ ?_ ⟨by simp, by simp, by
      show big I192.ZERO = big out * (P ⟨j.val, hj⟩ / 2 ^ 27 : ℕ) % Q2
      rw [big_zero, Nat.div_eq_of_lt pl.2]; simp⟩
  rintro ⟨bit, x⟩ ⟨h0, h1, inv⟩
  dsimp only at h0 h1 inv
  simp only [inner.primes.others_loop0_loop0.body]
  split
  · rename_i pos
    have pos : 0 < bit.val := by scalar_tac
    split
    · step as ⟨b, eb⟩
      have x0 : 0 ≤ big x := inv ▸ Int.emod_nonneg _ (by omega)
      have x1 : big x < Q2 := inv ▸ Int.emod_lt_of_pos _ q.1
      refine spec_bind (big_add _ _) fun d hd => spec_bind (prime_at j hj) fun p ep => ?_
      rw [wrap_eq (by rw [abs_lt]; omega)] at hd
      step as ⟨s, es⟩
      simp only [lift, bind_tc_ok]
      have et : (UScalar.cast .U64 (s &&& 1#u32)).val = P ⟨j.val, hj⟩ / 2 ^ b.val.toNat % 2 := by
        rw [wide_val, UScalar.val_and, es, ep, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
      generalize UScalar.cast .U64 (s &&& 1#u32) = t at et
      have t2 : big out * t.val = 0 ∨ big out * t.val = big out := by
        rcases Nat.mod_two_eq_zero_or_one (P ⟨j.val, hj⟩ / 2 ^ b.val.toNat) with c | c <;> simp [et, c]
      refine spec_bind (mul_u64_spec _ _) fun m hm => spec_bind (big_add _ _) fun n hn => ?_
      rw [wrap_eq (by rw [abs_lt]; clear * - t2 lo hi q; omega)] at hm
      have nb : 0 ≤ big d + big m ∧ big d + big m < 2 ^ 180 := by clear * - t2 lo hi q hm hd x0 x1; omega
      rw [wrap_eq (by rw [abs_lt]; clear * - nb; omega)] at hn
      have bb : 0 ≤ b.val ∧ b.val ≤ 27 ∧ b.val.toNat < bit.val.toNat ∧ bit.val.toNat = b.val.toNat + 1 := by clear * - eb pos h1; omega
      refine spec_bind (down_spec n (hn ▸ nb.1) (hn ▸ nb.2)) fun y hy => (spec_ok _).2 ⟨bb.1, bb.2.1, ?_, bb.2.2.1⟩
      show big y = big out * (P ⟨j.val, hj⟩ / 2 ^ b.val.toNat : ℕ) % Q2
      have e : P ⟨j.val, hj⟩ / 2 ^ b.val.toNat = 2 * (P ⟨j.val, hj⟩ / 2 ^ bit.val.toNat) + t.val := by
        rw [et, bb.2.2.2, pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
      rw [hy, hn, hd, hm, inv, e]
      generalize P ⟨j.val, hj⟩ / 2 ^ bit.val.toNat = u
      push_cast
      refine Int.ModEq.trans (((Int.mod_modEq _ _).add (Int.mod_modEq _ _)).add_right _) ?_
      rw [show big out * u + big out * u + big out * t.val = big out * (2 * u + t.val) by ring]
    · rename_i e
      have e : j.val = k.val := by simpa using e
      exact (spec_ok _).2 fun c => absurd e c
  · rename_i z
    have z : bit.val = 0 := by scalar_tac
    exact (spec_ok _).2 fun _ => by rw [inv, z]; simp
/-- The product of the first n primes but number k. -/
def but (k n : ℕ) : ℕ := ∏ j ∈ range n, if h : j < 8 ∧ j ≠ k then P ⟨j, h.1⟩ else 1
theorem others_spec (k : Usize) : inner.primes.others k ⦃ r => big r = but k.val 8 % Q2 ⦄ := by
  unfold inner.primes.others inner.primes.others_loop0
  have q := Q2_range
  refine count_loop _ 8 (fun n s => big s = but k.val n % Q2) _ _ 0#usize (Nat.zero_le _) (by
    show big I192.ONE = (but k.val 0 : ℕ) % Q2
    rw [big_one, but, prod_range_zero, Nat.cast_one, Int.emod_eq_of_lt (by omega) (by norm_num [Q2, GlazeLasting.Q, Moulin.P])]) ?_ ?_
  · intro s j hj inv
    simp only [inner.primes.others_loop0.body, if_pos (show j < 8#usize by scalar_tac)]
    refine spec_bind (bits_spec k j hj s (inv ▸ Int.emod_nonneg _ (by omega)) (inv ▸ Int.emod_lt_of_pos _ q.1)) fun y hy => ?_
    have : (if j != k then ok y else ok s : Result I192) ⦃ r => big r = but k.val (j.val + 1) % Q2 ⦄ := by
      rw [but, prod_range_succ, ← but]
      split
      · rename_i ne
        have ne : j.val ≠ k.val := fun e => by simp [UScalar.eq_of_val_eq e] at ne
        refine (spec_ok _).2 ?_
        rw [hy ne, inv, dif_pos ⟨hj, ne⟩, Nat.cast_mul, Int.mul_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.mul_emod]
      · rename_i e
        have e : j.val = k.val := by simpa using e
        exact (spec_ok _).2 (by rw [dif_neg (by simp [e]), mul_one, inv])
    refine spec_bind this fun o ho => ?_
    step as ⟨k1, ek⟩
    exact ⟨_, _, rfl, ek, ho⟩
  · intro s j hj inv
    simp only [inner.primes.others_loop0.body, if_neg (show ¬ j < 8#usize by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
/-- Limb j of 30 bits. -/
def limb (n j : ℕ) : ℕ := if j < 6 then n / 2 ^ (30 * j) % 2 ^ 30 else 0
omit L in
theorem limbs_spec (x : I192) {n : ℕ} (h : big x = n) : inner.primes.limbs x ⦃ r => ∀ j < 8, r.val[j]!.val = limb n j ⦄ := by
  unfold inner.primes.limbs inner.primes.limbs_loop
  refine count_loop _ 6 (fun m (s : E) => ∀ j < 8, s.val[j]!.val = if j < m then limb n j else 0) _ _ 0#usize (Nat.zero_le _) (fun j hj => by
    rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; rfl) ?_ ?_
  · intro s j hj inv
    simp only [inner.primes.limbs_loop.body, if_pos (show j < 6#usize by scalar_tac), lift, bind_tc_ok]
    have cj : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i, ei⟩
    refine spec_bind (shr_spec _ _ (by omega)) fun y hy => ?_
    step as ⟨w, ew⟩
    have ew : w.val = n / 2 ^ (30 * j.val) % 2 ^ 64 := by
      have := big_word y
      rw [getElem!_pos _ _ (by simp), ← ew, hy, h, ei, cj] at this
      exact_mod_cast this
    step as ⟨a, ea⟩
    have ea : a.val = 2 ^ 30 := by rw [ea, U32.size_eq]; decide
    step as ⟨b, eb⟩
    have ec : (UScalar.cast .U32 w &&& b).val = limb n j.val := by
      rw [UScalar.val_and, eb, ea, Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq, ew, limb, if_pos hj]
      simp only [UScalarTy.numBits]; omega
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun m hm => ?_⟩
    rw [et, Array.set_val_eq, at_set]
    split
    · rename_i c; rw [ec, c.1, if_pos (by omega)]
    · rename_i c
      have : m ≠ j.val := fun e => c ⟨e, by simp; omega⟩
      rw [inv m hm]; exact if_congr (by omega) rfl rfl
  · intro s j hj inv
    simp only [inner.primes.limbs_loop.body, if_neg (show ¬ j < 6#usize by scalar_tac)]
    refine (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
    rw [inv m hm]; split
    · rfl
    · rw [limb, if_neg ‹_›]
/-- Entry j of the row of prime k. -/
def weight (k : Fin 8) (j : ℕ) : ℕ := if j = 6 then 2 ^ 58 / P k else limb (but k 8 % Q2) j
theorem weights_table : inner.primes.WEIGHTS ⦃ t => ∀ k : Fin 8, ∀ j < 8, half t.val[k.val]! j = weight k j ⦄ := by
  unfold inner.primes.WEIGHTS inner.primes.weights inner.primes.weights_loop
  refine count_loop _ 8 (fun n (s : Std.Array Two 8#usize) => ∀ k : Fin 8, k.val < n → ∀ j < 8, half s.val[k.val]! j = weight k j) _ _ 0#usize (Nat.zero_le _)
    (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s k hk inv
    simp only [inner.primes.weights_loop.body, if_pos (show k < 8#usize by scalar_tac), lift, bind_tc_ok]
    have pl := P_lt ⟨k.val, hk⟩
    refine spec_bind (others_spec k) fun o ho => spec_bind (limbs_spec o (n := but k.val 8 % Q2) (ho.trans (Int.natCast_mod _ _).symm)) fun row hr => ?_
    step as ⟨a, ea⟩
    have ea : a.val = 2 ^ 58 := by rw [ea, U64.size_eq]; decide
    refine spec_bind (prime_at k hk) fun p ep => ?_
    have wp := (wide_val p).trans ep
    step as ⟨d, ed⟩
    have cd : (UScalar.cast .U32 d).val = 2 ^ 58 / P ⟨k.val, hk⟩ := by
      rw [UScalar.cast_val_eq, ed, ea, wp]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simp only [UScalarTy.numBits]; omega))
    step as ⟨row1, e1⟩
    refine spec_bind (paired_spec row1) fun y hy => ?_
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun m hm j hj => ?_⟩
    rw [et, Array.set_val_eq, at_set]
    split
    · rename_i c
      obtain rfl : m = ⟨k.val, hk⟩ := Fin.ext c.1
      rw [hy j hj, e1, Array.set_val_eq, at_set, weight]
      by_cases c : j = 6
      · rw [if_pos ⟨c, by simp⟩, if_pos c, cd]
      · rw [if_neg fun d => c d.1, if_neg c, hr j hj]
    · rename_i c; exact inv m (by by_contra d; exact c ⟨by omega, by simpa using hk⟩) j hj
  · intro s k hk inv
    simp only [inner.primes.weights_loop.body, if_neg (show ¬ k < 8#usize by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, fun m => inv m m.2⟩
theorem all_table : inner.primes.ALL ⦃ t => ∀ j < 8, half t j = limb (Q2 - but 8 8 % Q2) j ⦄ := by
  unfold inner.primes.ALL
  have q := Q2_range
  refine spec_bind (others_spec _) fun o ho => spec_bind L.modulus fun m hm => spec_bind (big_sub _ _) fun d hd => ?_
  have h0 : 0 ≤ big o := ho ▸ Int.emod_nonneg _ (by omega)
  have h1 : big o < Q2 := ho ▸ Int.emod_lt_of_pos _ q.1
  rw [wrap_eq (by rw [abs_lt]; omega), hm, ho] at hd
  refine spec_bind (limbs_spec d (n := Q2 - but 8 8 % Q2) ?_) fun row hr => spec_mono (paired_spec row) fun r h j hj => (h j hj).trans (hr j hj)
  rw [hd, Nat.cast_sub (Nat.mod_lt _ (by exact_mod_cast q.1)).le]; rfl

end Refine.GlazeSamples.Inner.Own

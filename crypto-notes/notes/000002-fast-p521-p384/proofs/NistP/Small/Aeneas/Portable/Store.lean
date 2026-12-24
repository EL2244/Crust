import NistP.Small.Aeneas.Portable.Loops
/-! # check, flip and store -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

theorem check_spec (ok : U64) (a m : Nine) : words.check ok a m ⦃ r => r.val = if 0 < num a.val ∧ num a.val < num m.val then ok.val else 0 ⦄ := by
  unfold words.check
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  · split at hi <;> omega
  step as ⟨_, e⟩
  rw [e, UScalar.val_and, hk, hi]
  split <;> simp [and_ones]

theorem flip_eq {E : Type} {L : Usize} (inst : words.Entry E L) (z) (g : U64) :
    ∃ mask : U64, mask.val = (if g.val % 2 = 1 then ones else 0) ∧ words.flip inst z g = inst.negate z mask := by
  have e : (g &&& 1#u64).val = g.val % 2 := by rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  obtain ⟨k, hk, h⟩ := spec_imp_exists (neg_bit (g &&& 1#u64) (by omega))
  exact ⟨k, e ▸ h, by simp [words.flip, lift, hk, arch.opaque]⟩

theorem byte_num (l : List U64) (i : ℕ) : num l / 256 ^ i % 256 = (l[i / 8]!).val >>> (i % 8 * 8) % 256 := by
  apply Nat.eq_of_testBit_eq fun b => ?_
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight, testBit_num]
  by_cases h : b < 8
  · rw [show (b + 8 * i) / 64 = i / 8 by omega, show (b + 8 * i) % 64 = i % 8 * 8 + b by omega]
  · simp [h]

theorem store_spec (o : Slice U8) (a : Nine) (ok : U64) (h : o.length ≤ 72) (k : ok.val = 0 ∨ ok.val = ones) :
    words.store o a ok ⦃ r => r.length = o.length ∧ ∀ j < o.length, (r.val[j]!).val = if ok.val = 0 then 0 else num a.val / 256 ^ (o.length - 1 - j) % 256 ⦄ := by
  unfold words.store words.store_loop
  apply for_spec _ fun i (r : Slice U8) => r.length = o.length ∧ ∀ j < o.length, o.length ≤ j + i → (r.val[j]!).val = if ok.val = 0 then 0 else num a.val / 256 ^ (o.length - 1 - j) % 256
  · rintro i n r hi hn e ⟨hl, hr⟩
    simp only [words.store_loop.body, e, bind_tc_ok]
    have hi' : i.val < o.length := by simpa using hi
    step*
    refine ⟨_, rfl, by simp [*], fun j hj le => ?_⟩
    have e9 : i9.val = o.length - 1 - i.val := by scalar_tac
    by_cases c : j = i9.val
    · have : (s.val[j]!).val = i10.val := by simp [s_post, c]; rw [List.getElem?_set_self (by scalar_tac)]; rfl
      rw [this, i10_post, UScalar.cast_val_eq, i6_post, UScalar.val_and, show o.length - 1 - j = i.val by omega, byte_num, ← i1_post, ← i3_post, ← i4_post,
        getElem!_pos a.val i1.val (by scalar_tac), ← i2_post, ← i5_post]
      rcases k with k | k
      · simp [k]
      · rw [k, and_ones, if_neg (by decide)]; rfl
    · rw [← hr j hj (by omega)]; simp [s_post, List.getElem?_set_ne (Ne.symm c)]
  · rintro r _ e ⟨hl, hr⟩
    simp only [words.store_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hl, fun j hj => hr j hj (by simp)⟩
  · exact ⟨rfl, fun j hj le => by omega⟩

end NistP.Small.Aeneas.Port

import Refine.Rime87.Proof.Accept.Wide
/-! # accept.rs: the square of a number below 2^256, shifted by 256 bits -/
namespace Rime.Mldsa87.MaskedForm.Tie.Powers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

theorem add_row_spec (w : Array U64 8#usize) (x : U64) (p : Array U64 5#usize) (i : Usize) (hi : i.val < 4)
    (hz : ∀ m, i.val + 4 ≤ m → wd w m = 0) : accept.add_row w x p i ⦃ r =>
      num 8 r = num 8 w + pl i.val * x.val * num 4 p ∧ ∀ m, i.val + 5 ≤ m → wd r m = 0 ⦄ := by
  unfold accept.add_row accept.add_row_loop
  refine spec_bind (range_loop _ 4 (fun j (s : Array U64 8#usize × U128) => s.2.val < 18446744073709551616 ∧
    (∀ m, i.val + 4 ≤ m → wd s.1 m = 0) ∧ num 8 s.1 + pl (i.val + j) * s.2.val = num 8 w + pl i.val * x.val * num j p)
    (fun s : Array U64 8#usize × U128 => s.2.val < 18446744073709551616 ∧
    (∀ m, i.val + 4 ≤ m → wd s.1 m = 0) ∧ num 8 s.1 + pl (i.val + 4) * s.2.val = num 8 w + pl i.val * x.val * num 4 p)
    _ _ rfl (by simp) ⟨by simp, hz, by simp [num]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨o, c⟩ hj e ⟨h1, h0, h2⟩
    unfold accept.add_row_loop.body
    dsimp only at h0 h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨k, hk⟩
    have := wd_lt o k.val
    have hm : x.val * wd p j.val ≤ 18446744073709551615 * 18446744073709551615 :=
      Nat.mul_le_mul (by scalar_tac) (Nat.le_of_lt_succ (wd_lt p j.val))
    step with index_wd as ⟨a, ha⟩
    step with up_spec as ⟨a', ha'⟩
    step with up_spec as ⟨x', hx'⟩
    step with index_wd as ⟨b, hb⟩
    step with up_spec as ⟨b', hb'⟩
    have hm' : x'.val * b'.val = x.val * wd p j.val := by rw [hx', hb', hb]
    step as ⟨m, hm2⟩
    step as ⟨s0, hs0⟩
    step as ⟨s, hs⟩
    step as ⟨k', hk'⟩
    step with down_spec as ⟨lo, hlo⟩
    step as ⟨o', ho⟩
    step as ⟨c', hc⟩
    rw [Nat.shiftRight_eq_div_pow] at hc
    have k1 : lo.val + 18446744073709551616 * c'.val = wd o k'.val + x.val * wd p j.val + c.val := by
      rw [hk', ← hk]; omega
    have k2 := num_set o k' lo (by scalar_tac) 8 (by omega)
    rw [← ho] at k2
    refine ⟨_, rfl, by dsimp only; omega, fun m hm => ?_, ?_⟩
    · rw [ho, wd_set _ _ _ (by scalar_tac), if_neg (by omega), h0 m hm]
    · rw [num_succ j.val, ← Nat.add_assoc, pl_succ (i.val + j.val)]
      rw [hk'] at k1 k2
      rw [pl_add] at h2 k2 ⊢
      dsimp only
      zify at h2 k1 k2 ⊢
      linear_combination h2 + pl i.val * pl j.val * k1 + k2
  · rintro it ⟨o, c⟩ e h
    unfold accept.add_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨o, c⟩ ⟨h1, h0, h2⟩
    dsimp only at h0 h1 h2 ⊢
    step as ⟨k, hk⟩
    step with down_spec as ⟨lo, hlo⟩
    step as ⟨o', ho⟩
    have k2 := num_set o k lo (by scalar_tac) 8 (by omega)
    rw [← ho, h0 _ hk.ge, hlo, Nat.mod_eq_of_lt h1, hk] at k2
    refine ⟨by omega, fun m hm => ?_⟩
    rw [ho, wd_set _ _ _ (by scalar_tac), if_neg (by omega), h0 m (by omega)]

theorem num_make (a b c d e : U64) : num 5 (Array.make 5#usize [a, b, c, d, e]) =
    a.val + pl 1 * b.val + pl 2 * c.val + pl 3 * d.val + pl 4 * e.val := by
  simp [num, wd, sum_range_succ, pl, Array.make]
theorem num_low (p : Array U64 5#usize) (h : num 5 p < pl 4) : num 4 p = num 5 p := by
  rw [num_succ 4] at h ⊢
  rcases Nat.eq_zero_or_pos (wd p 4) with h0 | h0
  · rw [h0]; rfl
  · have := Nat.mul_le_mul_left (pl 4) h0
    omega

theorem wide_square_spec (p : Array U64 5#usize) (h : num 5 p < pl 4) :
    accept.wide_square p ⦃ r => num 5 r = num 5 p * num 5 p / pl 4 ⦄ := by
  unfold accept.wide_square accept.wide_square_loop
  refine spec_bind (index_wd p 4#usize (by simp)) fun top ht => spec_bind (massert_spec _ (UScalar.eq_of_val_eq ?_)) fun _ _ => ?_
  · rw [num_succ 4] at h
    exact ht.trans (Nat.eq_zero_of_not_pos fun k => absurd (Nat.le_mul_of_pos_right (pl 4) k) (by show ¬ _ ≤ pl 4 * wd p 4; omega))
  refine spec_bind (range_loop _ 4 (fun i (s : Array U64 8#usize) => num 8 s = num i p * num 4 p ∧ ∀ m, i + 4 ≤ m → wd s m = 0)
    (fun s : Array U64 8#usize => num 8 s = num 4 p * num 4 p) _ _ rfl (by simp) ⟨by simp [wd_zero, num], fun m _ => wd_zero m⟩ ?_ ?_) ?_
  · rintro i it it' o hi e ⟨h1, h0⟩
    unfold accept.wide_square_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step with index_wd as ⟨a, ha⟩
    refine spec_bind (add_row_spec o a p i hi h0) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, hr.2⟩
    rw [hr.1, h1, ha, num_succ i.val, Nat.add_mul]
  · rintro it o e h
    unfold accept.wide_square_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1⟩
  · intro o ho
    step with index_wd as ⟨a, ha⟩
    step with index_wd as ⟨b, hb⟩
    step with index_wd as ⟨c, hc⟩
    step with index_wd as ⟨d, hd⟩
    have k : num 8 o = num 4 o + pl 4 * (wd o 4 + pl 1 * wd o 5 + pl 2 * wd o 6 + pl 3 * wd o 7) := by
      rw [num_succ 7, num_succ 6, num_succ 5, num_succ 4, pl_add 4 1, pl_add 4 2, pl_add 4 3]; ring
    have := num_lt o 4
    rw [num_make, ha, hb, hc, hd, ← num_low p h, ← ho, k, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this]
    simp
end Rime.Mldsa87.MaskedForm.Tie.Powers

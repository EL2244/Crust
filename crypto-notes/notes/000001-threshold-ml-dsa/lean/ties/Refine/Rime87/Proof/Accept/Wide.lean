import Refine.Rime87.Proof.Keycheck.Base
/-! # accept.rs: sums, differences and quotients of numbers in words of 64 bits -/
namespace Rime.Mldsa87.MaskedForm.Tie.Powers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

/-- The weight of the word n. -/
def pl (n : ℕ) : ℕ := 18446744073709551616 ^ n
/-- The word k of a. -/
def wd {N : Usize} (a : Array U64 N) (k : ℕ) : ℕ := (a.val[k]!).val
/-- The number in the first n words of a, least first. -/
def num {N : Usize} (n : ℕ) (a : Array U64 N) : ℕ := ∑ k ∈ range n, pl k * wd a k
variable {N : Usize}

theorem pl_succ (n : ℕ) : pl (n + 1) = pl n * 18446744073709551616 := pow_succ _ _
theorem pl_add (m n : ℕ) : pl (m + n) = pl m * pl n := pow_add _ _ _
theorem wd_lt (a : Array U64 N) (k : ℕ) : wd a k < 18446744073709551616 := (a.val[k]!).hBounds
theorem num_succ (n : ℕ) (a : Array U64 N) : num (n + 1) a = num n a + pl n * wd a n := sum_range_succ _ _
theorem num_lt (a : Array U64 N) : ∀ n, num n a < pl n
  | 0 => by simp [num, pl]
  | n + 1 => by
    have h := num_lt a n
    have := Nat.mul_le_mul_left (pl n) (wd_lt a n)
    rw [Nat.succ_eq_add_one, Nat.mul_add] at this
    rw [num_succ, pl_succ]
    omega
theorem wd_set (a : Array U64 N) (i : Usize) (x : U64) (hi : i.val < N.val) (k : ℕ) :
    wd (a.set i x) k = if k = i.val then x.val else wd a k := by
  simp only [wd, Array.set_val_eq]
  split_ifs with h
  · rw [h, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using hi)]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
theorem num_set_ge (a : Array U64 N) (i : Usize) (x : U64) (hi : i.val < N.val) {n : ℕ} (h : n ≤ i.val) :
    num n (a.set i x) = num n a :=
  sum_congr rfl fun k hk => by rw [wd_set a i x hi, if_neg (by have := mem_range.1 hk; omega)]
theorem num_set_top (a : Array U64 N) (i : Usize) (x : U64) (hi : i.val < N.val) :
    num (i.val + 1) (a.set i x) = num i.val a + pl i.val * x.val := by
  rw [num_succ, num_set_ge a i x hi le_rfl, wd_set a i x hi, if_pos rfl]
theorem num_set (a : Array U64 N) (i : Usize) (x : U64) (hi : i.val < N.val) :
    ∀ n, i.val < n → num n (a.set i x) + pl i.val * wd a i.val = num n a + pl i.val * x.val
  | n + 1, h => by
    rw [num_succ, num_succ, wd_set a i x hi]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := num_set a i x hi n h
      rw [if_neg (by omega)]; omega
    · rw [num_set_ge a i x hi h.ge, if_pos h.symm, ← h]; omega
theorem wd_zero (k : ℕ) : wd (Array.repeat N 0#u64) k = 0 := by
  simp only [wd, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
theorem num_zero (n : ℕ) : num n (Array.repeat N 0#u64) = 0 := by simp [num, wd_zero]
theorem index_wd (a : Array U64 N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x.val = wd a i.val ⦄ :=
  spec_mono (index_get a i h) fun x hx => by rw [hx, wd]
theorem up_spec (x : U64) : lift (UScalar.cast .U128 x) ⦃ y => y.val = x.val ⦄ := by
  simp only [Std.lift, spec_ok, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)
theorem down_spec (x : U128) : lift (UScalar.cast .U64 x) ⦃ y => y.val = x.val % 18446744073709551616 ⦄ := by
  simp only [Std.lift, spec_ok, UScalar.cast_val_eq]; rfl
theorem one_shl : 1#u128 <<< 64#i32 ⦃ y => y.val = 18446744073709551616 ⦄ := by
  step*

/-- The test after a loop, which passes. -/
theorem passed {α : Type} {P : α → Prop} (s : α × U128) (h0 : s.2 = 0#u128) (h : P s.1) :
    (let (o, c) := s; do massert (c = 0#u128); ok o : Result α) ⦃ P ⦄ :=
  spec_bind (massert_spec _ h0) fun _ _ => (spec_ok _).2 h
theorem wide_add_spec (x y : Array U64 5#usize) (h : num 5 x + num 5 y < pl 5) :
    accept.wide_add x y ⦃ r => num 5 r = num 5 x + num 5 y ⦄ := by
  unfold accept.wide_add accept.wide_add_loop
  refine spec_bind (range_loop _ 5 (fun i (s : Array U64 5#usize × U128) => s.2.val ≤ 1 ∧
    num i s.1 + pl i * s.2.val = num i x + num i y) (fun s => s.2 = 0#u128 ∧ num 5 s.1 = num 5 x + num 5 y) _ _ rfl (by simp)
    (by simp [num]) ?_ ?_) fun s h => passed s h.1 h.2
  · rintro i it it' ⟨o, c⟩ hi e ⟨h1, h2⟩
    unfold accept.wide_add_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    have := wd_lt x i.val
    have := wd_lt y i.val
    step with index_wd as ⟨a, ha⟩
    step with up_spec as ⟨a', ha'⟩
    step with index_wd as ⟨b, hb⟩
    step with up_spec as ⟨b', hb'⟩
    step as ⟨s0, hs0⟩
    step as ⟨s, hs⟩
    step with down_spec as ⟨lo, hlo⟩
    step as ⟨o', ho⟩
    step as ⟨c', hc⟩
    rw [Nat.shiftRight_eq_div_pow] at hc
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    have k : lo.val + 18446744073709551616 * c'.val = wd x i.val + wd y i.val + c.val := by omega
    rw [ho, num_set_top _ _ _ (by simpa using hi), num_succ, num_succ, pl_succ]
    dsimp only
    zify at h2 k ⊢
    linear_combination h2 + pl i.val * k
  · rintro it ⟨o, c⟩ e ⟨h1, h2⟩
    unfold accept.wide_add_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain h0 | h0 : c.val = 0 ∨ c.val = 1 := by omega
    all_goals rw [h0] at h2; exact ⟨UScalar.eq_of_val_eq (by show c.val = 0; omega), by dsimp only; omega⟩

theorem wide_sub_spec (x y : Array U64 5#usize) (h : num 5 y ≤ num 5 x) :
    accept.wide_sub x y ⦃ r => num 5 r + num 5 y = num 5 x ⦄ := by
  unfold accept.wide_sub accept.wide_sub_loop
  refine spec_bind (range_loop _ 5 (fun i (s : Array U64 5#usize × U128) => s.2.val ≤ 1 ∧
    num i s.1 + num i y = num i x + pl i * s.2.val) (fun s => s.2 = 0#u128 ∧ num 5 s.1 + num 5 y = num 5 x) _ _ rfl (by simp)
    (by simp [num]) ?_ ?_) fun s h => passed s h.1 h.2
  · rintro i it it' ⟨o, c⟩ hi e ⟨h1, h2⟩
    unfold accept.wide_sub_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    have := wd_lt x i.val
    have := wd_lt y i.val
    step with one_shl as ⟨t, ht⟩
    step with index_wd as ⟨a, ha⟩
    step with up_spec as ⟨a', ha'⟩
    step as ⟨s0, hs0⟩
    step with index_wd as ⟨b, hb⟩
    step with up_spec as ⟨b', hb'⟩
    step as ⟨s1, hs1⟩
    step as ⟨s, hs⟩
    step with down_spec as ⟨lo, hlo⟩
    step as ⟨o', ho⟩
    step as ⟨u, hu⟩
    rw [Nat.shiftRight_eq_div_pow] at hu
    step as ⟨c', hc⟩
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    have k : lo.val + wd y i.val + c.val = wd x i.val + 18446744073709551616 * c'.val := by omega
    rw [ho, num_set_top _ _ _ (by simpa using hi), num_succ, num_succ, pl_succ]
    dsimp only
    zify at h2 k ⊢
    linear_combination h2 + pl i.val * k
  · rintro it ⟨o, c⟩ e ⟨h1, h2⟩
    unfold accept.wide_sub_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := num_lt o 5
    obtain h0 | h0 : c.val = 0 ∨ c.val = 1 := by omega
    all_goals rw [h0] at h2; exact ⟨UScalar.eq_of_val_eq (by show c.val = 0; omega), by dsimp only; omega⟩

theorem wide_div_spec (x : Array U64 5#usize) (d : U64) (hd : 0 < d.val) :
    accept.wide_div x d ⦃ r => num 5 r.1 = num 5 x / d.val ∧ r.2.val = num 5 x % d.val ⦄ := by
  unfold accept.wide_div accept.wide_div_loop
  refine range_loop _ 5 (fun i (s : Array U64 5#usize × U128) => s.2.val < d.val ∧ (∀ k < 5 - i, wd s.1 k = 0) ∧
    d.val * num 5 s.1 + pl (5 - i) * s.2.val + num (5 - i) x = num 5 x) _ _ _ rfl (by simp)
    (by simp [num_zero, wd_zero, hd]) ?_ ?_
  · rintro i it it' ⟨o, c⟩ hi e ⟨h1, h0, h2⟩
    unfold accept.wide_div_loop.body
    dsimp only at h0 h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    have hdl : d.val < 18446744073709551616 := d.hBounds
    step as ⟨k, hk⟩
    have := wd_lt x k.val
    step with one_shl as ⟨t, ht⟩
    have hm : c.val * t.val + 18446744073709551616 ≤ d.val * 18446744073709551616 := by rw [ht]; omega
    step as ⟨s0, hs0⟩
    step with index_wd as ⟨a, ha⟩
    step with up_spec as ⟨a', ha'⟩
    step as ⟨s, hs⟩
    step with up_spec as ⟨d1, hd1⟩
    step as ⟨q, hq⟩
    step with down_spec as ⟨lo, hlo⟩
    step as ⟨o', ho⟩
    step with up_spec as ⟨d2, hd2⟩
    step as ⟨c', hc⟩
    rw [hd1] at hq; rw [hd2] at hc
    have hq' : q.val < 18446744073709551616 := by rw [hq, Nat.div_lt_iff_lt_mul hd]; omega
    have k1 : d.val * lo.val + c'.val = c.val * 18446744073709551616 + wd x k.val := by
      rw [hlo, Nat.mod_eq_of_lt hq', hq, hc, Nat.div_add_mod, hs, hs0, ht, ha', ha]
    have k2 := num_set o k lo (by scalar_tac) 5 (by omega)
    rw [h0 _ (by omega), ← ho] at k2
    have e1 : 5 - i.val = k.val + 1 := by omega
    have e2 : 5 - (i.val + 1) = k.val := by omega
    rw [e1, num_succ k.val, pl_succ k.val] at h2
    refine ⟨_, rfl, hc ▸ Nat.mod_lt _ hd, fun j hj => ?_, ?_⟩
    · rw [ho, wd_set _ _ _ (by scalar_tac), if_neg (by omega), h0 j (by omega)]
    · rw [e2]; dsimp only
      zify at h2 k1 k2 ⊢
      linear_combination h2 + pl k.val * k1 + d.val * k2
  · rintro it ⟨o, c⟩ e ⟨h1, -, h2⟩
    unfold accept.wide_div_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have h3 : c.val + d.val * num 5 o = num 5 x := by simpa [num, pl, Nat.add_comm] using h2
    have := (Nat.div_mod_unique hd).2 ⟨h3, h1⟩
    exact ⟨this.1.symm, this.2.symm⟩
end Rime.Mldsa87.MaskedForm.Tie.Powers

import Refine.FrazilRobust.Statement.Items
import Refine.FrazilRobust.Proof.Letter.Write
import Refine.Frazil.Proof.Profile.Calls
/-! The body of a request. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Classical
open frazil_robust.items (Order)
open Refine.Frazil.Proof (MOST_val cast16)
open Common (Bytes)

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem array_inj {N : Usize} {a b : Array U8 N} (h : bytes a.val = bytes b.val) : a = b := Aeneas.Std.Array.ext _ _ (bytes_injective h)
theorem le_part (n : ℕ) (b : Bytes) (h : n ≤ b.length) : le n (number (b.take n)) = b.take n := by
  have := le_number (b.take n)
  rwa [List.length_take_of_le h] at this
theorem number_part (n : ℕ) (b : Bytes) : number (b.take n) < 256 ^ n :=
  (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..))

theorem number_byte (b : Bytes) (i : ℕ) : number ((b.drop i).take 1) = (b.getD i 0).val := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases b.drop i <;> simp [number]

theorem bodyOf_length (o : Order) : (bodyOf o).length = 39 := by simp [bodyOf]
theorem bodyOf_inj {o o' : Order} (h : o.attempts.val < 2 ^ 16 ∧ o.kits.val < 2 ^ 16 ∧ o.coins.val < 2 ^ 16)
    (h' : o'.attempts.val < 2 ^ 16 ∧ o'.kits.val < 2 ^ 16 ∧ o'.coins.val < 2 ^ 16) (e : bodyOf o = bodyOf o') : o = o' := by
  obtain ⟨e, e5⟩ := List.append_inj e (by simp)
  obtain ⟨e, e4⟩ := List.append_inj e (by simp)
  obtain ⟨e, e3⟩ := List.append_inj e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  obtain ⟨a, k, c, s, l⟩ := o
  obtain ⟨a', k', c', s', l'⟩ := o'
  have hs : s.toNat = s'.toNat := le_inj (s.toNat_lt.trans (by norm_num)) (s'.toNat_lt.trans (by norm_num)) e4
  obtain rfl : a = a' := UScalar.eq_of_val_eq (le_inj h.1 h'.1 e1)
  obtain rfl : k = k' := UScalar.eq_of_val_eq (le_inj h.2.1 h'.2.1 e2)
  obtain rfl : c = c' := UScalar.eq_of_val_eq (le_inj h.2.2 h'.2.2 e3)
  obtain rfl : l = l' := array_inj e5
  obtain rfl : s = s' := by cases s <;> cases s' <;> simp_all
  rfl
theorem small_of {o : Order} (h : InBounds o) : o.attempts.val < 2 ^ 16 ∧ o.kits.val < 2 ^ 16 ∧ o.coins.val < 2 ^ 16 := by
  unfold InBounds at h; omega
theorem orderIn_body {o : Order} (h : InBounds o) : orderIn (bodyOf o) = .ok o := by
  have e : ∃ o', InBounds o' ∧ bodyOf o' = bodyOf o := ⟨o, h, rfl⟩
  rw [orderIn, if_neg, dif_pos e, bodyOf_inj (small_of e.choose_spec.1) (small_of h) e.choose_spec.2]
  rw [bodyOf_length]
  cases hs : o.short <;> simp [bodyOf, le, List.range_succ, hs]
theorem orderIn_ok {b o} (h : orderIn b = .ok o) : InBounds o ∧ bodyOf o = b := by
  unfold orderIn at h
  split_ifs at h with c e
  cases h
  exact e.choose_spec

theorem order_fits (o : Order) : Order.fits o = ok (decide (InBounds o)) := by
  have := usize_big
  have m0 : Array.index_usize frazil.items.MOST 0#usize = ok 128#usize := by simp [Array.index_usize, MOST_val]
  have m1 : Array.index_usize frazil.items.MOST 1#usize = ok 512#usize := by simp [Array.index_usize, MOST_val]
  have m2 : Array.index_usize frazil.items.MOST 2#usize = ok 128#usize := by simp [Array.index_usize, MOST_val]
  refine (spec_imp_exists (m := Order.fits o) (P := fun r => r = decide (InBounds o)) ?_).elim fun _ h => h.2 ▸ h.1
  unfold Order.fits InBounds
  simp only [m0, m1, m2, bind_tc_ok]
  split_ifs <;> step*
theorem order_encode (o : Order) : Order.encode o ⦃ r => bytes r.val = bodyOf o ⦄ := by
  have := usize_big
  unfold Order.encode
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => ?_
  have la : a.val.length = 2 := by simp [ha]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun b hb => ?_
  have lb : b.val.length = 4 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => ?_
  have lc : c.val.length = 6 := by simp [hc, lb]
  step as ⟨d, hd⟩
  refine spec_mono (extend_spec _ _ (by simp [hd, lc]; omega)) fun e he => ?_
  rw [he, hd, hc, hb, ha]
  simp only [bytes_append, to_slice_val, cast16, with_capacity_val, List.nil_append, bodyOf]
  cases o.short <;> simp [le] <;> rfl

theorem order_decode (W : Words64) (b : Slice U8) : Order.decode b ⦃ r => Matches (· = ·) r (orderIn (bytes b.val)) ⦄ := by
  have bad : b.val.length ≠ 39 → Matches (α := Order) (· = ·) (.Err .Malformed) (orderIn (bytes b.val)) := fun h => by
    rw [orderIn, if_pos (.inl (by simpa using h))]; rfl
  unfold Order.decode
  simp only [lift, Array.to_slice_mut]
  by_cases c : 0 + 2 ≤ b.val.length
  swap; · simpa [number_err 0#usize b 2#usize (not_le.1 c)] using bad (by omega)
  obtain ⟨x1, r1, e1, h1, k1⟩ := number_ok W 0#usize b 2#usize c (by simp)
  by_cases c : r1.val + 2 ≤ b.val.length
  swap; · simpa [e1, number_err r1 b 2#usize (not_le.1 c)] using bad (by simp at k1; omega)
  obtain ⟨x2, r2, e2, h2, k2⟩ := number_ok W r1 b 2#usize c (by simp)
  by_cases c : r2.val + 2 ≤ b.val.length
  swap; · simpa [e1, e2, number_err r2 b 2#usize (not_le.1 c)] using bad (by simp at k1 k2; omega)
  obtain ⟨x3, r3, e3, h3, k3⟩ := number_ok W r2 b 2#usize c (by simp)
  by_cases c : r3.val + 1 ≤ b.val.length
  swap; · simpa [e1, e2, e3, number_err r3 b 1#usize (not_le.1 c)] using bad (by simp at k1 k2 k3; omega)
  obtain ⟨x4, r4, e4, h4, k4⟩ := number_ok W r3 b 1#usize c (by simp)
  by_cases c : r4.val + 32 ≤ b.val.length
  swap; · simpa [e1, e2, e3, e4, take_err r4 b 32#usize (not_le.1 c)] using bad (by simp at k1 k2 k3 k4; omega)
  obtain ⟨x5, r5, e5, h5, k5⟩ := take_ok r4 b 32#usize c
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  have l5 : x5.val.length = 32 := by rw [h5]; simp; omega
  simp only [e1, e2, e3, e4, e5, bind_tc_ok, uncurry_apply_pair, branch_ok, end_eq]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ x5 (by simp [Slice.length, l5])) fun s hs => ?_
  by_cases c : r5.val = b.val.length
  swap; · simpa [c] using bad (by omega)
  simp only [c, if_true, branch_ok, bind_tc_ok, order_fits]
  rw [k3, k2, k1] at h4
  have hl : (bytes b.val).length = 39 := by simp; omega
  have g6 : ((bytes b.val).getD 6 0).val = x4.val := by rw [h4, number_byte]
  split
  · rw [orderIn, if_pos (.inr (by rw [g6]; scalar_tac))]; exact (spec_ok _).2 rfl
  · generalize ho : (⟨x1, x2, x3, decide (x4 = 1#usize), (Array.repeat 32#usize 0#u8).from_slice s⟩ : Order) = o
    have eb : bodyOf o = bytes b.val := by
      have : (decide (x4 = 1#usize)).toNat = x4.val := by by_cases y : x4 = 1#usize <;> simp [y]; scalar_tac
      rw [← ho, bodyOf]
      dsimp only
      rw [this, Array.from_slice_val _ _ (by rw [hs]; simpa using l5), hs, h1, h2, h3, h4, h5, k4, k3, k2, k1, bytes_take, bytes_drop,
        le_part _ _ (by simp; omega), le_part _ _ (by simp; omega), le_part _ _ (by simp; omega), le_part _ _ (by simp; omega)]
      simp only [← List.take_add, List.drop_zero, Nat.zero_add]
      exact List.take_of_length_le hl.le
    by_cases f : InBounds o
    · rw [← eb, orderIn_body f]; simp [f, Matches]
    · rw [if_neg (by simpa using f), orderIn, if_neg (by rw [g6]; scalar_tac), dif_neg]
      · simp [Matches]
      · rintro ⟨o', f', e⟩
        have := number_part 2
        exact f (bodyOf_inj (small_of f') (by rw [← ho]; exact ⟨h1 ▸ this _, h2 ▸ this _, h3 ▸ this _⟩) (e.trans eb.symm) ▸ f')

theorem orders : Orders := fun W =>
  ⟨order_decode W, fun _ _ h h' => bodyOf_inj (small_of h) (small_of h'), fun o => ⟨order_encode o, by simp [order_fits]⟩⟩

end Refine.FrazilRobust.Proof

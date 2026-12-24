import Refine.Nilas.Statement.Parts
import Refine.Nilas.Proof.Wipe

/-! # Draws: the table sampler of discrete Gaussians -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Finset nilas Rust Result ControlFlow

theorem number_take_drop (x : List U8) (a n : ℕ) (h : a + n ≤ x.length) :
    number (((bytes x).drop a).take n) = ∑ i ∈ range n, (x[a + i]!).val * 256 ^ i := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega)]
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.toList_some, number]
    rw [List.map_append, Nat.ofDigits_append]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_take, List.length_drop, bytes_length]
    rw [show min n (x.length - a) = n by omega]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    simp [bytes, List.getElem_drop, List.getElem_map, List.getElem?_eq_getElem (show a + n < x.length by omega)]
    ring

theorem word128_eq (x : List U8) (a : ℕ) (h : a + 16 ≤ x.length) :
    word128 (bytes x) a = ∑ i ∈ range 16, (x[a + i]!).val * 256 ^ i := number_take_drop x a 16 h

theorem foldl_range'_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (a : M) (s n : ℕ) :
    (List.range' s n).foldl (fun x j => x + f j) a = a + ∑ i ∈ range n, f (s + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range'_concat, List.foldl_concat, ih, sum_range_succ, add_assoc, Nat.one_mul]

@[step] theorem load_spec (x : Slice U8) (a : Usize) (h : a.val + 16 ≤ x.val.length) :
    draw.load x a ⦃ r => r.val = word128 (bytes x.val) a.val ⦄ := by
  unfold draw.load
  refine spec_mono (fold_loop _ (fun v : U128 => v.val) (fun acc i => acc + (x.val[a.val + i]!).val * 256 ^ i)
    (fun i v => v.val < 256 ^ i) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' v _ hi e hv
    unfold draw.load_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < 16 := by simpa using hi
    step*
    have e2 : i2 = x.val[a.val + i.val]! := by rw [i2_post]; simp_lists [i1_post]
    have hb : (x.val[a.val + i.val]!).val < 256 := by rw [← e2]; scalar_tac
    have e3 : i3.val = (x.val[a.val + i.val]!).val := by
      rw [i3_post, UScalar.cast_val_eq, ← e2]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have p : (2 : ℕ) ^ (8 * i.val) = 256 ^ i.val := by rw [pow_mul]; norm_num
    have e5 : i5.val = i3.val * 2 ^ (8 * i.val) := by
      rw [i5_post, i4_post, Nat.shiftLeft_eq, U128.size_eq, Nat.mod_eq_of_lt]
      rw [e3]
      calc (x.val[a.val + i.val]!).val * 2 ^ (8 * i.val) < 256 * 2 ^ (8 * 15) := by
            have : 2 ^ (8 * i.val) ≤ 2 ^ (8 * 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
            nlinarith
        _ ≤ _ := by norm_num
    have hv' : v.val < 2 ^ (8 * i.val) := by rw [p]; exact hv
    have e6 := Rust.Scalar.or_high hv' e5
    rw [p] at e6
    refine ⟨v1, rfl, ?_, ?_⟩
    · rw [v1_post, e6, e3]
    · rw [v1_post, e6, e3, pow_succ]
      nlinarith
  · rintro it it' v e
    unfold draw.load_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h1, -⟩
    rw [h1, word128_eq _ _ h, foldl_range'_sum]
    simp

theorem batch_loop0_spec (x : Slice U8) (fr : Usize) (h : fr.val + 1024 ≤ x.val.length) (u : Std.Array U128 64#usize)
    (s : Std.Array U32 64#usize) :
    draw.batch_loop0 ⟨0#usize, 64#usize⟩ x fr u s ⦃ r => ∀ j < 64,
      (r.1.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) / 2 ∧
      (r.2.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) % 2 ⦄ := by
  unfold draw.batch_loop0
  refine index_loop _ (fun k (y : Std.Array U128 64#usize × Std.Array U32 64#usize) => ∀ j < k,
      (y.1.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) / 2 ∧
      (y.2.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) % 2)
    (fun (r : Std.Array U128 64#usize × Std.Array U32 64#usize) => ∀ j < 64,
      (r.1.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) / 2 ∧
      (r.2.val[j]!).val = word128 (bytes x.val) (fr.val + 16 * j) % 2) 0#usize 64#usize (u, s) (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨u', s'⟩ hi e hI
    simp only [draw.batch_loop0.body, e, bind_tc_ok]
    have hi' : i.val < 64 := by simpa using hi
    step*
    refine ⟨(a1, a), rfl, fun j hj => ?_⟩
    have hv : v.val = word128 (bytes x.val) (fr.val + 16 * i.val) := by rw [v_post, i2_post, i1_post]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have := hI j hj
      simp only at this ⊢
      have hne : i.val ≠ j := by omega
      rw [a1_post, a_post]
      simp_lists at this ⊢
      exact this
    · simp only
      rw [a1_post, a_post]
      simp_lists
      constructor
      · rw [i5_post, Nat.shiftRight_eq_div_pow, hv]
      · rw [i4_post, UScalar.cast_val_eq, i3_post, Rust.Scalar.and_low (k := 1) (by simp), hv]
        have : word128 (bytes x.val) (fr.val + 16 * i.val) % 2 ^ 1 < 2 ^ 32 := by have := Nat.mod_lt (word128 (bytes x.val) (fr.val + 16 * i.val)) (show 0 < 2 ^ 1 by norm_num); omega
        rw [Nat.mod_eq_of_lt (by simpa using this)]; rfl
  · rintro it it' ⟨u', s'⟩ e hI
    simp only [draw.batch_loop0.body, e, bind_tc_ok]
    step*
    exact ⟨_, rfl, hI⟩

theorem repeat_at {T : Type} [Inhabited T] (N : Usize) (x : T) (j : ℕ) (h : j < N.val) : (Array.repeat N x).val[j]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]

theorem thresholds_eq : draw.THRESHOLDS.val.map (·.val) = thresholds := by
  unfold draw.THRESHOLDS; decide +kernel
theorem thresholds_lt : ∀ c ∈ thresholds, c < 2 ^ 127 := by decide +kernel
theorem thresholds_length : thresholds.length = 143 := by decide +kernel
theorem batch_eq : draw.BATCH = 64#usize := by unfold draw.BATCH; rfl
theorem threshold_at (k : ℕ) (hk : k < 143) : (draw.THRESHOLDS.val[k]!).val = thresholds[k]! := by
  have hl : draw.THRESHOLDS.val.length = 143 := draw.THRESHOLDS.property
  rw [← thresholds_eq, getElem!_pos _ k (by omega), getElem!_pos _ k (by rw [List.length_map]; omega), List.getElem_map]

/-- The number of the first k thresholds that lie above u. -/
def above (u k : ℕ) : ℕ := ((thresholds.take k).filter fun c => decide (u < c)).length
theorem above_succ (u k : ℕ) (hk : k < 143) : above u (k + 1) = above u k + if u < thresholds[k]! then 1 else 0 := by
  have h : k < thresholds.length := by rw [thresholds_length]; exact hk
  unfold above
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos thresholds k h, List.filter_append, List.length_append,
    Option.toList_some, List.filter_cons]
  by_cases c : u < thresholds[k] <;> simp [c]
theorem above_le (u k : ℕ) : above u k ≤ k := (List.length_filter_le _ _).trans (List.length_take_le _ _)
theorem base_eq (u : ℕ) : base u = if u % 2 = 1 then -(above (u / 2) 143 : ℤ) else above (u / 2) 143 := by
  unfold base above
  rw [List.take_of_length_le thresholds_length.le]
theorem base_abs (u : ℕ) : (base u).natAbs ≤ 143 := by
  have := above_le (u / 2) 143
  rw [base_eq]; split_ifs <;> omega
theorem word128_lt (x : Common.Bytes) (a : ℕ) : word128 x a < 2 ^ 128 :=
  (number_lt _).trans_le ((Nat.pow_le_pow_right (by norm_num) (List.length_take_le 16 _)).trans (by norm_num))

theorem batch_inner_spec (u : Std.Array U128 64#usize) (s : Std.Array U32 64#usize) (c : U128)
    (hu : ∀ j < 64, (u.val[j]!).val < 2 ^ 127) (hc : c.val < 2 ^ 127) (hs : ∀ j < 64, (s.val[j]!).val < 2 ^ 31) :
    draw.batch_loop1_loop0 ⟨0#usize, 64#usize⟩ u s c ⦃ r => ∀ j < 64,
      (r.val[j]!).val = (s.val[j]!).val + if (u.val[j]!).val < c.val then 1 else 0 ⦄ := by
  unfold draw.batch_loop1_loop0
  refine spec_mono (fill_loop _ (fun j (v : U32) => v.val = (s.val[j]!).val + if (u.val[j]!).val < c.val then 1 else 0)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h j hj => h.1 j (by simp) (by simpa using hj)
  · intro i it it' y _ hi e _ h2
    simp only [draw.batch_loop1_loop0.body, e, bind_tc_ok]
    have hi' : i.val < 64 := by simpa using hi
    step*
    refine ⟨i6, ?_, by rw [a_post]⟩
    have e1 : i1 = s.val[i.val]! := by rw [← h2 i.val (.inr le_rfl), i1_post]; simp_lists
    have e2 : i2 = u.val[i.val]! := by rw [i2_post]; simp_lists
    have e4 : i4.val = if (u.val[i.val]!).val < c.val then 1 else 0 := by
      rw [i4_post, i3_post, ← e2]; exact Rust.Scalar.top_of_sub (k := 127) rfl (e2 ▸ hu _ hi') hc
    have e5 : i5.val = i4.val := by
      rw [i5_post, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; rw [e4]; split_ifs <;> simp
    have := hs _ hi'
    rw [i6_post, core.num.U32.wrapping_add_val_eq, e5, e4, e1, Rust.Scalar.size_eq]
    apply Nat.mod_eq_of_lt
    show _ < 2 ^ 32
    split_ifs <;> omega
  · intro it it' y e
    simp only [draw.batch_loop1_loop0.body, e, bind_tc_ok]
    step*

theorem batch_loop1_spec (u : Std.Array U128 64#usize) (s : Std.Array U32 64#usize)
    (hu : ∀ j < 64, (u.val[j]!).val < 2 ^ 127) (hs : ∀ j < 64, (s.val[j]!).val = 0) :
    draw.batch_loop1 ⟨0#usize, 143#usize⟩ u s ⦃ r => ∀ j < 64, (r.val[j]!).val = above (u.val[j]!).val 143 ⦄ := by
  unfold draw.batch_loop1
  refine index_loop _ (fun k (y : Std.Array U32 64#usize) => ∀ j < 64, (y.val[j]!).val = above (u.val[j]!).val k) _
    0#usize 143#usize s (by simp) (fun j hj => (hs j hj).trans rfl) ?_ ?_
  · intro k it it' y hk e hI
    simp only [draw.batch_loop1.body, e, bind_tc_ok, batch_eq]
    have hk' : k.val < 143 := by simpa using hk
    step as ⟨c, hc⟩
    have ec : c.val = thresholds[k.val]! := by rw [← threshold_at _ hk', hc]; simp_lists
    have lc : c.val < 2 ^ 127 := by
      have h : k.val < thresholds.length := by rw [thresholds_length]; exact hk'
      rw [ec, getElem!_pos thresholds _ h]; exact thresholds_lt _ (List.getElem_mem h)
    have ly : ∀ j < 64, (y.val[j]!).val < 2 ^ 31 := fun j hj => by
      have := above_le (u.val[j]!).val k.val
      rw [hI j hj]; omega
    step with batch_inner_spec u y c hu lc ly as ⟨r, hr⟩
    exact ⟨r, rfl, fun j hj => by rw [hr j hj, hI j hj, above_succ _ _ hk', ec]⟩
  · intro it it' y e hI
    simp only [draw.batch_loop1.body, e, bind_tc_ok]
    step*

theorem batch_loop2_spec (sg s : Std.Array U32 64#usize) (o : Std.Array I32 64#usize)
    (hg : ∀ j < 64, (sg.val[j]!).val < 2) (hs : ∀ j < 64, (s.val[j]!).val ≤ 143) :
    draw.batch_loop2 ⟨0#usize, 64#usize⟩ sg s o ⦃ r => ∀ j < 64,
      (r.val[j]!).val = if (sg.val[j]!).val = 1 then -((s.val[j]!).val : ℤ) else (s.val[j]!).val ⦄ := by
  unfold draw.batch_loop2
  refine spec_mono (fill_loop _ (fun j (v : I32) =>
      v.val = if (sg.val[j]!).val = 1 then -((s.val[j]!).val : ℤ) else (s.val[j]!).val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h j hj => h.1 j (by simp) (by simpa using hj)
  · intro i it it' y _ hi e _ _
    simp only [draw.batch_loop2.body, e, bind_tc_ok]
    have hi' : i.val < 64 := by simpa using hi
    step*
    refine ⟨i6, ?_, by rw [a_post]⟩
    have e1 : i1 = sg.val[i.val]! := by rw [i1_post]; simp_lists
    have e2 : i2 = s.val[i.val]! := by rw [i2_post]; simp_lists
    have e4 : i4 = i1 := by rw [i4_post, i1_post]
    have g := hg _ hi'
    have l := hs _ hi'
    rw [← e1] at g ⊢
    rw [← e2] at l ⊢
    have m : Rust.Scalar.Mask flip (i1.val = 1) := by
      rw [flip_post]; exact Rust.Scalar.mask_of_neg rfl (by split_ifs <;> omega)
    have e3 : i3.val = if i1.val = 1 then 2 ^ 32 - 1 - i2.val else i2.val := by rw [i3_post]; exact m.xor_val i2
    have e5 : i5.val = (i3.val + i1.val) % 2 ^ 32 := by
      rw [i5_post, core.num.U32.wrapping_add_val_eq, e4, Rust.Scalar.size_eq]; rfl
    rw [i6_post, UScalar.hcast_val_eq, Int.bmod_def]
    have n : ((2 ^ IScalarTy.I32.numBits : ℕ) : ℤ) = 4294967296 := rfl
    rw [n]
    split_ifs at e3 ⊢ <;> omega
  · intro it it' y e
    simp only [draw.batch_loop2.body, e, bind_tc_ok]
    step*

@[step] theorem batch_spec (x : Slice U8) (a : Usize) (h : a.val + 1024 ≤ x.val.length) :
    draw.batch x a ⦃ r => ∀ i < 64, (r.val[i]!).val = base (word128 (bytes x.val) (a.val + 16 * i)) ⦄ := by
  unfold draw.batch
  simp only [batch_eq]
  step with batch_loop0_spec x a h as ⟨u, sg, h0⟩
  have hu : ∀ j < 64, (u.val[j]!).val < 2 ^ 127 := fun j hj => by
    have := word128_lt (bytes x.val) (a.val + 16 * j)
    rw [(h0 j hj).1]; omega
  step with batch_loop1_spec u (Array.repeat 64#usize 0#u32) hu (fun j hj => by rw [repeat_at _ _ _ (by simpa using hj)]; rfl) as ⟨s, h1⟩
  step with batch_loop2_spec sg s (Array.repeat 64#usize 0#i32) (fun j hj => by rw [(h0 j hj).2]; omega)
    (fun j hj => by rw [h1 j hj]; exact above_le _ _) as ⟨o, h2⟩
  step*
  intro i hi
  rw [h2 i hi, h1 i hi, (h0 i hi).1, (h0 i hi).2, base_eq]

theorem wrap_small {x : ℤ} (h : x.natAbs < 2 ^ 31) : x.bmod (2 ^ 32) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem product_abs {w d : ℤ} (hw : w.natAbs ≤ 2 ^ 16) (hd : d.natAbs ≤ 143) : (w * d).natAbs ≤ 143 * 2 ^ 16 := by
  rw [Int.natAbs_mul, Nat.mul_comm]; exact Nat.mul_le_mul hd hw

theorem layer_inner_spec (w : I32) (p : Ints) (part : Usize) (d : Std.Array I32 64#usize) (hp : part.val < 4)
    (hw : w.val.natAbs ≤ 2 ^ 16) (hd : ∀ i < 64, (d.val[i]!).val.natAbs ≤ 143)
    (hb : ∀ i < 64, (p.val[64 * part.val + i]!).val.natAbs ≤ 2 ^ 30) :
    draw.add_layer_loop0_loop0 ⟨0#usize, 64#usize⟩ w p part d ⦃ r => ∀ j < 256, (r.val[j]!).val =
      if 64 * part.val ≤ j ∧ j < 64 * part.val + 64 then (p.val[j]!).val + w.val * (d.val[j - 64 * part.val]!).val
      else (p.val[j]!).val ⦄ := by
  unfold draw.add_layer_loop0_loop0
  refine index_loop _ (fun k (y : Ints) => ∀ j < 256, (y.val[j]!).val =
      if 64 * part.val ≤ j ∧ j < 64 * part.val + k then (p.val[j]!).val + w.val * (d.val[j - 64 * part.val]!).val
      else (p.val[j]!).val) _ 0#usize 64#usize p (by simp) (fun j hj => by rw [if_neg (by simp)]) ?_ ?_
  · intro i it it' y hi e hI
    simp only [draw.add_layer_loop0_loop0.body, e, bind_tc_ok, batch_eq]
    have hi' : i.val < 64 := by simpa using hi
    step*
    refine ⟨a, rfl, fun j hj => ?_⟩
    have e2 : i2.val = 64 * part.val + i.val := by omega
    have e8 : i8.val = 64 * part.val + i.val := by omega
    have e3 : i3.val = (p.val[64 * part.val + i.val]!).val := by
      have := hI (64 * part.val + i.val) (by omega)
      rw [if_neg (by omega)] at this
      rw [← this, i3_post, ← e2]; simp_lists
    have e4 : i4 = d.val[i.val]! := by rw [i4_post]; simp_lists
    have b4 := product_abs hw (e4 ▸ hd _ hi')
    have b3 := hb _ hi'
    have e6 : i6.val = i3.val + w.val * i4.val := by
      rw [i6_post, core.num.I32.wrapping_add_val_eq, i5_post, core.num.I32.wrapping_mul_val_eq,
        wrap_small (x := w.val * i4.val) (by omega), wrap_small (by omega)]
    have hl : y.val.length = 256 := y.property
    by_cases c : j = 64 * part.val + i.val
    · have : a.val[j]! = i6 := by rw [a_post, c, ← e8]; simp_lists
      rw [this, if_pos (by omega), e6, e3, e4, c, Nat.add_sub_cancel_left]
    · have : a.val[j]! = y.val[j]! := by rw [a_post]; simp_lists
      rw [this, hI j hj]
      exact if_congr (by omega) rfl rfl
  · intro it it' y e hI
    simp only [draw.add_layer_loop0_loop0.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, hI⟩

@[step] theorem add_layer_spec (x : Slice U8) (a : Usize) (w : I32) (p : Ints) (h : a.val + 4096 ≤ x.val.length)
    (hw : w.val.natAbs ≤ 2 ^ 16) (hb : ∀ j < 256, (p.val[j]!).val.natAbs ≤ 2 ^ 30) :
    draw.add_layer x a w p ⦃ r => ∀ j < 256,
      (r.val[j]!).val = (p.val[j]!).val + w.val * base (word128 (bytes x.val) (a.val + 16 * j)) ⦄ := by
  unfold draw.add_layer
  simp only [batch_eq]
  step as ⟨n, hn⟩
  have hn' : n.val = 4 := by simpa using hn
  unfold draw.add_layer_loop0
  refine index_loop _ (fun k (y : Ints) => ∀ j < 256, (y.val[j]!).val =
      if j < 64 * k then (p.val[j]!).val + w.val * base (word128 (bytes x.val) (a.val + 16 * j)) else (p.val[j]!).val) _
    0#usize n p (by simp) (fun j hj => by rw [if_neg (by simp)]) ?_ ?_
  · intro part it it' y hpart e hI
    simp only [draw.add_layer_loop0.body, e, bind_tc_ok, batch_eq]
    have hp : part.val < 4 := by omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = a.val + 1024 * part.val := by rw [hi2, hi1, hi]
    step with batch_spec x i2 (by omega) as ⟨d, hd⟩
    step with layer_inner_spec w y part d hp hw (fun i hi => by rw [hd i hi]; exact base_abs _)
      (fun i hi => by rw [hI _ (by omega), if_neg (by omega)]; exact hb _ (by omega)) as ⟨r, hr⟩
    step*
    refine ⟨r, rfl, fun j hj => ?_⟩
    rw [hr j hj, hI j hj]
    by_cases c : 64 * part.val ≤ j ∧ j < 64 * part.val + 64
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), hd _ (by omega), e2]
      congr 4; omega
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' y e hI
    simp only [draw.add_layer_loop0.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, fun j hj => by rw [hI j hj, if_pos (by omega)]⟩

theorem used_le (w : Fin 6 → ℤ) : used w ≤ 6 := (List.takeWhile_sublist _).length_le.trans (by simp)
theorem used_eq (w : Std.Array I32 6#usize) (n : ℕ) (hn : n ≤ 6) (h1 : ∀ j < n, (w.val[j]!).val ≠ 0)
    (h2 : n < 6 → (w.val[n]!).val = 0) : used (weights w) = n := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3; have a4 := h1 4; have a5 := h1 5
  simp only [used, weights, List.ofFn_succ, List.ofFn_zero, List.takeWhile_cons, List.takeWhile_nil, Fin.val_zero, Fin.val_succ]
  interval_cases n <;> simp_all

@[step] theorem count_spec (w : Std.Array I32 6#usize) : draw.count w ⦃ r => r.val = used (weights w) ⦄ := by
  unfold draw.count draw.count_loop
  refine loop.spec_decr_nat (fun n : Usize => 6 - n.val) (fun n => n.val ≤ 6 ∧ ∀ j < n.val, (w.val[j]!).val ≠ 0) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro n ⟨h0, h1⟩
  unfold draw.count_loop.body
  split
  · have hn : n.val < 6 := by scalar_tac
    step as ⟨i, hi⟩
    have e : i = w.val[n.val]! := by rw [hi]; simp_lists
    split
    · step as ⟨m, hm⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hm ▸ hj) with c | rfl
      · exact h1 j c
      · rw [← e]; scalar_tac
    · exact .ret (used_eq w _ h0 h1 fun _ => by rw [← e]; scalar_tac).symm
  · exact .ret (used_eq w _ h0 h1 fun _ => by scalar_tac).symm

@[step] theorem length_spec (w : Std.Array I32 6#usize) (n : Usize) (h : 4096 * used (weights w) * n.val ≤ Usize.max) :
    draw.length w n ⦃ r => r.val = 4096 * used (weights w) * n.val ⦄ := by
  unfold draw.length
  have := used_le (weights w)
  have := usize_big
  step as ⟨c, hc⟩
  step as ⟨i, hi⟩
  have k : i.val * n.val ≤ Usize.max := by rw [hi, hc]; exact h
  step as ⟨r, hr⟩
  rw [hr, hi, hc]

@[step] theorem poly_spec (x : Slice U8) (a : Usize) (w : Std.Array I32 6#usize) (hw : ∀ m, (weights w m).natAbs ≤ 2 ^ 16)
    (h : a.val + 4096 * used (weights w) ≤ x.val.length) :
    draw.poly x a w ⦃ p => ∀ k < 256, (p.val[k]!).val = drawn (weights w) (bytes x.val) a.val k ⦄ := by
  unfold draw.poly
  have hu := used_le (weights w)
  step as ⟨c, hc⟩
  unfold draw.poly_loop
  refine index_loop _ (fun n (y : Ints) => ∀ k < 256, (y.val[k]!).val.natAbs ≤ n * (143 * 2 ^ 16) ∧ (y.val[k]!).val =
      ∑ m ∈ range n, weights w ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩ * base (word128 (bytes x.val) (a.val + 4096 * m + 16 * k))) _
    0#usize c _ (by simp) (fun k hk => by rw [repeat_at _ _ _ (by simpa using hk)]; simp) ?_ ?_
  · intro n it it' y hn e hI
    simp only [draw.poly_loop.body, e, bind_tc_ok]
    have hn' : n.val < 6 := by omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = weights w ⟨n.val % 6, Nat.mod_lt _ (by norm_num)⟩ := by
      simp only [weights, Nat.mod_eq_of_lt hn', hi2]; simp_lists
    have b2 : i2.val.natAbs ≤ 2 ^ 16 := e2 ▸ hw _
    step with add_layer_spec x i1 i2 y (by omega) b2 (fun k hk => (hI k hk).1.trans (by omega)) as ⟨r, hr⟩
    refine ⟨r, rfl, fun k hk => ⟨?_, ?_⟩⟩
    · have := product_abs b2 (base_abs (word128 (bytes x.val) (i1.val + 16 * k)))
      have := (hI k hk).1
      rw [hr k hk]; omega
    · rw [hr k hk, (hI k hk).2, sum_range_succ, e2, hi1, hi]
  · intro it it' y e hI
    simp only [draw.poly_loop.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, fun k hk => by rw [(hI k hk).2, hc]; rfl⟩

@[step] theorem vector_spec (x : Slice U8) (a : Usize) (w : Std.Array I32 6#usize) (v : Slice Ints) (n : Usize)
    (hn : n.val ≤ v.val.length) (hw : ∀ m, (weights w m).natAbs ≤ 2 ^ 16)
    (h : a.val + 4096 * used (weights w) * n.val ≤ x.val.length) :
    draw.vector x a w v n ⦃ r => r.val.length = v.val.length ∧
      (∀ i : Fin (n.val * 256), int r.val i = drawnVec n.val (weights w) (bytes x.val) a.val i) ∧
      r.val.drop n.val = v.val.drop n.val ⦄ := by
  unfold draw.vector draw.vector_loop
  have hx : x.val.length ≤ Usize.max := x.property
  refine index_loop _ (fun i (y : Slice Ints) => y.val.length = v.val.length ∧ (∀ j < i, ∀ k < 256,
      ((y.val[j]!).val[k]!).val = drawn (weights w) (bytes x.val) (a.val + 4096 * used (weights w) * j) k) ∧
      y.val.drop n.val = v.val.drop n.val) _ 0#usize n v (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2, h3⟩
    simp only [draw.vector_loop.body, e, bind_tc_ok]
    have k : 4096 * used (weights w) * i.val + 4096 * used (weights w) ≤ 4096 * used (weights w) * n.val := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    step with length_spec w i (by omega) as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with poly_spec x i2 w hw (by omega) as ⟨p, hp⟩
    step as ⟨s, hs⟩
    refine ⟨s, rfl, by rw [hs]; simpa using h1, fun j hj k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · have : s.val[j]! = y.val[j]! := by rw [hs]; simp_lists
        rw [this]; exact h2 j c k hk
      · have : s.val[i.val]! = p := by rw [hs]; simp_lists
        rw [this, hp k hk, hi2, hi1]
    · rw [hs, ← h3, Slice.set_val_eq]; exact List.drop_set_of_lt hi
  · rintro it it' y e ⟨h1, h2, h3⟩
    simp only [draw.vector_loop.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, h1, fun i => h2 _ (Nat.div_lt_of_lt_mul (by have := i.isLt; omega)) _ (Nat.mod_lt _ (by norm_num)), h3⟩

/-- A drawn coefficient is at most 6 · 143 times the bound on the weights. -/
theorem drawn_abs {w : Fin 6 → ℤ} {B : ℕ} (hw : ∀ m, (w m).natAbs ≤ B) (x : Common.Bytes) (a k : ℕ) :
    (drawn w x a k).natAbs ≤ 858 * B := by
  have h : ∀ n, (∑ m ∈ range n, w ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩ * base (word128 x (a + 4096 * m + 16 * k))).natAbs
      ≤ n * (B * 143) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.succ_mul n]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ?_)
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hw _) (base_abs _)
  exact (h _).trans ((Nat.mul_le_mul_right _ (used_le w)).trans (by omega))

theorem draws : Draws :=
  ⟨load_spec, batch_spec, count_spec,
    fun w n h => length_spec w n ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (used_le _))).trans h),
    poly_spec, vector_spec⟩

end Refine.Nilas

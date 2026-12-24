import Refine.RangeKeys.Proof.Pack
/-! # wire.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
variable {O : Oracles}

@[simp] theorem seedBytes_length (v : Vals) : (seedBytes v).length = 3 * v.length := by
  induction v with
  | nil => rfl
  | cons x v ih => simp only [seedBytes, List.flatMap_cons, List.length_append, le_length, List.length_cons] at ih ⊢; omega
theorem seedBytes_append (a b : Vals) : seedBytes (a ++ b) = seedBytes a ++ seedBytes b := by simp [seedBytes]
theorem seedBytes_cut (v : Vals) (j : ℕ) (h : j < v.length) : cut (seedBytes v) (3 * j) 3 = le 3 (v[j]!).val := by
  induction v generalizing j with
  | nil => simp at h
  | cons x v ih =>
    have e : seedBytes (x :: v) = le 3 x.val ++ seedBytes v := by simp [seedBytes]
    cases j with
    | zero => simp [e, cut]
    | succ j =>
      have := ih j (by simpa using h)
      rw [e, cut, show 3 * (j + 1) = (le 3 x.val).length + 3 * j by simp; omega, List.drop_length_add_append]
      simpa [cut] using this
theorem seedsFit_seedBytes (v : Vals) : SeedsFit (seedBytes v) := fun j hj => by
  have h : j < v.length := by simp at hj; omega
  rw [seedBytes_cut v j h, number_le]
  exact (Nat.mod_le _ _).trans_lt (ZMod.val_lt _)
theorem le_three (x : ℕ) : le 3 x = [Fin.ofNat 256 x, Fin.ofNat 256 (x / 2 ^ 8), Fin.ofNat 256 (x / 2 ^ 16)] := by
  simp [le, List.range_succ]
theorem cut_succ {α : Type} [Inhabited α] (l : List α) (a k : ℕ) (h : a + k < l.length) :
    cut l a (k + 1) = cut l a k ++ [l[a + k]!] := by
  rw [cut, List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]; simp [cut, h]
theorem take_set_three {α : Type} (l : List α) (k : ℕ) (a b c : α) (h : k + 3 ≤ l.length) :
    (((l.set k a).set (k + 1) b).set (k + 2) c).take (k + 3) = l.take k ++ [a, b, c] := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_set, List.getElem_append, List.length_take, min_eq_left (show k ≤ l.length by omega)]
  have : i < k + 3 := by simp at h1; omega
  by_cases c : i < k
  · simp [c, show k ≠ i by omega, show k + 1 ≠ i by omega, show k + 2 ≠ i by omega]
  · obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := by omega
    all_goals simp

@[step] theorem seed_bytes_spec (v : Slice U32) (p : Usize) (hv : Red v.val) (h : p.val + 17 ≤ v.val.length) :
    wire.seed_bytes v p ⦃ r => bytes r.val = seedBytes (cut (fq v.val) p.val 17) ⦄ := by
  unfold wire.seed_bytes wire.seed_bytes_loop
  have hS : shape.SEED.val = 17 := by simp [shape.SEED]
  have hv' : v.val.length ≤ Usize.max := v.property
  refine index_loop _ (fun k (s : Std.Array U8 51#usize) => (bytes s.val).take (3 * k) = seedBytes (cut (fq v.val) p.val k))
    _ 0#usize shape.SEED _ (by simp) (by simp [cut, seedBytes]) ?_ ?_
  · intro j it it' s hj hn hs
    rw [hS] at hj
    unfold wire.seed_bytes_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have ex : i1 = v.val[p.val + j.val]! := by simp [i1_post, i_post, show p.val + j.val < v.val.length by omega]
    have e5 : i5 = i1 := by simp [i5_post, i1_post, i4_post, i_post]
    have e11 : i11 = i1 := by simp [i11_post, i1_post, i10_post, i_post]
    rw [cut_succ _ _ _ (by simp; omega), seedBytes_append, ← hs, fq_get, ← ex]
    simp only [seedBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [val_cast (ex ▸ hv.get _), le_three, a_post, out2_post, out1_post]
    simp only [Array.set_val_eq, bytes, List.map_set]
    rw [i14_post, i13_post, i8_post, i7_post, i2_post, Nat.mul_succ, take_set_three _ _ _ _ _ (by simp; omega), i3_post, i9_post,
      i15_post, byte_cast8, byte_cast8, byte_cast8, i6_post, i12_post, e5, e11, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
  · intro it it' s hn hs
    unfold wire.seed_bytes_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨s, rfl, ?_⟩
    rwa [hS, List.take_of_length_le (by simp)] at hs

@[local step] theorem seed_len : shape.SEED_LEN ⦃ r => r.val = 51 ⦄ := by
  unfold shape.SEED_LEN
  simp only [shape.SEED]
  step*

@[step] theorem seed_at_spec (x : Slice U8) (a : Usize) (h : a.val + 51 ≤ x.val.length) :
    wire.seed_at x a ⦃ r => bytes r.val = cut (bytes x.val) a.val 51 ⦄ := by
  unfold wire.seed_at
  step*
  · simp only [Slice.length, s_post] at *; simp; omega
  have hl : s1.val.length = 51 := by scalar_tac
  have hv : (to_slice_mut_back s2).val = s1.val := by
    subst_vars; exact Array.from_slice_val _ _ (by simpa using hl)
  rw [hv, s1_post, slice_eq_cut, bytes_cut, i1_post, i_post, Nat.add_sub_cancel_left]

theorem number_three (x : List U8) (k : ℕ) (h : k + 3 ≤ x.length) :
    number (cut (bytes x) k 3) = (x[k]!).val + 256 * (x[k + 1]!).val + 65536 * (x[k + 2]!).val := by
  rw [cut_succ _ _ 2 (by simp; omega), cut_succ _ _ 1 (by simp; omega), cut_succ _ _ 0 (by simp; omega)]
  simp only [cut, List.take_zero, List.nil_append, List.cons_append, number_cons, bytes_get, byte_val, Nat.add_zero]
  simp [number]; ring

@[step] theorem seeds_fit_spec (x : Slice U8) : wire.seeds_fit x ⦃ r => r = true ↔ SeedsFit (bytes x.val) ⦄ := by
  unfold wire.seeds_fit wire.seeds_fit_loop
  step as ⟨n, hn0⟩
  have hn' : n.val = x.val.length / 3 := by simpa using hn0
  have hx : x.val.length ≤ Usize.max := x.property
  have hQ := Refine.Mldsa.Q_val
  refine index_loop _ (fun k (g : Bool) => g = true ↔ ∀ j < k, number (cut (bytes x.val) (3 * j) 3) < q)
    _ 0#usize n true (by simp) (by simp) ?_ ?_
  · intro j it it' g hj hn hs
    have e := number_three x.val (3 * j.val) (by omega)
    rw [getElem!_pos x.val _ (by omega), getElem!_pos x.val _ (by omega), getElem!_pos x.val _ (by omega)] at e
    unfold wire.seeds_fit_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step*
  · intro it it' g hn hs
    unfold wire.seeds_fit_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨g, rfl, by rw [hs, SeedsFit, bytes_length, hn']⟩

theorem or_zero {ty : UScalarTy} (x y : UScalar ty) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]
theorem xor_zero {ty : UScalarTy} (x y : UScalar ty) : (x ^^^ y).val = 0 ↔ x = y := by
  rw [UScalar.val_xor, Nat.xor_eq_zero_iff]
  exact ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩

@[step] theorem equal_spec [X : Ext] (hX : Runs X O) (a b : Slice U8) :
    wire.equal a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ := by
  unfold wire.equal wire.equal_loop
  dsimp only
  split
  · have : a.val.length ≠ b.val.length := by scalar_tac
    exact (WP.spec_ok _).2 (by simp only [bytes_inj, Bool.false_eq_true, false_iff]; exact fun e => this (e ▸ rfl))
  have hl : a.val.length = b.val.length := by scalar_tac
  let I (k : ℕ) (d : U8) : Prop := d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!
  apply spec_bind (index_loop _ I (I a.val.length) 0#usize a.len 0#u8 (by simp) (by simp [I]) ?_ ?_)
  · intro d hd
    show WP.spec (X.ext_open _) _
    rw [hX.opens]
    refine (WP.spec_ok _).2 ?_
    rw [decide_eq_true_iff, bytes_inj]
    exact ⟨fun e => list_ext! hl (hd.1 (e ▸ rfl)), fun e => UScalar.eq_of_val_eq (hd.2 fun j _ => e ▸ rfl)⟩
  · intro k it it' d h1 hn hs
    have hk : k.val < a.val.length := by simpa using h1
    unfold wire.equal_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I] at hs ⊢
    rw [or_zero, xor_zero, hs, Nat.forall_lt_succ_right, hu, hv, getElem!_pos a.val _ hk, getElem!_pos b.val _ (hl ▸ hk)]
  · intro it it' s hn hs
    unfold wire.equal_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem zero_spec (a : Slice U8) : wire.zero a ⦃ r => r = true ↔ bytes a.val = zeros a.val.length ⦄ := by
  unfold wire.zero wire.zero_loop
  let I (k : ℕ) (d : U8) : Prop := d.val = 0 ↔ ∀ j < k, (a.val[j]!).val = 0
  apply spec_bind (index_loop _ I (I a.val.length) 0#usize a.len 0#u8 (by simp) (by simp [I]) ?_ ?_)
  · intro d hd
    refine (WP.spec_ok _).2 ?_
    rw [decide_eq_true_iff]
    refine ⟨fun e => list_ext! (by simp [zeros]) fun j hj => ?_, fun e => UScalar.eq_of_val_eq (hd.2 fun j hj => ?_)⟩
    · have hj' : j < a.val.length := by simpa using hj
      rw [bytes_get]
      exact Fin.ext (by simpa [zeros, hj'] using hd.1 (e ▸ rfl) j hj')
    · rw [← byte_val, ← bytes_get, e]; simp [zeros, hj]
  · intro k it it' d h1 hn hs
    have hk : k.val < a.val.length := by simpa using h1
    unfold wire.zero_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    simp only [lift, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I] at hs ⊢
    rw [or_zero, hs, Nat.forall_lt_succ_right, hu, getElem!_pos a.val _ hk]
  · intro it it' s hn hs
    unfold wire.zero_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem index_spec (x : Slice U8) : wire.index x ⦃ r => match r with
      | .Ok v => index (bytes x.val) = .ok v.val ∧ 4 ≤ x.val.length ∧ v.val < 2 ^ 32
      | .Err k => index (bytes x.val) = .error k ⦄ := by
  unfold wire.index
  dsimp only
  split
  · have : x.val.length < 4 := by scalar_tac
    exact (WP.spec_ok _).2 (by simp [index, this])
  have h : 4 ≤ x.val.length := by scalar_tac
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  simp only [lift, bind_tc_ok]
  have e : ∀ y : U32, (UScalar.cast .Usize y).val = y.val := fun y => by simp
  refine (WP.spec_ok _).2 ⟨?_, h, by rw [e]; exact UScalar.hBounds _⟩
  rw [index, if_neg (by simpa using h), e, u32_from_le, ← bytes_take]
  congr 3
  apply List.ext_getElem (by simp [h])
  intro i _ b
  have : i < 4 := by simpa using b
  interval_cases i <;> simp [*]

end Refine.RangeKeys

import Refine.GlazeLasting.Statement.Trees
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Trees.Base
/-! # Words of a block, their choice and their sums in pieces -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Finset

section
variable {α : Type} [Inhabited α] {N : Usize}
theorem arr_at (v : Std.Array α N) (i : Usize) (h : i.val < N.val) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h)); rw [e, hx, getElem!_pos]
theorem arr_up (v : Std.Array α N) (i : Usize) (x) (h : i.val < N.val) : v.update i x = ok (v.set i x) := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Array.update_spec v i x (by simpa using h)); rw [e, hx]
theorem arr_mut (v : Std.Array α N) (i : Usize) (h : i.val < N.val) : v.index_mut_usize i = ok (v.val[i.val]!, v.set i) := by
  obtain ⟨⟨x, b⟩, e, hx, hb⟩ := spec_imp_exists (Array.index_mut_usize_spec v i (by simpa using h)); rw [e, hx, hb, getElem!_pos]
theorem sl_at (v : Slice α) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec v i h); rw [e, hx, getElem!_pos]
theorem sl_up (v : Slice α) (i : Usize) (x) (h : i.val < v.val.length) : v.update i x = ok (v.set i x) := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.update_spec v i x h); rw [e, hx]
theorem sl_mut (v : Slice α) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val]!, v.set i) := by
  obtain ⟨⟨x, b⟩, e, hx, hb⟩ := spec_imp_exists (Slice.index_mut_usize_spec v i h); rw [e, hx, hb, getElem!_pos]
theorem get_set (s : List α) (i j : ℕ) (x : α) (h : i < s.length) : (s.set i x)[j]! = if j = i then x else s[j]! := by
  split
  · subst j; simp [h]
  · next c => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
end

abbrev W4 := Std.Array U64 4#usize
/-- The word in lane l of row k. -/
def cell (s : List W4) (k l : ℕ) : ℕ := (s[k]!.val[l]!).val
theorem cell_lt (s k l) : cell s k l < 2 ^ 64 := (s[k]!.val[l]!).hBounds
theorem cell_set (s : List W4) (k : ℕ) (l : Usize) (z : U64) (hk : k < s.length) (hl : l.val < 4) (k' l') :
    cell (s.set k (s[k]!.set l z)) k' l' = if k' = k ∧ l' = l.val then z.val else cell s k' l' := by
  unfold cell
  rw [get_set _ _ _ _ hk]
  split
  · subst k'; rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hl)]; split <;> simp [*]
  · simp [*]
theorem size64 : UScalar.size .U64 = 2 ^ 64 := size_eq
theorem not_val (x : U64) : (~~~x).val = 2 ^ 64 - 1 - x.val := by
  show (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]; rfl

/-- Piece k of 32 bits. -/
def piece (y k : ℕ) : ℕ := y / 2 ^ (32 * k) % 2 ^ 32
def three (v : List W4) (l : ℕ) : ℕ := cell v 0 l + 2 ^ 64 * cell v 1 l + 2 ^ 128 * cell v 2 l

theorem over_mask (a b c s t z m : U64) (hc : c.val < 16) (hs : s.val = (~~~a).val >>> 14) (hz : z.val = 0)
    (ht : t.val = ((core.num.U64.wrapping_sub ((~~~b ||| c ^^^ 15#u64) ||| s) 1#u64 &&& ~~~((~~~b ||| c ^^^ 15#u64) ||| s)) &&&
      core.num.U64.wrapping_sub (~~~a &&& 16383#u64) zq.FOLD).val >>> 63) (hm : m.val = (2 ^ 64 - (t ^^^ z).val) % 2 ^ 64) :
    Mask m (Q ≤ a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val) := by
  generalize hh : (~~~b ||| c ^^^ 15#u64) ||| s = h at ht
  have ha := a.hBounds; have hb := b.hBounds; have hb' := h.hBounds
  simp only [UScalarTy.U64_numBits_eq] at ha hb hb'
  have h0 : h.val = 0 ↔ b.val = 2 ^ 64 - 1 ∧ c.val = 15 ∧ 2 ^ 64 - 1 - a.val < 2 ^ 14 := by
    rw [← hh, UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, UScalar.val_xor, Nat.xor_eq_zero_iff, not_val, hs, not_val,
      Nat.shiftRight_eq_div_pow]
    have : (15#u64).val = 15 := rfl
    omega
  have lo : (~~~a &&& 16383#u64).val = (2 ^ 64 - 1 - a.val) % 2 ^ 14 := by rw [and_low (k := 14) (by rfl), not_val]
  rw [shr_top (UScalar.hBounds _), UScalar.val_and, UScalar.val_and, Nat.testBit_and, Nat.testBit_and, top_bit (UScalar.hBounds _),
    top_bit (UScalar.hBounds _), top_bit (UScalar.hBounds _), core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_sub_val_eq, not_val, lo, size64,
    fold_val, show (1#u64).val = 1 from rfl] at ht
  have e : (t ^^^ z).val = t.val := by rw [UScalar.val_xor, hz, Nat.xor_zero]
  refine Mask.of_val ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rw [hm, e, ht, Q_eq, UScalarTy.U64_numBits_eq]
  split_ifs <;> omega

theorem pick {m : U64} {c : Prop} [Decidable c] (h : Mask m c) (x y : U64) : (x ^^^ (m &&& (x ^^^ y))).val = if c then y.val else x.val := by
  rw [UScalar.val_xor, h.and_left]; split
  · rw [UScalar.val_xor, Nat.xor_xor_cancel_left]
  · simp

theorem pieces_loop (sums : Slice W4) (l : Usize) (hl : l.val < 4) (pc : Std.Array U64 5#usize) (w : U64) (h : sums.val.length = 10) :
    trees.add_loop0_loop0 ⟨0#usize, 5#usize⟩ sums l pc w ⦃ r => r.val.length = 10 ∧ (∀ k l', l' ≠ l.val → cell r.val k l' = cell sums.val k l') ∧ ∀ k < 5,
      cell r.val k l.val = (cell sums.val k l.val + pc.val[k]!.val) % 2 ^ 64 ∧
      cell r.val (5 + k) l.val = (cell sums.val (5 + k) l.val + pc.val[k]!.val * w.val % 2 ^ 64) % 2 ^ 64 ⦄ := by
  unfold trees.add_loop0_loop0
  refine index_loop _ (fun j (r : Slice W4) => r.val.length = 10 ∧ (∀ k l', l' ≠ l.val → cell r.val k l' = cell sums.val k l') ∧ ∀ k < 5,
      (k < j → cell r.val k l.val = (cell sums.val k l.val + pc.val[k]!.val) % 2 ^ 64 ∧
        cell r.val (5 + k) l.val = (cell sums.val (5 + k) l.val + pc.val[k]!.val * w.val % 2 ^ 64) % 2 ^ 64) ∧
      (j ≤ k → cell r.val k l.val = cell sums.val k l.val ∧ cell r.val (5 + k) l.val = cell sums.val (5 + k) l.val))
    _ _ _ _ (by simp) ⟨h, fun _ _ _ => rfl, fun k _ => by simp⟩ ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2, h3⟩
    have hk : k.val < 5 := hk
    obtain ⟨k5, e5, h5⟩ := spec_imp_exists (Usize.add_spec (x := 5#usize) (y := k) (by scalar_tac))
    have h5 : k5.val = 5 + k.val := h5
    simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.add_loop0_loop0.body, e, uncurry_apply_pair, e5, bind_tc_ok, arr_at, arr_up, sl_at, sl_mut, lift]
    have key (A B : U64) (k' l') : cell ((s.set k (s.val[k.val]!.set l A)).set k5 ((s.set k (s.val[k.val]!.set l A)).val[k5.val]!.set l B)).val k' l' =
        if k' = 5 + k.val ∧ l' = l.val then B.val else if k' = k.val ∧ l' = l.val then A.val else cell s.val k' l' := by
      simp only [Slice.set_val_eq]
      rw [cell_set _ _ _ _ (by simp; omega) hl, cell_set _ _ _ _ (by omega) hl, h5]
    have c (A : U64) : (s.set k (s.val[k.val]!.set l A)).val[k5.val]!.val[l.val]!.val = cell s.val (5 + k.val) l.val := by
      have := cell_set s.val k.val l A (by omega) hl k5.val l.val
      rw [if_neg (by omega), h5] at this
      rw [Slice.set_val_eq, h5]; exact this
    obtain ⟨o1, o2⟩ := (h3 _ hk).2 le_rfl
    refine (spec_ok _).2 ⟨_, rfl, by simp [h1], fun k' l' n => by rw [key, if_neg (by omega), if_neg (by omega), h2 _ _ n], fun k' hk' => ⟨fun p => ?_, fun p => ?_⟩⟩
    · rw [key, key]
      by_cases q : k' = k.val
      · subst q
        rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq,
          core.num.U64.wrapping_mul_val_eq, size64, c, o2, ← o1]
        exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact (h3 _ hk').1 (by omega)
    · rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (h3 _ hk').2 (by omega)
  · rintro it it' s e ⟨h1, h2, h3⟩
    simp only [trees.add_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun k hk => (h3 k hk).1 hk⟩

/-- The word, or the spare where the word is Q or more. -/
def chosen (v s : List W4) (l : ℕ) : ℕ := if three v l < Q then three v l else three s l
theorem pieces_of {a b c : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 16) : let y := a + 2 ^ 64 * b + 2 ^ 128 * c
    piece y 0 = a % 2 ^ 32 ∧ piece y 1 = a / 2 ^ 32 ∧ piece y 2 = b % 2 ^ 32 ∧ piece y 3 = b / 2 ^ 32 ∧ piece y 4 = c % 16 := by
  simp only [piece, Nat.reduceMul, pow_zero, Nat.div_one]
  omega
theorem add_spec (sums : Slice W4) (v spare : Std.Array W4 3#usize) (x : W4) (zero : U64) (hz : zero.val = 0) (h : sums.val.length = 10)
    (hv : ∀ l < 4, cell v.val 2 l < 16) (hs : ∀ l < 4, cell spare.val 2 l < 16) :
    trees.add sums v spare x zero ⦃ r => r.val.length = 10 ∧ ∀ l < 4, ∀ k < 5,
      cell r.val k l = (cell sums.val k l + piece (chosen v.val spare.val l) k) % 2 ^ 64 ∧
      cell r.val (5 + k) l = (cell sums.val (5 + k) l + piece (chosen v.val spare.val l) k * (x.val[l]!.val % 2 ^ 16)) % 2 ^ 64 ⦄ := by
  unfold trees.add
  step as ⟨s1, back, e1, l1, hb⟩
  have e1 : s1.val = sums.val := by rw [e1]; simp [List.slice, ← h]
  refine spec_bind (Pₘ := fun (r : Slice W4) => r.val.length = 10 ∧ ∀ l < 4, ∀ k < 5,
      cell r.val k l = (cell sums.val k l + piece (chosen v.val spare.val l) k) % 2 ^ 64 ∧
      cell r.val (5 + k) l = (cell sums.val (5 + k) l + piece (chosen v.val spare.val l) k * (x.val[l]!.val % 2 ^ 16)) % 2 ^ 64) ?_ ?_
  · unfold trees.add_loop0
    refine index_loop _ (fun j (r : Slice W4) => r.val.length = 10 ∧ ∀ l < 4, ∀ k < 5,
      (l < j → cell r.val k l = (cell sums.val k l + piece (chosen v.val spare.val l) k) % 2 ^ 64 ∧
        cell r.val (5 + k) l = (cell sums.val (5 + k) l + piece (chosen v.val spare.val l) k * (x.val[l]!.val % 2 ^ 16)) % 2 ^ 64) ∧
      (j ≤ l → cell r.val k l = cell sums.val k l ∧ cell r.val (5 + k) l = cell sums.val (5 + k) l)) _ _ _ _ (by simp) ⟨by rw [e1, h], fun l _ k _ => by simp [e1]⟩ ?_ ?_
    · rintro l it it' s hl e ⟨h1, h2⟩
      have hl : l.val < 4 := hl
      simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.add_loop0.body, e, uncurry_apply_pair, bind_tc_ok, arr_at, lift]
      step as ⟨i7, h7, _⟩
      step as ⟨i15, h15, _⟩
      step as ⟨m, hm⟩
      have M := over_mask _ _ _ _ _ _ _ (hv _ hl) h7 hz h15 hm
      step as ⟨i33, h33, _⟩
      step as ⟨i35, h35, _⟩
      step with pieces_loop s l hl _ _ h1 as ⟨r, r1, r2, r3⟩
      refine ⟨_, rfl, r1, fun l' hl' k hk => ?_⟩
      by_cases c : l' = l.val
      · subst c
        refine ⟨fun _ => ?_, fun _ => by omega⟩
        obtain ⟨o1, o2⟩ := (h2 _ hl k hk).2 le_rfl
        rw [(r3 k hk).1, (r3 k hk).2, o1, o2, and_low (k := 16) (by rfl)]
        have pa := pick M v.val[0]!.val[l.val]! spare.val[0]!.val[l.val]!
        have pb := pick M v.val[1]!.val[l.val]! spare.val[1]!.val[l.val]!
        have pc := pick M v.val[2]!.val[l.val]! spare.val[2]!.val[l.val]!
        clear r3
        rw [Array.make_val]
        generalize v.val[0]!.val[l.val]! ^^^ _ = A at *
        generalize v.val[1]!.val[l.val]! ^^^ _ = B at *
        generalize v.val[2]!.val[l.val]! ^^^ (m &&& _) = C at *
        have hc : C.val < 16 := by rw [pc]; split; exacts [hs _ hl, hv _ hl]
        have y : chosen v.val spare.val l.val = A.val + 2 ^ 64 * B.val + 2 ^ 128 * C.val := by
          rw [pa, pb, pc, chosen, three, three]; unfold cell; split <;> split <;> first | rfl | omega
        obtain ⟨p0, p1, p2, p3, p4⟩ := pieces_of A.hBounds B.hBounds hc
        have e : [A &&& 4294967295#u64, i33, B &&& 4294967295#u64, i35, C &&& 15#u64][k]!.val =
            piece (A.val + 2 ^ 64 * B.val + 2 ^ 128 * C.val) k := by
          have a0 := and_low (x := A) (m := 4294967295#u64) (k := 32) rfl
          have b0 := and_low (x := B) (m := 4294967295#u64) (k := 32) rfl
          have c0 := and_low (x := C) (m := 15#u64) (k := 4) rfl
          rw [Nat.shiftRight_eq_div_pow] at h33 h35
          interval_cases k
          exacts [a0.trans p0.symm, h33.trans p1.symm, b0.trans p2.symm, h35.trans p3.symm, c0.trans p4.symm]
        rw [e, y]
        refine ⟨rfl, ?_⟩
        have u : piece (A.val + 2 ^ 64 * B.val + 2 ^ 128 * C.val) k < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
        have w : x.val[l.val]!.val % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
        rw [Nat.mod_eq_of_lt ((Nat.mul_lt_mul'' u w).trans (by norm_num : 2 ^ 32 * 2 ^ 16 < 2 ^ 64))]
      · rw [r2 _ _ c, r2 _ _ c]
        exact ⟨fun p => (h2 _ hl' k hk).1 (by omega), fun p => (h2 _ hl' k hk).2 (by omega)⟩
    · rintro it it' s e ⟨h1, h2⟩
      simp only [trees.add_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun l hl k hk => (h2 l hl k hk).1 hl⟩
  · rintro r ⟨r1, r2⟩
    have : (back r).val = r.val := by rw [hb]; simp [List.setSlice!, h, r1]
    simpa only [spec_ok, this] using ⟨r1, r2⟩

theorem value_spec (block : Std.Array W4 25#usize) (j : Usize) (hj : j.val < 8) : trees.value block j ⦃ r => ∀ l < 4,
    cell r.val 0 l = cell block.val (2 * j.val) l ∧ cell r.val 1 l = cell block.val (2 * j.val + 1) l ∧
      cell r.val 2 l = cell block.val 16 l / 2 ^ (4 * j.val) % 16 ⦄ := by
  unfold trees.value trees.value_loop
  refine spec_bind (fill_loop _ (fun l v => v.val = cell block.val 16 l / 2 ^ (4 * j.val) % 16) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro l it it' x _ hl e _ _
    have hl : l.val < 4 := hl
    simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.value_loop.body, e, uncurry_apply_pair, bind_tc_ok, arr_at, arr_up, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2, _⟩
    exact ⟨_, by rw [and_low (k := 4) rfl, h2, h1, Nat.shiftRight_eq_div_pow]; rfl, rfl⟩
  · intro it it' x e
    simp [trees.value_loop.body, e]
  · rintro top ⟨h, -⟩
    step as ⟨i, hi⟩
    rw [arr_at _ _ (by scalar_tac), bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [arr_at _ _ (by scalar_tac), bind_tc_ok, spec_ok, hi, h2, h1]
    exact fun l hl => ⟨rfl, rfl, h l (by simp) hl⟩

theorem joined_spec [Arith.Laws] (s : Slice W4) (h : s.val.length = 5) (t : ℕ → ℕ) (ht : ∀ k < 5, ∑ l ∈ range 4, cell s.val k l = t k)
    (hb : ∀ k < 5, t k < 2 ^ 55) (h4 : t 4 < 2 ^ 31) : trees.joined s ⦃ z => IsZ z (∑ k ∈ range 5, 2 ^ (32 * k) * t k : ℕ) ⦄ := by
  unfold trees.joined
  refine spec_bind (Pₘ := fun (a : Std.Array U64 5#usize) => ∀ k < 5, a.val[k]!.val = t k) ?_ fun a ha => ?_
  · unfold trees.joined_loop0
    refine index_loop _ (fun j (a : Std.Array U64 5#usize) => ∀ k < 5, a.val[k]!.val = if k < j then t k else 0) _ _ _ _ (by simp)
      (fun k hk => by interval_cases k <;> rfl) ?_ ?_
    · rintro k it it' a hk e h1
      have hk : k.val < 5 := hk
      simp only [trees.joined_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
      refine spec_bind (Pₘ := fun (b : Std.Array U64 5#usize) => ∀ k' < 5, b.val[k']!.val = if k' < k.val + 1 then t k' else 0) ?_
        fun b hb => (spec_ok _).2 ⟨_, rfl, hb⟩
      unfold trees.joined_loop0_loop0
      refine index_loop _ (fun j (b : Std.Array U64 5#usize) => ∀ k' < 5, b.val[k']!.val =
        if k' = k.val then ∑ l ∈ range j, cell s.val k.val l else a.val[k']!.val) _ _ _ _ (by simp) (fun k' hk' => ?_) ?_ ?_
      · split
        · subst k'; simpa using h1 _ hk
        · rfl
      · rintro l it it' b hl e h2
        have hl : l.val < 4 := hl
        simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.joined_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok, arr_at, arr_up, sl_at, lift]
        refine (spec_ok _).2 ⟨_, rfl, fun k' hk' => ?_⟩
        rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
        split
        · have : ∑ l ∈ range (l.val + 1), cell s.val k.val l ≤ t k.val := ht _ hk ▸ sum_le_sum_of_subset (range_subset_range.2 hl)
          have := hb _ hk
          rw [core.num.U64.wrapping_add_val_eq, h2 _ hk, if_pos rfl, size64, sum_range_succ] at *
          exact Nat.mod_eq_of_lt (by unfold cell at *; omega)
        · rw [h2 _ hk', if_neg ‹_›]
      · rintro it it' b e h2
        simp only [trees.joined_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, fun k' hk' => ?_⟩
        rw [h2 _ hk']; split
        · subst k'; rw [if_pos (by omega)]; exact ht _ hk
        · rw [h1 _ hk']; exact if_congr (by omega) rfl rfl
    · rintro it it' a e h1
      simp only [trees.joined_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun k hk => by simpa [hk] using h1 k hk⟩
  · simp (disch := decide) only [arr_at, bind_tc_ok, lift]
    have a0 := ha 0 (by omega); have a1 := ha 1 (by omega); have a2 := ha 2 (by omega); have a3 := ha 3 (by omega); have a4 := ha 4 (by omega)
    have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have s128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    have s128' : UScalar.size .U128 = 2 ^ 128 := size_eq
    have s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    have up (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
    step as ⟨i4, h4', _⟩
    step as ⟨i8, h8, _⟩
    step as ⟨i11, h11, _⟩
    step as ⟨i14, h14, _⟩
    simp only [Nat.shiftLeft_eq, up, s128, s64, and_low (m := 4294967295#u64) (k := 32) rfl, core.num.U64.wrapping_add_val_eq, size64] at h4' h8 h11 h14
    generalize hlow : core.num.U128.wrapping_add (core.num.U128.wrapping_add _ i4) i8 = low
    have vlow : low.val = t 0 + 2 ^ 32 * t 1 + 2 ^ 64 * t 2 := by
      rw [← hlow, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_add_val_eq, up, s128', h4', h8]
      simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, a0, a1, a2,
        show (32#i32).toNat = 32 from rfl, show (64#i32).toNat = 64 from rfl]
      omega
    have ov := core.num.U128.overflowing_add_eq low i14
    generalize core.num.U128.overflowing_add low i14 = z at ov
    obtain ⟨low1, carry⟩ := z
    step as ⟨i15, h15, _⟩
    step as ⟨r, hr⟩
    refine hr.congr (congrArg Nat.cast ?_)
    have c : (UScalar.cast_fromBool .U64 carry).val = if carry then 1 else 0 := by cases carry <;> rfl
    have mx : UScalar.max .U128 = 2 ^ 128 - 1 := by rw [UScalar.max]; rfl
    simp only [core.num.U64.wrapping_add_val_eq, size64, c, h15, Nat.shiftRight_eq_div_pow, sum_range_succ, range_zero, sum_empty,
      show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl, a3, a4, show (32#i32).toNat = 32 from rfl, show (96#i32).toNat = 96 from rfl, mx, s128'] at *
    clear hr c
    split at ov <;> obtain ⟨o1, rfl⟩ := ov <;> simp only [if_true, Bool.false_eq_true, if_false] <;> omega
end Refine.GlazeLasting.Trees

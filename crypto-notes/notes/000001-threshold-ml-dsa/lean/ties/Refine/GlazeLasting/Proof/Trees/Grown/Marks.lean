import Refine.GlazeLasting.Proof.Trees.Grown.Small
/-! # The marks of a level, and their turn into the order of the leaves -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64)

theorem mark_loop (four : lanes.Sponges 4#usize) (out : alloc.vec.Vec U64) (l y : Usize) (hl : l.val < 4) (hy : 8 * y.val + 8 ≤ out.val.length) :
    trees.Level.marks_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ four out l y ⦃ r => r.1 = four ∧ r.2.val.length = out.val.length ∧
      eight r.2.val y.val = ws 8 (fun w => (four.state.val[w]!.val[l.val]!).val) ∧ ∀ z, z ≠ y.val → eight r.2.val z = eight out.val z ⦄ := by
  unfold trees.Level.marks_loop0_loop0_loop0
  have mx : out.val.length ≤ Usize.max := out.property
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => o.val.length = out.val.length ∧ ∀ k, o.val[k]! =
    if 8 * y.val ≤ k ∧ k < 8 * y.val + j then four.state.val[k - 8 * y.val]!.val[l.val]! else out.val[k]!) _ _ _ _ (by simp)
    ⟨rfl, fun k => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro w it it' o hw e ⟨h1, h2⟩
    have hw : w.val < 8 := hw
    simp only [trees.Level.marks_loop0_loop0_loop0.body, e, bind_tc_ok, sec_mut]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simpa [hb] using h1, fun k => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst k; rw [if_pos (by omega), show i2.val - 8 * y.val = w.val by omega, getElem!_pos four.state.val _ (by simp; omega), ← ha, hx, getElem!_pos]
    · rw [h2]; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [trees.Level.marks_loop0_loop0_loop0.body, e, bind_tc_ok]
    have e8 : (8#usize).val = 8 := rfl
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1, ws_congr fun w hw => ?_, fun z hz => ws_congr fun w hw => ?_⟩
    · rw [h2, if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [h2, if_neg (by omega)]

theorem marks_spec [S : Sponges.Laws] (w : Words64) {lv sz c l I X} (h : LevelAt lv sz c l I X) (four : lanes.Sponges 4#usize) {n N} (hn : IsNames n N)
    (hc : c < 256) (h2 : 2 ≤ l) (hl : l ≤ 11) (hs : 2 ^ l ≤ sz) (hI : ∀ p < 2 ^ l, I p < 2 ^ 48) : trees.Level.marks lv four n ⦃ r =>
      r.1.val.length = 8 * 2 ^ l ∧ ∀ p < 2 ^ l, eight r.1.val (rev l p) = mark N l c (I p) (X p) ⦄ := by
  unfold trees.Level.marks
  obtain ⟨w1, w2, w3⟩ := big64 w
  have e1 := h.level; have e2 := h.tree; have hi := h.high
  step with shl_spec w 1#usize lv.level (by simp) (by omega) as ⟨m, hm⟩
  step with shl_spec w 8#usize lv.level (by simp) (by omega) as ⟨i, hi⟩
  step as ⟨z, hz, lz⟩
  rw [one_mul, e1] at hm
  rw [e1] at hi
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ l = 4 * t := ⟨2 ^ (l - 2), by rw [show l = 2 + (l - 2) by omega, pow_add]; simp⟩
  simp only [sec_new, bind_tc_ok]
  unfold trees.Level.marks_loop0
  refine loop.spec_decr_nat (fun q => m.val - q.2.2.val) (fun (q : lanes.Sponges 4#usize × alloc.vec.Vec U64 × Usize) => q.2.2.val % 4 = 0 ∧ q.2.2.val ≤ m.val ∧
    q.2.1.val.length = 8 * 2 ^ l ∧ ∀ p < q.2.2.val, eight q.2.1.val (rev l p) = mark N l c (I p) (X p)) _ _ _ ?_ ⟨rfl, by simp, by simp [hz, hi], by simp⟩
  rintro ⟨f, o, p⟩ ⟨p1, p2, p3, p4⟩
  dsimp only at p1 p2 p3 p4
  simp only [trees.Level.marks_loop0.body]
  split
  · next lt =>
    have lt : p.val < m.val := lt
    step with start_spec h.toRoom f hn.2.1 p (by omega) (by omega) (by omega) as ⟨x, f1, hf⟩
    refine spec_bind (Pₘ := fun (r : lanes.Sponges 4#usize × alloc.vec.Vec U64) => r.2.val.length = 8 * 2 ^ l ∧
      ∀ q < p.val + 4, eight r.2.val (rev l q) = mark N l c (I q) (X q)) ?_ ?_
    · unfold trees.Level.marks_loop0_loop0
      refine index_loop _ (fun j (r : lanes.Sponges 4#usize × alloc.vec.Vec U64) => r.1 = f1 ∧ r.2.val.length = 8 * 2 ^ l ∧
        ∀ q < p.val + j, eight r.2.val (rev l q) = mark N l c (I q) (X q)) _ _ _ _ (by simp) ⟨rfl, p3, by simpa using p4⟩ ?_ ?_
      · rintro k it it' ⟨g, u⟩ hk e ⟨g1, g2, g3⟩
        obtain rfl : f1 = g := g1.symm
        have hk : k.val < 4 := by simpa using hk
        dsimp only at g2 g3
        simp only [trees.Level.marks_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨i1, q1⟩
        rw [if_pos (by scalar_tac)]
        step as ⟨i2, q2⟩
        step with reversed_spec w i2 lv.level (by omega) (by rw [e1]; omega) as ⟨y, hy⟩
        rw [e1, q2] at hy
        have := rev_lt l (p.val + k.val)
        step with mark_loop f1 u k y hk (by rw [show u.val.length = 8 * 2 ^ l from g2]; omega) as ⟨f2, u', m1, m2, m3, m4⟩
        refine ⟨_, rfl, m1, by dsimp only; omega, fun q hq => ?_⟩
        by_cases x : q = p.val + k.val
        · subst x
          obtain ⟨a1, a2⟩ := h.holds (p.val + k.val) (by omega)
          have b := (hf k.val hk).2 (by rw [a1]; exact hI _ (by omega))
          rw [a1, a2, e1, e2] at b
          rw [← hy, m3, ws_congr fun w hw => S.words b (by omega)]
          simpa [mark] using ws_read 8 _
        · rw [m4 _ fun y' => x (ix_inj (fun _ => Nat.zero_le 1) (l := l) (by omega) (by omega) (y'.trans hy))]
          exact g3 q (by omega)
      · rintro it it' ⟨g, u⟩ e ⟨-, g2, g3⟩
        simp only [trees.Level.marks_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, g2, by simpa using g3⟩
    · rintro ⟨g, u⟩ ⟨g2, g3⟩
      have l4 := sponge_lanes_val
      step as ⟨p', hp⟩
      exact ⟨by omega, by omega, g2, by rw [hp, l4]; exact g3, by omega⟩
  · next ge =>
    have ge : m.val ≤ p.val := by scalar_tac
    exact (spec_ok _).2 ⟨p3, fun q hq => p4 q (by omega)⟩

theorem swap_loop {m : U64} {c : Prop} [Decidable c] (hm : Mask m c) (a : Usize) (lo hi : Slice U64) (h1 : lo.val.length = a.val) (h2 : hi.val.length = a.val) :
    trees.turn_loop0_loop0_loop0 ⟨0#usize, a⟩ m lo hi ⦃ r => r.1.val = (if c then hi.val else lo.val) ∧ r.2.val = if c then lo.val else hi.val ⦄ := by
  unfold trees.turn_loop0_loop0_loop0
  refine index_loop _ (fun j (r : Slice U64 × Slice U64) => r.1.val.length = a.val ∧ r.2.val.length = a.val ∧ ∀ k,
    r.1.val[k]! = (if c ∧ k < j then hi.val[k]! else lo.val[k]!) ∧ r.2.val[k]! = if c ∧ k < j then lo.val[k]! else hi.val[k]!) _ _ _ _ (by simp)
    ⟨h1, h2, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [trees.turn_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x0, a0⟩
    step as ⟨y0, b0⟩
    step as ⟨x1, a1⟩
    step as ⟨x', hx⟩
    step as ⟨y1, b1⟩
    step as ⟨y', hy⟩
    rw [← getElem!_pos x.val k.val (by omega)] at a0 a1
    rw [← getElem!_pos y.val k.val (by omega)] at b0 b1
    subst a0 a1 b0 b1
    refine ⟨_, rfl, by simpa [hx] using g1, by simpa [hy] using g2, fun j => ?_⟩
    simp only [hx, hy, Slice.set_val_eq]
    rw [get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega), hm.swap_left, hm.swap_right]
    obtain ⟨a1, a2⟩ := g3 k.val
    rw [if_neg (by omega)] at a1 a2
    split
    · subst j; simp [a1, a2]
    · rw [(g3 j).1, (g3 j).2]; exact ⟨if_congr (and_congr_right fun _ => by omega) rfl rfl, if_congr (and_congr_right fun _ => by omega) rfl rfl⟩
  · rintro it it' ⟨x, y⟩ e ⟨g1, g2, g3⟩
    simp only [trees.turn_loop0_loop0_loop0.body, e, bind_tc_ok]
    dsimp only at g1 g2 g3
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> apply List.ext_getElem (by split <;> dsimp only <;> omega) <;> intro k k1 k2 <;> dsimp only at k1
    · have := (g3 k).1
      rw [getElem!_pos _ k k1, getElem!_pos hi.val _ (by omega), getElem!_pos lo.val _ (by omega)] at this
      rw [this]; by_cases c <;> simp [*, show k < a.val by omega]
    · have := (g3 k).2
      rw [getElem!_pos _ k k1, getElem!_pos hi.val _ (by omega), getElem!_pos lo.val _ (by omega)] at this
      rw [this]; by_cases c <;> simp [*, show k < a.val by omega]

theorem take_at {α : Type} [Inhabited α] (l : List α) {n k} (h : k < n) : (l.take n)[k]! = l[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem stage_loop (w : Words64) {m : U64} {c : Prop} [Decidable c] (hm : Mask m c) (A n : Usize) (a : ℕ) (hA : A.val = 2 ^ a) (s : Slice U64)
    (hs : s.val.length = 2 * A.val * n.val) (hb : s.val.length ≤ 2 ^ 20) (hn : 0 < n.val) : trees.turn_loop0_loop0 ⟨0#usize, n⟩ s m A ⦃ r =>
      r.val.length = s.val.length ∧ ∀ j < s.val.length, r.val[j]! = s.val[if c then j ^^^ A.val else j]! ⦄ := by
  unfold trees.turn_loop0_loop0
  obtain ⟨w1, w2, w3⟩ := big64 w
  have hA0 : 2 * A.val ≤ 2 ^ 20 := by nlinarith
  refine index_loop _ (fun B (r : Slice U64) => r.val.length = s.val.length ∧ ∀ j, r.val[j]! = s.val[if c ∧ j < 2 * A.val * B then j ^^^ A.val else j]!) _ _ _ _
    (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro B it it' r hB e ⟨g1, g2⟩
    have b : 2 * A.val * B.val + 2 * A.val ≤ s.val.length := by rw [hs]; nlinarith
    have nb : n.val ≤ 2 ^ 20 := by have : 0 < A.val := by rw [hA]; positivity
                                   nlinarith
    simp only [trees.turn_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e0] at e1; rw [e2, e3, Nat.mul_succ] at e4
    step as ⟨t, back, t1, t2, t3⟩
    refine spec_bind (core.slice.Slice.split_at_mut.spec t A (by omega)) ?_
    rintro ⟨⟨lo, hi⟩, back2⟩ ⟨l1, l2, l3, l4, l5⟩
    dsimp only at l1 l2 l3 l4 l5
    step with swap_loop hm A lo hi l1 (by simp only [Slice.length] at *; omega) as ⟨lo', hi', s1, s2⟩
    have k1 : lo'.length = A.val := by simp only [Slice.length] at *; rw [s1]; split <;> omega
    have k2 : hi'.length = t.length - A.val := by simp only [Slice.length] at *; rw [s2]; split <;> omega
    obtain ⟨v1, -⟩ := l5 lo' hi' k1 k2
    simp only [Slice.length] at *
    refine ⟨_, rfl, by simpa [t3] using g1, fun j => ?_⟩
    rw [t3, Slice.setSlice!_val, v1]
    have lo_at (k) (hk : k < A.val) : lo.val[k]! = s.val[i1.val + k]! := by
      rw [l3, take_at _ hk, t1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, g2, if_neg (by omega)]
    have hi_at (k) (hk : k < A.val) : hi.val[k]! = s.val[i1.val + A.val + k]! := by
      rw [l4, List.getElem!_drop, t1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, g2, if_neg (by omega), add_assoc]
    by_cases c1 : j < i1.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, g2]; congr 1; exact if_congr (and_congr_right fun _ => by rw [Nat.mul_succ]; omega) rfl rfl
    by_cases c2 : i4.val ≤ j
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), g2]; congr 1; exact if_congr (and_congr_right fun _ => by rw [Nat.mul_succ]; omega) rfl rfl
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp; omega, by omega⟩]
    have x (k) (hk : k < A.val) : (i1.val + k) ^^^ A.val = i1.val + A.val + k := by rw [e1, hA]; exact block_xor a _ k (hA ▸ hk)
    by_cases c3 : j - i1.val < A.val
    · rw [List.getElem!_append_left _ _ _ (by omega), s1]
      by_cases c
      · rw [if_pos ‹_›, if_pos ⟨‹_›, by rw [Nat.mul_succ]; omega⟩, hi_at _ c3, ← x _ c3]; congr 2; omega
      · rw [if_neg ‹_›, if_neg (by simp [*]), lo_at _ c3]; congr 1; omega
    · rw [List.getElem!_append_right _ _ _ (by omega), s2, k1]
      by_cases c
      · rw [if_pos ‹_›, if_pos ⟨‹_›, by rw [Nat.mul_succ]; omega⟩, lo_at _ (by omega),
          show j = (i1.val + (j - i1.val - A.val)) ^^^ A.val by rw [x _ (by omega)]; omega, Nat.xor_xor_cancel_right, x _ (by omega)]
        congr 1; omega
      · rw [if_neg ‹_›, if_neg (by simp [*]), hi_at _ (by omega)]; congr 1; omega
  · rintro it it' r e ⟨g1, g2⟩
    simp only [trees.turn_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => by rw [g2]; congr 1; exact if_congr (and_iff_left (by omega)) rfl rfl⟩

theorem turn_spec (w : Words64) (s : Slice U64) (b : Usize) (hb : b.val ≤ 11) (hs : s.val.length = 8 * 2 ^ b.val) (d : U64) (hd : d.val < 2 ^ b.val) :
    trees.turn s b d ⦃ r => r.val.length = s.val.length ∧ ∀ y < 2 ^ b.val, eight r.val y = eight s.val (y ^^^ d.val) ⦄ := by
  unfold trees.turn trees.turn_loop0
  obtain ⟨w1, w2, w3⟩ := big64 w
  have pw : 2 ^ b.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hb
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = s.val.length ∧ ∀ j < s.val.length, r.val[j]! = s.val[j ^^^ 8 * (d.val % 2 ^ i)]!) _ _ _ _
    (by simp) ⟨rfl, by simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    simp only [trees.turn_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1, _⟩
    step as ⟨m, hm⟩
    have a : (i1 &&& 1#u64).val = d.val / 2 ^ i.val % 2 := by rw [and_low (k := 1) rfl, e1, Nat.shiftRight_eq_div_pow, pow_one]
    have M : Mask m (d.val / 2 ^ i.val % 2 = 1) := Mask.of_val (by rw [hm, a, UScalarTy.U64_numBits_eq]; split <;> omega)
    step as ⟨m', hm'⟩
    subst hm'
    step with shl_spec w 8#usize i (by simp) (by omega) as ⟨A, hA⟩
    have hA : A.val = 2 ^ (i.val + 3) := by rw [hA, pow_add]; ring
    have eb : 8 * 2 ^ b.val = 2 * A.val * 2 ^ (b.val - 1 - i.val) := by
      rw [hA, show b.val = (b.val - 1 - i.val) + i.val + 1 by omega, show b.val - 1 - i.val + i.val + 1 - 1 - i.val = b.val - 1 - i.val by omega]; ring
    have pos : 0 < 2 ^ (b.val - 1 - i.val) := by positivity
    have A0 : 0 < A.val := by rw [hA]; positivity
    have A1 : 2 * A.val ≤ 2 ^ 14 := by nlinarith
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have e6 : i6.val = 2 ^ (b.val - 1 - i.val) := by
      rw [e6, e5, Slice.len_val, Slice.length, g1, hs, eb, Nat.mul_div_cancel_left _ (by omega)]
    step with stage_loop w M A i6 _ hA r (by rw [g1, hs, e6, eb]) (by omega) (by omega) as ⟨r', r1, r2⟩
    refine ⟨_, rfl, r1.trans g1, fun j hj => ?_⟩
    have lt : d.val % 2 ^ i.val < 2 ^ i.val := Nat.mod_lt _ (by positivity)
    rw [r2 j (by omega), Nat.mod_pow_succ]
    split
    · next c =>
      have : j ^^^ A.val < 2 ^ (b.val + 3) := Nat.xor_lt_two_pow (by rw [pow_add]; omega) (by rw [hA]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [g2 _ (by rw [pow_add] at this; omega), c, Nat.xor_assoc, Nat.xor_comm A.val]
      have := block_xor (i.val + 3) 0 (8 * (d.val % 2 ^ i.val)) (by rw [pow_add]; omega)
      simp only [mul_zero, zero_add, ← hA] at this
      rw [this, hA, pow_add]; congr 2; ring
    · rw [g2 _ hj, show d.val / 2 ^ i.val % 2 = 0 by omega]; rfl
  · rintro it it' r e ⟨g1, g2⟩
    simp only [trees.turn_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, fun y hy => ws_congr fun k hk => ?_⟩
    rw [g2 _ (by omega), Nat.mod_eq_of_lt hd, eight_xor _ _ _ hk]
end Refine.GlazeLasting.Trees

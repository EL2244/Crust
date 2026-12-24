import Refine.MoulinLines.Proof.Table
/-! # The products of slots and windows -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open paley
theorem meet_column (slots : Slice U64) (len u m : Usize) (column : alloc.vec.Vec U64) {g c : ℕ → Fp}
    (hs : Fps slots.val (len.val * m.val) g) (hu : u.val < len.val) (hc : Fps column.val m.val c) :
    Paley.meet_loop0_loop0 ⟨0#usize, m⟩ slots len column u ⦃ r => Fps (held r) m.val fun s => g (len.val * s + u.val) ⦄ := by
  have all := hs.1
  unfold Paley.meet_loop0_loop0
  refine Circ.span_loop _ (fun k (x : alloc.vec.Vec U64) => Fps x.val m.val fun s =>
    if s < k then g (len.val * s + u.val) else c s) _ _ _ _ (by simp) (hc.congr fun _ _ => by simp) ?_ ?_
  · intro s it it' x _ hi e hx
    have lx := hx.1
    have le : len.val * (s.val + 1) ≤ len.val * m.val := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at le
    unfold Paley.meet_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index, Std.uncurry_apply_pair]
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    have fa : Fp1 a (g (len.val * s.val + u.val)) := by rw [ha, ← h0, ← h1]; exact hs.get _
    step as ⟨old, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hx.set s.val fa).congr fun j _ => ?_
    by_cases d : j = s.val
    · rw [if_pos d, if_pos (by omega), d]
    · rw [if_neg d]; simp only [show j < s.val + 1 ↔ j < s.val by omega]
  · intro it it' x e hx
    unfold Paley.meet_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hx.congr fun s hs => if_pos hs⟩

theorem meet_write (U : Paley) (v : alloc.vec.Vec U64) (slots : Slice U64) (len u top : Usize) (column : alloc.vec.Vec U64)
    {k : ℕ} {w g c : ℕ → Fp} (hv : Fps v.val k w) (hs : Fps slots.val (len.val * U.pieces.val) g)
    (hc : Fps column.val U.pieces.val c) (hu : u.val < len.val) (low : U.pieces.val ≤ top.val + 1)
    (high : top.val + U.pieces.val ≤ k) (cap : U.pieces.val < 2 ^ 32) :
    Paley.meet_loop0_loop1 U ⟨0#usize, U.pieces⟩ v slots len column u top ⦃ r => Fps r.val (len.val * U.pieces.val) fun i =>
      if i % len.val = u.val then ∑ s ∈ range U.pieces.val, w (top.val - i / len.val + s) * c s else g i ⦄ := by
  have lv := hv.1
  unfold Paley.meet_loop0_loop1
  refine Circ.span_loop _ (fun k (x : Slice U64) => Fps x.val (len.val * U.pieces.val) fun i =>
    if i % len.val = u.val ∧ i / len.val < k then ∑ s ∈ range U.pieces.val, w (top.val - i / len.val + s) * c s else g i)
    _ _ _ _ (by simp) (hs.congr fun _ _ => by simp) ?_ ?_
  · intro t it it' x _ ht e hx
    have lx := hx.1
    have le : len.val * (t.val + 1) ≤ len.val * U.pieces.val := Nat.mul_le_mul_left _ ht
    rw [mul_add, mul_one] at le
    unfold Paley.meet_loop0_loop1.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨y, hy⟩
    have fy : Fps y.val U.pieces.val fun s => w (top.val - t.val + s) := by
      have := fps_slice hv (a := i.val) (b := i2.val) (by omega)
      rwa [← hy, show i2.val - i.val = U.pieces.val by omega, h0] at this
    step with dot_spec y column.deref fy (by simpa using hc) cap as ⟨a, ha⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, Slice.set_val_eq]
    refine (hx.set i4.val ha).congr fun j _ => ?_
    have split := Nat.div_add_mod j len.val
    by_cases d : j = i4.val
    · have q : j / len.val = t.val ∧ j % len.val = u.val := by
        rw [d, h4, h3, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]
        exact ⟨rfl, rfl⟩
      rw [if_pos d, if_pos (by omega), q.1]
    · have q : j % len.val = u.val → j / len.val ≠ t.val := fun a b => d (by rw [a, b] at split; omega)
      rw [if_neg d]
      simp only [show (j % len.val = u.val ∧ j / len.val < t.val + 1) ↔ (j % len.val = u.val ∧ j / len.val < t.val) by omega]
  · intro it it' x e hx
    unfold Paley.meet_loop0_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hx.congr fun i hi => ?_⟩
    simp only [Nat.div_lt_of_lt_mul hi, and_true]

theorem meet_spec (h64 : Words64) {U : Paley} {H n : ℕ} (h : Made U H n) (slots : Slice U64) {f : ℕ → Fp}
    (hs : Fps slots.val (2 ^ (n + 1) * piecesOf H n) f) : Paley.meet U slots ⦃ r => Fps r.val (2 ^ (n + 1) * piecesOf H n) fun i =>
      ∑ s ∈ range (piecesOf H n),
        windowAt H n (piecesOf H n - 1 - i / 2 ^ (n + 1) + s) (i % 2 ^ (n + 1)) * f (2 ^ (n + 1) * s + i % 2 ^ (n + 1)) ⦄ := by
  have four := h.four
  have most := h.cap
  have pos : 0 < 2 ^ n := by positivity
  have one : 1 ≤ piecesOf H n := (Nat.le_div_iff_mul_le pos).2 (by omega)
  have cap : piecesOf H n < 2 ^ 31 := by
    refine (Nat.div_lt_iff_lt_mul pos).2 ?_
    omega
  have hw := h.windows
  have lw := hw.1
  unfold Paley.meet Paley.meet_loop0
  step with length_spec h.tabled as ⟨len, hl⟩
  step with zeros_spec U.pieces as ⟨v, hv⟩
  simp only [secret_new, bind_tc_ok]
  rw [← h.pieces] at one cap
  rw [← h.pieces, ← hl] at hs hw lw ⊢
  refine Circ.span_loop _ (fun k (x : Slice U64 × alloc.vec.Vec U64) => (∃ c, Fps x.2.val U.pieces.val c) ∧
    Fps x.1.val (len.val * U.pieces.val) fun i => if i % len.val < k then ∑ s ∈ range U.pieces.val,
      windowAt H n (U.pieces.val - 1 - i / len.val + s) (i % len.val) * f (len.val * s + i % len.val) else f i)
    _ _ _ _ (by simp) ⟨⟨_, hv⟩, hs.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro u it it' ⟨x, column⟩ _ hu e ⟨⟨c, hc⟩, hx⟩
    dsimp only at hc hx ⊢
    have le : (2 * U.pieces.val - 1) * (u.val + 1) ≤ len.val * (2 * U.pieces.val - 1) :=
      mul_comm len.val _ ▸ Nat.mul_le_mul_left _ hu
    rw [mul_add, mul_one] at le
    unfold Paley.meet_loop0.body
    simp only [e, bind_tc_ok]
    step with meet_column x len u U.pieces column hx hu hc as ⟨col, hcol⟩
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    rw [h0] at h1
    have p2 : i1.val * u.val = (2 * U.pieces.val - 1) * u.val := by rw [h1]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨top, h4⟩
    step with meet_write U U.windows x len u top col hw hx hcol hu (by omega) (by omega) (by omega) as ⟨z, hz⟩
    refine ⟨_, rfl, ⟨_, hcol⟩, hz.congr fun j hj => ?_⟩
    by_cases d : j % len.val = u.val
    · rw [if_pos d, if_pos (by omega), d]
      refine sum_congr rfl fun s hs => ?_
      have ht := Nat.div_lt_of_lt_mul hj
      generalize j / len.val = t at ht
      have lt : U.pieces.val - 1 - t + s < 2 * U.pieces.val - 1 := by have := mem_range.1 hs; omega
      rw [show top.val - t + s = (2 * U.pieces.val - 1) * u.val + (U.pieces.val - 1 - t + s) by omega,
        Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hu, if_neg (lt_irrefl _)]
    · rw [if_neg d]; simp only [show j % len.val < u.val + 1 ↔ j % len.val < u.val by omega]
  · rintro it it' ⟨x, column⟩ e ⟨-, hx⟩
    unfold Paley.meet_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hx.congr fun i _ => if_pos (Nat.mod_lt _ (by rw [hl]; positivity))⟩
end Refine.MoulinLines

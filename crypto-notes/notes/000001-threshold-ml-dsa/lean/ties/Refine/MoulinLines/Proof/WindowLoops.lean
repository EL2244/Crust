import Refine.MoulinLines.Proof.Forward
/-! # The loops that fill the tables of the mixer -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open paley
/-- The first inner loop writes one window of the character. -/
theorem window_fill (len piece prime lift e : Usize) (table : alloc.vec.Vec I8) (window : alloc.vec.Vec U64) {f : ℕ → Fp}
    (hc : ints table.val = (List.range prime.val).map fun a : ℕ => jacobiSym a prime.val) (hp : 0 < prime.val)
    (hw : Fps window.val len.val f) (hl : len.val ≤ lift.val + 1) (fits : lift.val + e.val * piece.val ≤ Usize.max) :
    Paley.with_piece_loop0_loop0 ⟨0#usize, len⟩ piece prime table lift window e ⦃ r =>
      Fps r.val len.val fun u => chi prime.val (lift.val + e.val * piece.val - u) ⦄ := by
  have tl : table.val.length = prime.val := by simpa [ints] using congrArg List.length hc
  unfold Paley.with_piece_loop0_loop0
  refine Circ.span_loop _ (fun k (s : alloc.vec.Vec U64) => Fps s.val len.val fun u =>
    if u < k then chi prime.val (lift.val + e.val * piece.val - u) else f u) _ _ _ _ (by simp) (hw.congr fun _ _ => by simp) ?_ ?_
  · intro u it it' s _ hu next hs
    have sl := hs.1
    unfold Paley.with_piece_loop0_loop0.body
    simp only [next, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have lt : i3.val < table.val.length := by rw [hi3, tl]; exact Nat.mod_lt _ hp
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨old, put, hold, hput⟩
    refine ⟨_, rfl, ?_⟩
    rw [hput, alloc.vec.Vec.set_val_eq]
    refine (hs.set u.val hz).congr fun j _ => ?_
    by_cases c : j = u.val
    · have at3 := List.getElem_of_eq hc (i := i3.val) (by simpa [ints] using lt)
      simp only [ints, List.getElem_map, List.getElem_range] at at3
      have yx : y.val = x.val := by rw [hy]; scalar_tac
      rw [if_pos c, if_pos (by omega), c, chi, yx, hx, at3, hi3, Int.natCast_mod, ← jacobiSym.mod_left,
        show (i2.val : ℤ) = lift.val + e.val * piece.val - u.val by rw [← Int.natCast_mul]; omega]
    · rw [if_neg c]; simp only [show j < u.val + 1 ↔ j < u.val by omega]
  · intro it it' s next hs
    unfold Paley.with_piece_loop0_loop0.body
    simp only [next, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos hj⟩

/-- The second inner loop scales the window and stores its slot u at place count * u + e. -/
theorem window_store (len count e : Usize) (scale : U64) (windows window : alloc.vec.Vec U64) {a : Fp} {f g : ℕ → Fp}
    (ha : Fp1 scale a) (hg : Fps windows.val (len.val * count.val) g) (hf : Fps window.val len.val f) (he : e.val < count.val) :
    Paley.with_piece_loop0_loop1 ⟨0#usize, len⟩ count scale windows window e ⦃ r =>
      Fps r.val (len.val * count.val) fun i => if i % count.val = e.val then a * f (i / count.val) else g i ⦄ := by
  have fl := hf.1
  unfold Paley.with_piece_loop0_loop1
  refine Circ.span_loop _ (fun k (s : alloc.vec.Vec U64) => Fps s.val (len.val * count.val) fun i =>
    if i % count.val = e.val ∧ i / count.val < k then a * f (i / count.val) else g i) _ _ _ _
    (by simp) (hg.congr fun _ _ => by simp) ?_ ?_
  · intro u it it' s _ hu next hs
    have sl := hs.1
    have cap : s.val.length ≤ Usize.max := s.property
    have le : count.val * u.val + count.val ≤ len.val * count.val := by
      rw [← Nat.mul_succ, mul_comm]; exact Nat.mul_le_mul_right _ hu
    unfold Paley.with_piece_loop0_loop1.body
    simp only [next, bind_tc_ok]
    step as ⟨x, hx⟩
    step with Circ.mul_spec _ _ _ _ ha (hx ▸ hf.get _) as ⟨y, hy⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨old, put, hold, hput⟩
    refine ⟨_, rfl, ?_⟩
    rw [hput, alloc.vec.Vec.set_val_eq]
    refine (hs.set i1.val hy).congr fun j _ => ?_
    have d : i1.val / count.val = u.val := by rw [hi1, hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, add_zero]
    have m : i1.val % count.val = e.val := by rw [hi1, hi, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    by_cases c : j = i1.val
    · rw [if_pos c, c, d, if_pos ⟨m, by omega⟩]
    · rw [if_neg c]
      refine if_congr (and_congr_right fun h => ⟨by omega, fun h' => lt_of_le_of_ne (by omega) fun z => c ?_⟩) rfl rfl
      rw [← Nat.div_add_mod j count.val, z, h, hi1, hi]
  · intro it it' s next hs
    unfold Paley.with_piece_loop0_loop1.body
    simp only [next, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_congr (and_iff_left ?_) rfl rfl⟩
    exact Nat.div_lt_of_lt_mul (mul_comm len.val _ ▸ hj)

/-- The outer loop fills all windows. -/
theorem windows_spec (piece prime count lift : Usize) (t : transform.Transform) (table : alloc.vec.Vec I8) (scale : U64)
    (windows window : alloc.vec.Vec U64) {n : ℕ} {a : Fp} {f g : ℕ → Fp} (ht : Tabled t (n + 1)) (hn : piece.val = 2 ^ n)
    (hc : ints table.val = (List.range prime.val).map fun a : ℕ => jacobiSym a prime.val) (hp : 0 < prime.val) (ha : Fp1 scale a)
    (hg : Fps windows.val (2 ^ (n + 1) * count.val) g) (hf : Fps window.val (2 ^ (n + 1)) f) (hl : 2 ^ (n + 1) ≤ lift.val + 1)
    (fits : lift.val + count.val * piece.val ≤ Usize.max) :
    Paley.with_piece_loop0 ⟨0#usize, count⟩ piece prime t table count scale lift windows window ⦃ r =>
      Fps r.val (2 ^ (n + 1) * count.val) fun i => a *
        spread (n + 1) (fun u => chi prime.val (lift.val + (i % count.val : ℕ) * piece.val - u)) (i / count.val) ⦄ := by
  unfold Paley.with_piece_loop0
  refine Circ.span_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64) => (∃ f, Fps s.2.val (2 ^ (n + 1)) f) ∧
    Fps s.1.val (2 ^ (n + 1) * count.val) fun i => if i % count.val < k then a *
      spread (n + 1) (fun u => chi prime.val (lift.val + (i % count.val : ℕ) * piece.val - u)) (i / count.val) else g i) _ _ _ _
    (by simp) ⟨⟨f, hf⟩, hg.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro e it it' ⟨s, w⟩ _ he next ⟨⟨f, hw⟩, hs⟩
    have cap : w.val.length ≤ Usize.max := w.property
    have wl := hw.1
    have le : e.val * piece.val ≤ count.val * piece.val := Nat.mul_le_mul_right _ he.le
    dsimp only at hw hs wl
    unfold Paley.with_piece_loop0.body
    simp only [next, bind_tc_ok]
    step as ⟨len, hlen⟩
    have hlen : len.val = 2 ^ (n + 1) := by rw [hlen, hn, pow_succ']
    step with window_fill len piece prime lift e table w hc hp (hlen ▸ hw) (by omega) (by omega) as ⟨w1, hw1⟩
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with forward_spec ht _ (hlen ▸ hw1) as ⟨w2, hw2⟩
    step as ⟨len', hlen'⟩
    have hlen' : len'.val = 2 ^ (n + 1) := by rw [hlen', hn, pow_succ']
    step with window_store len' count e scale s ⟨w2⟩ ha (hlen'.symm ▸ hs) (hlen'.symm ▸ hw2) he as ⟨s', hs'⟩
    refine ⟨_, rfl, ⟨_, hw2⟩, (hlen' ▸ hs').congr fun i _ => ?_⟩
    by_cases c : i % count.val = e.val
    · rw [if_pos c, if_pos (by omega), c]
    · rw [if_neg c]; simp only [show i % count.val < e.val + 1 ↔ i % count.val < e.val by omega]
  · rintro it it' ⟨s, w⟩ next ⟨-, hs⟩
    unfold Paley.with_piece_loop0.body
    simp only [next, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos (Nat.mod_lt _ ?_)⟩
    exact Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
end Refine.MoulinLines

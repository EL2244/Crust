import Refine.Aggregate.Proof.Regroup.Mask
open aggregate_verify.table aggregate_verify.table.regroup
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

attribute [local irreducible] sSum

@[step] theorem whole_spec (r : terms.Run) (b : U32) (hb : b.val ≤ 4) :
    whole r b ⦃ x => x = true → r.sr.val = 1 ∧ r.sc.val = 1 ∧ 2 ^ b.val ∣ r.r0.val ∧ 2 ^ b.val ∣ r.c0.val ∧
      2 ^ b.val ∣ r.len.val ⦄ := by
  unfold whole
  step as ⟨i, hi⟩
  have h1 : i.val = 2 ^ b.val := by rw [hi]; interval_cases b.val <;> simp [U64.size, U64.numBits]
  have : 0 < i.val := h1 ▸ Nat.two_pow_pos _
  step as ⟨low, hl⟩
  have key : ∀ x y : U64, y.val = (x &&& low).val → y = 0#u64 → 2 ^ b.val ∣ x.val := by
    intro x y e1 e2
    rw [e2, UScalar.val_and, hl, h1, Nat.and_two_pow_sub_one_eq_mod] at e1
    exact Nat.dvd_of_mod_eq_zero e1.symm
  step*

@[step] theorem same_spec {N : Usize} (x y : Std.Array U64 N) (w : Usize) (h : w.val ≤ N.val) :
    same x y w ⦃ b => b = true → ∀ j < w.val, g x j = g y j ⦄ := by
  have main : same_loop x y w 0#usize ⦃ i => ∀ j < i.val, g x j = g y j ⦄ := by
    unfold same_loop
    refine loop.spec_decr_nat (fun i => w.val - i.val) (fun i => ∀ j < i.val, g x j = g y j) _ _ _ ?_ (by simp)
    intro i hi
    simp only [same_loop.body]
    step*
    refine ⟨fun j hj => ?_, by scalar_tac⟩
    by_cases e : j = i.val
    · subst e; simp_all
    · exact hi j (by omega)
  unfold same
  step with main as ⟨i, hi⟩
  intro e
  simp only [decide_eq_true_eq] at e
  exact e ▸ hi

@[step] theorem stretch_spec {N : Usize} (keys : Slice (Std.Array U64 N)) (a w : Usize) (h : w.val ≤ N.val)
    (ha : a.val < keys.val.length) :
    stretch keys a w ⦃ e => a.val < e.val ∧ e.val ≤ keys.val.length ∧
      ∀ i ∈ Ico a.val e.val, ∀ j < w.val, g keys.val[i]! j = g keys.val[a.val]! j ⦄ := by
  unfold stretch stretch_loop
  step as ⟨e0, he⟩
  refine loop.spec_decr_nat (fun i => keys.val.length - i.val) (fun e => a.val < e.val ∧ e.val ≤ keys.val.length ∧
      ∀ i ∈ Ico a.val e.val, ∀ j < w.val, g keys.val[i]! j = g keys.val[a.val]! j) _ _ _ ?_ ?_
  · rintro e ⟨q1, q2, q3⟩
    simp only [stretch_loop.body]
    step*
    refine ⟨by omega, by scalar_tac, fun i hi j hj => ?_, by scalar_tac⟩
    by_cases e1 : i = e.val
    · subst e1; rw [← a1_post, ← a_post]; exact (b_post ‹_› j hj).symm
    · exact q3 i (by simp only [mem_Ico] at hi ⊢; omega) j hj
  · refine ⟨by omega, by omega, fun i hi j _ => ?_⟩
    obtain rfl : i = a.val := by simp only [mem_Ico] at hi; omega
    rfl

def RunOk (r0 sr c0 sc len : ℕ) : Prop := r0 + sr * (len - 1) < 2 ^ 32 ∧ c0 + sc * (len - 1) < 2 ^ 32
noncomputable def cSum (n : ℕ) (f : ℕ → ℕ → ℕ → V) (l : List (Std.Array U64 3#usize)) : V :=
  (l.map fun k => cw n (f (g k 0) (g k 1)) (g k 2)).sum
theorem cSum_push (n f l k) : cSum n f (l ++ [k]) = cSum n f l + cw n (f (g k 0) (g k 1)) (g k 2) := by simp [cSum]
attribute [local irreducible] cSum

@[step] theorem add_cells_spec (r : terms.Run) (b : U32) (block : Bool) (count : U64)
    (out : alloc.vec.Vec (Std.Array U64 3#usize)) (hb : b.val ≤ 4) (hr : RunOk r.r0.val r.sr.val r.c0.val r.sc.val r.len.val)
    (h1 : block = true → r.sr.val = 1 ∧ r.sc.val = 1 ∧ 2 ^ b.val ∣ r.r0.val ∧ 2 ^ b.val ∣ r.c0.val ∧ 2 ^ b.val ∣ r.len.val)
    (h2 : count.val = if block then r.len.val / 2 ^ b.val else r.len.val) (hl : out.val.length + count.val ≤ 2 ^ 20)
    (hs : Small 0 out.val) :
    add_cells r b block count out ⦃ o => o.val.length = out.val.length + count.val ∧ Small 0 o.val ∧
      ∀ f, cSum (2 ^ b.val) f o.val = cSum (2 ^ b.val) f out.val +
        runW (2 ^ b.val) f r.r0.val r.sr.val r.c0.val r.sc.val r.len.val ⦄ := by
  unfold add_cells add_cells_loop
  step as ⟨i, hi⟩
  have h3 : i.val = 2 ^ b.val := by rw [hi]; interval_cases b.val <;> simp [U64.size, U64.numBits]
  have : 0 < i.val := h3 ▸ Nat.two_pow_pos _
  step as ⟨low, hlow⟩
  have hn : 0 < 2 ^ b.val := Nat.two_pow_pos _
  have hn16 : 2 ^ b.val ≤ 16 := by interval_cases b.val <;> simp
  obtain ⟨hr1, hr2⟩ := hr
  have := usize_max
  cases block
  · simp only [Bool.false_eq_true, if_false] at h2
    refine range_loop64 _ (fun i x => x.1 = false ∧ x.2.val.length = out.val.length + i ∧ Small 0 x.2.val ∧
      ∀ f, cSum (2 ^ b.val) f x.2.val = cSum (2 ^ b.val) f out.val +
        runW (2 ^ b.val) f r.r0.val r.sr.val r.c0.val r.sc.val i) _ _ _ _ ⟨rfl, rfl, hs, by simp [runW, rSum]⟩ ?_ ?_
    · rintro it it' ⟨bl, o⟩ k e - hk ⟨rfl, q1, q2, q3⟩
      dsimp only at q1 q2 q3
      have m1 : r.sr.val * k.val ≤ r.sr.val * (r.len.val - 1) := Nat.mul_le_mul_left _ (by omega)
      have m2 : r.sc.val * k.val ≤ r.sc.val * (r.len.val - 1) := Nat.mul_le_mul_left _ (by omega)
      simp only [add_cells_loop.body, e, bind_tc_ok, Bool.false_eq_true, if_false]
      step as ⟨i1, e1⟩
      step as ⟨x, ex⟩
      step as ⟨i2, e2⟩
      step as ⟨y, ey⟩
      step as ⟨i3, e3, _⟩
      step as ⟨i4, e4, _⟩
      step as ⟨i5, e5, _⟩
      step as ⟨i6, e6, _⟩
      step as ⟨i7, e7⟩
      rw [UScalar.val_and, hlow, h3, Nat.and_two_pow_sub_one_eq_mod] at e5 e6
      rw [Nat.shiftRight_eq_div_pow] at e3 e4
      have t := type_lt hn x.val y.val
      have t2 : 2 ^ b.val * 2 ^ b.val ≤ 256 := Nat.mul_le_mul hn16 hn16
      have e8 : i7.val = 2 ^ b.val * (y.val % 2 ^ b.val) := by
        rw [e7, e6, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt]
        simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
      step as ⟨i8, e9⟩
      step as ⟨o1, eo⟩
      have d1 := Nat.div_le_self x.val (2 ^ b.val)
      have d2 := Nat.div_le_self y.val (2 ^ b.val)
      simp only [turn_cont, true_and, eo]
      refine ⟨by simp; omega, q2.push (by simp [g_make]; omega) (by simp [g_make]; omega), fun f => ?_⟩
      rw [cSum_push, q3, add_assoc, runW, runW, rSum, rSum, sum_range_succ]
      simp only [g_make, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cw, if_neg (by omega), if_pos (by omega), e9, e8, e5, e3, e4, ex, ey, e1, e2]
    · rintro it ⟨bl, o⟩ e ⟨_, q1, q2, q3⟩
      simp only [add_cells_loop.body, e, bind_tc_ok]
      exact done_spec ⟨by simpa using q1, q2, fun f => by simpa [h2] using q3 f⟩
  · obtain ⟨s1, s2, ⟨x, hx⟩, ⟨y, hy⟩, ⟨q, hq⟩⟩ := h1 rfl
    simp only [if_true, hq, Nat.mul_div_cancel_left _ hn] at h2
    refine range_loop64 _ (fun i z => z.1 = true ∧ z.2.val.length = out.val.length + i ∧ Small 0 z.2.val ∧
      ∀ f, cSum (2 ^ b.val) f z.2.val = cSum (2 ^ b.val) f out.val +
        ∑ k ∈ range i, cw (2 ^ b.val) (f (x + k) (y + k)) 256) _ _ _ _ ⟨rfl, rfl, hs, by simp⟩ ?_ ?_
    · rintro it it' ⟨bl, o⟩ k e - hk ⟨rfl, q1, q2, q3⟩
      dsimp only at q1 q2 q3
      have b1 : x ≤ r.r0.val := hx ▸ Nat.le_mul_of_pos_left _ hn
      have b2 : y ≤ r.c0.val := hy ▸ Nat.le_mul_of_pos_left _ hn
      have b3 : q ≤ r.len.val := hq ▸ Nat.le_mul_of_pos_left _ hn
      rw [s1] at hr1
      rw [s2] at hr2
      simp only [add_cells_loop.body, e, bind_tc_ok, if_true]
      step as ⟨i1, e1, _⟩
      rw [Nat.shiftRight_eq_div_pow, hx, Nat.mul_div_cancel_left _ hn] at e1
      step as ⟨i2, e2⟩
      step as ⟨i3, e3, _⟩
      rw [Nat.shiftRight_eq_div_pow, hy, Nat.mul_div_cancel_left _ hn] at e3
      step as ⟨i4, e4⟩
      step as ⟨o1, eo⟩
      simp only [turn_cont, true_and, eo]
      refine ⟨by simp; omega, q2.push (by simp [g_make]; omega) (by simp [g_make]; omega), fun f => ?_⟩
      rw [cSum_push, q3, add_assoc, sum_range_succ]
      simp [g_make, BLOCK, e1, e2, e3, e4]
    · rintro it ⟨bl, o⟩ e ⟨_, q1, q2, q3⟩
      simp only [add_cells_loop.body, e, bind_tc_ok]
      refine done_spec ⟨by simpa using q1, q2, fun f => ?_⟩
      rw [s1, s2, hx, hy, hq, runW_block hn]
      simpa [h2] using q3 f

noncomputable def oW (n : ℕ) (f : ℕ → ℕ → ℕ → V) (k : Std.Array U64 10#usize) : V :=
  runW n f (g k 5) (g k 6) (g k 7) (g k 8) (g k 9)
def KeyOk (k : Std.Array U64 10#usize) : Prop := g k 0 < 2 ^ 32 ∧ RunOk (g k 5) (g k 6) (g k 7) (g k 8) (g k 9)

@[step] theorem cells_spec (order : Slice (Std.Array U64 10#usize)) (lo hi : Usize) (b : U32) (room : Usize)
    (hb : b.val ≤ 4) (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ order.val.length) (hk : ∀ k ∈ order.val, KeyOk k)
    (hr : room.val ≤ 2 ^ 20) :
    regroup.cells order lo hi b room ⦃ o => ∀ v, o = some v → v.val.length ≤ room.val ∧ Small 0 v.val ∧
      ∀ f, cSum (2 ^ b.val) f v.val = ∑ i ∈ Ico lo.val hi.val, oW (2 ^ b.val) f order.val[i]! ⦄ := by
  unfold regroup.cells cells_loop
  refine range_loop _ (fun i v => v.val.length ≤ room.val ∧ Small 0 v.val ∧
      ∀ f, cSum (2 ^ b.val) f v.val = ∑ i ∈ Ico lo.val i, oW (2 ^ b.val) f order.val[i]!) _ _ _ _
    ⟨by simp, by simp [Small], by simp [cSum]⟩ ?_ ?_
  · rintro it it' o i e h0 hi ⟨q1, q2, q3⟩
    simp only [cells_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    have ko := (hk k (ek ▸ mem_get (by omega))).2
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨len, e5⟩
    step as ⟨block, eb⟩
    have hc : (if block = true then len >>> b else ok len) ⦃ c => c.val = if block then len.val / 2 ^ b.val else len.val ⦄ := by
      split
      · step as ⟨c, ec, _⟩; rw [ec, Nat.shiftRight_eq_div_pow]
      · simp
    step with hc as ⟨c, ec⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    rw [← e1, ← e2, ← e3, ← e4, ← e5] at ko
    split
    · exact done_spec (by simp)
    · have : c.val ≤ room.val - o.val.length := by have := cast_u64 i6; scalar_tac
      step as ⟨o1, u1, u2, u3⟩
      refine ⟨rfl, by dsimp only; omega, u2, fun f => ?_⟩
      rw [u3, q3, sum_Ico_succ_top h0, oW, ← ek, e1, e2, e3, e4, e5]
  · rintro it o e ⟨q1, q2, q3⟩
    simp only [cells_loop.body, e, bind_tc_ok]
    step as ⟨o1, p⟩
    rintro v ⟨rfl⟩
    refine ⟨p.length_eq ▸ q1, q2.perm p, fun f => ?_⟩
    rw [max_eq_right h1] at q3
    rw [← q3, cSum, cSum, (p.map _).sum_eq]

@[step] theorem shared_spec (cells : Slice (Std.Array U64 3#usize)) (n : Usize) (sh : Slice (Std.Array U64 4#usize))
    (hn : n.val ≤ 16) (h1 : 0 < sh.val.length) (h2 : sh.val.length ≤ 33) (hd : Diag n.val sh.val[0]!)
    (hl : cells.val.length ≤ 2 ^ 20) (hs : Small 0 cells.val) :
    shared cells n sh ⦃ o => o.val.length < 2 ^ 32 ∧ Small 4 o.val ∧
      ∀ f, sSum n.val f o.val = cSum n.val f cells.val ⦄ := by
  have hnn : n.val * n.val ≤ 256 := Nat.mul_le_mul hn hn
  have := usize_max
  have main : shared_loop cells n sh (alloc.vec.Vec.new _) 0#usize ⦃ o => o.val.length < 2 ^ 32 ∧
      Small 4 o.val ∧ ∀ f, sSum n.val f o.val = cSum n.val f cells.val ⦄ := by
    unfold shared_loop
    refine loop.spec_decr_nat (fun x => cells.val.length - x.2.val) (fun x => x.2.val ≤ cells.val.length ∧
      x.1.val.length ≤ 289 * x.2.val ∧ Small 4 x.1.val ∧ ∀ f, sSum n.val f x.1.val = ∑ i ∈ Ico 0 x.2.val,
        cw n.val (f (g cells.val[i]! 0) (g cells.val[i]! 1)) (g cells.val[i]! 2)) _ _ _ ?_
      ⟨by simp, by simp, by simp [Small], by simp [sSum]⟩
    rintro ⟨o, a⟩ ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    simp only [shared_loop.body]
    split
    · have ha : a.val < cells.val.length := by scalar_tac
      have hb := hs.zero ha
      step as ⟨e, u1, u2, u3⟩
      step as ⟨d, ed⟩
      step with mask_spec cells a e d n.val hnn (ed ▸ hd) u1.le u2 as ⟨m, em⟩
      step as ⟨k, ek⟩
      step as ⟨r, er⟩
      step as ⟨k1, ek1⟩
      step as ⟨c, ec⟩
      subst ek ek1
      step as ⟨o1, w1, w2, w3⟩
      refine ⟨u2, by omega, w2, fun f => ?_, by omega⟩
      rw [w3, q4, em, ← sum_Ico_consecutive _ (Nat.zero_le a.val) u1.le]
      congr 1
      exact sum_congr rfl fun i hi => by rw [er, ec, u3 i hi 0 (by simp), u3 i hi 1 (by simp)]
    · refine (spec_ok _).2 ⟨by omega, q3, fun f => ?_⟩
      rw [q4, cSum, sum_list_range, range_eq_Ico, show a.val = cells.val.length by scalar_tac]
  unfold shared
  step with main as ⟨o, u1, u2, u3⟩
  step as ⟨o1, p⟩
  exact ⟨p.length_eq ▸ u1, u2.perm p, fun f => by rw [← u3, sSum, sSum, (p.map _).sum_eq]⟩

end Refine.Aggregate.Load.Lanes

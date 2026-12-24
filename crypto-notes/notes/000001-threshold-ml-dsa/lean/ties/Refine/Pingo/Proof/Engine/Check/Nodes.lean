import Refine.Pingo.Proof.Engine.Check.Values
/-! # The loops of values -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable {τ : Tower}

abbrev RunList := alloc.vec.Vec Runs
/-- The runs of the blocks that have a position left: A j and B j are the values of block j, which are zero past the lists. -/
def Blocks (τ : Tower) (wide : Bool) (b : ℕ) (x y : RunList) (A B : ℕ → ℕ → τ.E) : Prop := x.length = y.length ∧ 1 ≤ x.length ∧ x.length ≤ b ∧
  (∀ j < x.length, (∀ i < 32, runAt τ x.val[j]! i = A j i) ∧ RightRun τ wide y.val[j]! (B j)) ∧ ∀ j, x.length ≤ j → j < b → ∀ i, A j i = 0 ∧ B j i = 0
theorem push_bang {T : Type} [Inhabited T] (l : List T) (a : T) (j : ℕ) (h : j ≤ l.length) : (l ++ [a])[j]! = if j = l.length then a else l[j]! := by
  split
  · subst j; simp
  · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos]
theorem blocks_loop {v r n X Y} (hx : IsVector τ v n X) (hy : IsRight τ r n Y) (wide : Bool) (hw : wide = false ↔ IsSmall r) (b size k here : Usize)
    (hb : 2 ≤ b.val ∧ b.val ≤ 8) (hs : size.val ≤ n ∧ n < 2 ^ 28) (hk : k.val < size.val) (hh : here.val ≤ 32) (x y : RunList) (h0 : x.val = [] ∧ y.val = []) :
    check.Claim.values_loop1_loop0 ⟨0#usize, b⟩ v r size k here x y ⦃ v' x' y' => v' = v ∧ Blocks τ wide b.val x' y'
      (fun j i => if i < here.val then X (j * size.val + k.val + i) else 0) (fun j i => if i < here.val then Y (j * size.val + k.val + i) else 0) ⦄ := by
  have big := @usize_big
  have yz (i) (h : n ≤ i) : Y i = 0 := by cases r; exacts [hy.2.2 i h, hy.2.2 i h]
  unfold check.Claim.values_loop1_loop0
  refine index_loop _ (fun q (s : RunList × RunList) => s.1.length = s.2.length ∧ s.1.length ≤ q ∧ (1 ≤ q → 1 ≤ s.1.length) ∧
    (∀ j < s.1.length, (∀ i < 32, runAt τ s.1.val[j]! i = if i < here.val then X (j * size.val + k.val + i) else 0) ∧
      RightRun τ wide s.2.val[j]! fun i => if i < here.val then Y (j * size.val + k.val + i) else 0) ∧
    ∀ j, s.1.length ≤ j → j < q → n ≤ j * size.val + k.val) _ _ _ _ (by simp) ⟨by simp [h0], by simp [h0], by simp, by simp [h0], by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨i1, i2, i3, i4, i5⟩
    dsimp only at i1 i2 i3 i4 i5
    have : j.val * size.val ≤ 8 * 2 ^ 28 := Nat.mul_le_mul (by omega) (by omega)
    simp only [check.Claim.values_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step with idx as ⟨u, hu⟩
    have lu : u.len.val = n := by rw [hu]; simpa using hx.1 0 (by norm_num)
    split
    · have c : j.val * size.val + k.val < n := by scalar_tac
      have lx : x.length = j.val := by
        by_contra d
        have := i5 x.length le_rfl (by omega)
        have : x.length * size.val ≤ j.val * size.val := Nat.mul_le_mul_right _ i2
        omega
      step as ⟨p1, hp1⟩
      step as ⟨q1, hq1⟩
      step with vector_runs_spec τ hx q1 here hh as ⟨a, ha⟩
      step as ⟨x', hx'⟩
      step as ⟨p2, hp2⟩
      step as ⟨q2, hq2⟩
      step with right_runs_spec τ hy wide hw q2 here (by omega) hh as ⟨a', ha'⟩
      step as ⟨y', hy'⟩
      have l1 : x'.length = j.val + 1 := by show x'.val.length = _; rw [hx', List.length_append]; exact congrArg (· + 1) lx
      have l2 : y'.length = j.val + 1 := by show y'.val.length = _; rw [hy', List.length_append]; exact congrArg (· + 1) (i1 ▸ lx)
      refine ⟨_, rfl, l1.trans l2.symm, l1.le, fun _ => by dsimp only; omega, fun m hm => ?_, fun m h1 h2 => by dsimp only at h1; omega⟩
      dsimp only at hm ⊢
      have e1 : x.val.length = j.val := lx
      have e2 : y.val.length = j.val := i1.symm.trans lx
      rw [hx', hy', push_bang _ _ _ (by omega), push_bang _ _ _ (by omega), e1, e2]
      split
      · subst m; rw [hq1, hp1] at ha; rw [hq2, hp2] at ha'; exact ⟨ha, ha'⟩
      · exact i4 m (by omega)
    · have c : n ≤ j.val * size.val + k.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, i1, by dsimp only; omega, fun _ => i3 (Nat.pos_of_ne_zero fun z => by rw [z] at c; omega), i4, fun m h1 h2 => ?_⟩
      by_cases d : m = j.val
      exacts [d ▸ c, i5 m h1 (by omega)]
  · rintro it it' ⟨x, y⟩ e ⟨i1, i2, i3, i4, i5⟩
    simp only [check.Claim.values_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, rfl, i1, i3 (by omega), i2, i4, fun j h1 h2 i => ?_⟩
    have := i5 j h1 h2
    constructor <;> dsimp only <;> split <;> first | rfl | exact hx.2.2 _ (by omega) | exact yz _ (by omega)

abbrev LeafList := alloc.vec.Vec LeafOne
/-- L leaves with the values V. -/
def LeavesAre (τ : Tower) (wide : Bool) (l : LeafList) (L : ℕ) (V : ℕ → τ.E) : Prop :=
  l.length = L ∧ ∀ m < L, LeafOk wide l.val[m]! ∧ leafVal τ wide l.val[m]! = V m
theorem LeavesAre.add {wide l L V} (h : LeavesAre τ wide l L V) (m : Usize) (hm : m.val < L) (x r : Runs) {X Y : ℕ → τ.E}
    (hx : ∀ i < 32, runAt τ x i = X i) (hr : RightRun τ wide r Y) :
    (if wide then check.add_inner l.val[m.val]! x r else check.add_inner_small l.val[m.val]! x r) ⦃ o =>
      LeavesAre τ wide (l.set m o) L fun k => V k + if k = m.val then ∑ i ∈ range 32, X i * Y i else 0 ⦄ :=
  spec_mono (add_any τ wide _ x r (h.2 _ hm).1 hx hr) fun o ho => ⟨by simpa using h.1, fun k hk => by
    rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ (show m.val < l.length from h.1 ▸ hm)]
    dsimp only
    split
    · subst k; exact ⟨ho.1, by rw [ho.2, (h.2 _ hm).2]⟩
    · rw [add_zero]; exact h.2 k hk⟩
theorem LeavesAre.congr {wide l L V V'} (h : LeavesAre τ wide l L V) (e : ∀ m < L, V m = V' m) : LeavesAre τ wide l L V' :=
  ⟨h.1, fun m hm => e m hm ▸ h.2 m hm⟩
variable {wide : Bool} {b : Usize} {x y : RunList} {A B : ℕ → ℕ → τ.E} (h : Blocks τ wide b.val x y A B) (hb : 2 ≤ b.val ∧ b.val ≤ 8)
  {l : LeafList} {V : ℕ → τ.E} (hl : LeavesAre τ wide l (2 * b.val - 2) V)
include h hb hl
theorem near_loop : check.Claim.values_loop1_loop1 ⟨1#usize, x.len⟩ l wide x y ⦃ l' w => w = wide ∧ LeavesAre τ wide l' (2 * b.val - 2)
    fun m => V m + if m + 1 < b.val then ∑ i ∈ range 32, A (m + 1) i * B (m + 1) i else 0 ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold check.Claim.values_loop1_loop1
  refine index_loop _ (fun q (s : LeafList × Bool) => 1 ≤ q ∧ s.2 = wide ∧ LeavesAre τ wide s.1 (2 * b.val - 2)
    fun m => V m + if m + 1 < q then ∑ i ∈ range 32, A (m + 1) i * B (m + 1) i else 0) _ _ _ _ (by simpa using h2) ⟨le_rfl, rfl, hl.congr (by simp)⟩ ?_ ?_
  · rintro j it it' ⟨o, wide⟩ hj e ⟨i0, rfl, ih⟩
    have hj : j.val < x.length := by simpa using hj
    have lo := ih.1
    dsimp only at ih lo
    have fin (p : Usize) (hp : p.val = j.val - 1) (u) (hu : LeavesAre τ wide (o.set p u) (2 * b.val - 2) fun k => (V k + if k + 1 < j.val then
        ∑ i ∈ range 32, A (k + 1) i * B (k + 1) i else 0) + if k = p.val then ∑ i ∈ range 32, A j.val i * B j.val i else 0) :
        LeavesAre τ wide (o.set p u) (2 * b.val - 2) fun m => V m + if m + 1 < j.val + 1 then ∑ i ∈ range 32, A (m + 1) i * B (m + 1) i else 0 :=
      hu.congr fun m _ => by
        by_cases c : m = p.val
        · rw [if_neg (by omega), if_pos c, if_pos (by omega), add_zero, show m + 1 = j.val by omega]
        · rw [if_neg c, add_zero]; congr 2; simp; omega
    simp only [check.Claim.values_loop1_loop1.body, e, bind_tc_ok]
    cases wide <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      step as ⟨p, hp⟩
      step as ⟨a, bk, ha, h0⟩; subst h0
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      rw [← getElem!_pos] at ha hu hw
      subst ha hu hw
      have add := ih.add p (by omega) _ _ (h4 _ hj).1 (h4 _ hj).2
      simp only [Bool.false_eq_true, if_false, if_true] at add
      refine spec_bind add fun r hr => (spec_ok _).2 ?_
      exact ⟨_, rfl, by omega, rfl, fin p hp r hr⟩
  · rintro it it' ⟨o, _⟩ e ⟨i0, rfl, ih⟩
    simp only [check.Claim.values_loop1_loop1.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, rfl, ih.congr fun m _ => ?_⟩
    have : x.len.val = x.length := by simp
    by_cases c : m + 1 < x.length
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega)]
      split
      · rw [Finset.sum_eq_zero fun i _ => by rw [(h5 _ (by omega) ‹_› i).1, zero_mul]]
      · rfl
theorem far_loop (s : alloc.vec.Vec U8) (e : Usize) (he : e.val = b.val - 1) (ls : s.length = e.val * b.val) {lam : ℕ → ℕ → τ.E}
    (hs : ∀ m < e.val, ∀ j < b.val, τ.byte (s.val[m * b.val + j]!).val = lam m j) :
    check.Claim.values_loop1_loop2 ⟨0#usize, e⟩ b s l wide x y ⦃ l' w => w = wide ∧ LeavesAre τ wide l' (2 * b.val - 2) fun m => V m +
      if e.val ≤ m then ∑ i ∈ range 32, (∑ j ∈ range b.val, lam (m - e.val) j * A j i) * ∑ j ∈ range b.val, lam (m - e.val) j * B j i else 0 ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have big := @usize_big
  have inner (m : Usize) (hm : m.val < e.val) : check.Claim.values_loop1_loop2_loop0 ⟨0#usize, x.len⟩ b s x y m
      (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) ⦃ u w =>
      (∀ i < 32, runAt τ u i = ∑ j ∈ range b.val, lam m.val j * A j i) ∧ RightRun τ wide w fun i => ∑ j ∈ range b.val, lam m.val j * B j i ⦄ := by
    have fit : m.val * b.val + b.val ≤ e.val * b.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
    have top : e.val * b.val ≤ 8 * 8 := Nat.mul_le_mul (by omega) hb.2
    unfold check.Claim.values_loop1_loop2_loop0
    refine index_loop _ (fun q (z : Runs × Runs) => (∀ i < 32, runAt τ z.1 i = ∑ j ∈ range q, lam m.val j * A j i) ∧
      RightRun τ wide z.2 fun i => ∑ j ∈ range q, lam m.val j * B j i) _ _ _ _ (by simp) ⟨fun i hi => zero_runs τ i hi, ?_⟩ ?_ ?_
    · cases wide
      exacts [zero_masks τ, fun i hi => zero_runs τ i hi]
    · rintro j it it' ⟨u, w⟩ hj e' ⟨i1, i2⟩
      have hj : j.val < x.length := by simpa using hj
      simp only [check.Claim.values_loop1_loop2_loop0.body, e', bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨c, hc⟩
      step with add_scaled_spec τ as ⟨u', hu⟩
      step as ⟨a', ha'⟩
      step as ⟨p', hp'⟩
      step as ⟨q', hq'⟩
      step as ⟨c', hc'⟩
      rw [← getElem!_pos] at ha ha' hc hc'
      rw [hq, hp] at hc; rw [hq', hp'] at hc'
      have k := hs _ hm j.val (by omega)
      step with scaled_any τ wide i2 (ha' ▸ (h4 _ hj).2) c' as ⟨w', hw⟩
      exact ⟨_, rfl, fun i hi => by rw [hu i hi, i1 i hi, hc, k, ha, (h4 _ hj).1 i hi, Finset.sum_range_succ],
        hw.congr fun i _ => by rw [hc', k, Finset.sum_range_succ]⟩
    · rintro it it' ⟨u, w⟩ e' ⟨i1, i2⟩
      simp only [check.Claim.values_loop1_loop2_loop0.body, e', bind_tc_ok, spec_ok]
      have lx : x.len.val = x.length := by simp
      have sub := Finset.range_subset_range.2 h3
      rw [lx] at i1 i2
      exact ⟨_, rfl, fun i hi => (i1 i hi).trans (Finset.sum_subset sub fun j h6 h7 => by
          rw [(h5 j (by simpa using h7) (Finset.mem_range.1 h6) i).1, mul_zero]),
        i2.congr fun i _ => Finset.sum_subset sub fun j h6 h7 => by rw [(h5 j (by simpa using h7) (Finset.mem_range.1 h6) i).2, mul_zero]⟩
  unfold check.Claim.values_loop1_loop2
  refine index_loop _ (fun q (z : LeafList × Bool) => z.2 = wide ∧ LeavesAre τ wide z.1 (2 * b.val - 2) fun m => V m + if e.val ≤ m ∧ m < e.val + q then
    ∑ i ∈ range 32, (∑ j ∈ range b.val, lam (m - e.val) j * A j i) * ∑ j ∈ range b.val, lam (m - e.val) j * B j i else 0) _ _ _ _ (by simp)
    ⟨rfl, hl.congr fun m _ => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro m it it' ⟨o, wide⟩ hm e' ⟨rfl, ih⟩
    have lo := ih.1
    dsimp only at ih lo
    simp only [check.Claim.values_loop1_loop2.body, e', bind_tc_ok]
    step with inner m hm as ⟨u, w, hu, hw⟩
    cases wide <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨a, bk, ha, h0⟩; subst h0
      rw [← getElem!_pos] at ha
      subst ha
      have add := ih.add q (by omega) _ _ hu hw
      simp only [Bool.false_eq_true, if_false, if_true] at add
      refine spec_bind add fun r hr => (spec_ok _).2 ?_
      refine ⟨_, rfl, rfl, hr.congr fun k _ => ?_⟩
      by_cases c : k = q.val
      · rw [if_neg (by omega), if_pos c, if_pos (by omega), add_zero, show k - e.val = m.val by omega]
      · rw [if_neg c, add_zero]; congr 2; simp; omega
  · rintro it it' ⟨o, _⟩ e' ⟨rfl, ih⟩
    simp only [check.Claim.values_loop1_loop2.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, ih.congr fun m hm => by congr 2; simp; omega⟩
omit h hb hl
theorem read_leaves (n : Usize) (hn : n.val ≤ 14) (hl : LeavesAre τ wide l n.val V) (o : alloc.vec.Vec ext.Ext) (ho : o.val = []) :
    check.Claim.values_loop2 ⟨0#usize, n⟩ l wide o ⦃ r => r.val.map (extVal τ) = (List.range n.val).map V ⦄ := by
  have big := @usize_big
  have low (p : Std.Array (Std.Array U64 1#usize) 15#usize) (z : Std.Array U32 8#usize) : check.Claim.values_loop2_loop0 ⟨0#usize, 8#usize⟩ p z ⦃ r =>
      ∀ c < 8, (r.val[c]!).val = at2 p.val c 0 % 2 ^ 32 ⦄ := by
    unfold check.Claim.values_loop2_loop0
    refine index_loop _ (fun q (r : Std.Array U32 8#usize) => ∀ c < q, (r.val[c]!).val = at2 p.val c 0 % 2 ^ 32) _ _ _ _ (by simp)
      (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · intro c it it' r hc e ih
      have hc : c.val < 8 := by simpa using hc
      simp only [check.Claim.values_loop2_loop0.body, e, bind_tc_ok, lift]
      iterate 2 (step with idx as ⟨_, h0⟩; subst h0)
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun d hd => ?_⟩
      rw [hv, row_set _ _ (by simpa using hc)]
      split
      · subst d; rw [UScalar.cast_val_eq]; rfl
      · exact ih d (by omega)
    · intro it it' r e ih
      simp only [check.Claim.values_loop2_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  unfold check.Claim.values_loop2
  refine index_loop _ (fun q (z : Bool × alloc.vec.Vec ext.Ext) => z.1 = wide ∧ z.2.val.map (extVal τ) = (List.range q).map V) _ _ _ _ (by simp)
    ⟨rfl, by simp [ho]⟩ ?_ ?_
  · rintro m it it' ⟨wide, o⟩ hm e ⟨rfl, ih⟩
    have lo : o.val.length = m.val := by simpa using congrArg List.length ih
    have ll := hl.1
    obtain ⟨k1, k2⟩ := hl.2 _ hm
    dsimp only at ih
    simp only [check.Claim.values_loop2.body, e, bind_tc_ok]
    cases wide <;> simp only [Bool.false_eq_true, if_false, if_true, lift, bind_tc_ok]
    · simp only [Array.to_slice_mut, uncurry_apply_pair]
      generalize hz : Array.repeat 15#usize (Array.repeat 1#usize 0#u64) = z0
      step as ⟨a, ha⟩
      rw [← getElem!_pos] at ha
      step as ⟨t, t1, t2⟩
      have lt : z0.to_slice.length = t.length := by rw [t2]; simp
      step with core.slice.Slice.copy_from_slice.step_spec _ z0.to_slice t lt as ⟨u, hu⟩
      have pv : (z0.from_slice u).val = a.val.take 15 := by
        rw [hu, Array.from_slice_val _ _ (by simpa using t2), t1]; simp [List.slice]
      have pa (c) (hc : c < 15) : at2 (z0.from_slice u).val c 0 = at2 a.val c 0 := by
        rw [at2, at2, pv, getElem!_pos (a.val.take 15) _ (by simp; omega), List.getElem_take, getElem!_pos a.val _ (by simp; omega)]
      step with lower_spec τ as ⟨w, w1, w2⟩
      step with low as ⟨z, hz⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, rfl, ?_⟩
      have bl := w2 32 fun c hc k hk => by
        obtain rfl : k = 0 := by simpa using hk
        rw [pa c hc, ha]; exact k1 rfl c hc 0 hk
      have : extVal τ z = V m.val := by
        rw [← k2, leafVal, if_neg (by simp), ← ha, show rows τ a.val 0 15 0 = rows τ (z0.from_slice u).val 0 15 0 from
          Finset.sum_congr rfl fun c hc => by rw [zero_add, pa c (Finset.mem_range.1 hc)], ← w1 0 (by simp)]
        unfold extVal planes rows
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc := Finset.mem_range.1 hc
        have lt := bl c (by omega) 0 (by simp)
        rw [zero_add, poly_plane τ lt]; dsimp only; rw [hz c hc, Nat.mod_eq_of_lt lt]
      dsimp only
      rw [ho', List.map_append, ih, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, this]
    · step as ⟨a, ha⟩
      rw [← getElem!_pos] at ha
      step with gather_spec τ as ⟨g, hg⟩
      step with of_planes_spec τ as ⟨z, hz⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, rfl, ?_⟩
      dsimp only
      rw [ho', List.map_append, ih, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hz, hg 0 (by simp), ha, ← k2]; rfl
  · rintro it it' ⟨_, o⟩ e ⟨rfl, ih⟩
    simp only [check.Claim.values_loop2.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ih⟩
theorem wipe_list {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok (alloc.vec.Vec.new Z) := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns i.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem wipe_runList (v : RunList) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 8#usize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) v = ok (alloc.vec.Vec.new _) := wipe_list _ wipe_runs v
theorem values_ok (τ : Tower) {c : check.Claim} {n : ℕ} {t : Triple τ.E} (h : IsClaim τ c n t) (b size : Usize) (hb : 2 ≤ b.val ∧ b.val ≤ 8)
    (hs : size.val ≤ n ∧ n < 2 ^ 28) : check.Claim.values c b size ⦃ r => r.val.map (extVal τ) =
      (List.range (2 * b.val - 2)).map fun m => t.psi τ.byte b.val size.val (τ.byte (m + 1)) ⦄ := by
  have big := @usize_big
  let F (m p : ℕ) := (∑ j ∈ range b.val, Engine.lag τ.byte b.val j (τ.byte (m + 1)) * t.X (j * size.val + p)) *
    ∑ j ∈ range b.val, Engine.lag τ.byte b.val j (τ.byte (m + 1)) * t.Y (j * size.val + p)
  obtain ⟨wide, hw⟩ : ∃ wide : Bool, wide = false ↔ IsSmall c.y := by
    cases c.y
    exacts [⟨false, by simp [IsSmall]⟩, ⟨true, by simp [IsSmall]⟩]
  unfold check.Claim.values
  step as ⟨e, he⟩
  have top : e.val * b.val ≤ 8 * 8 := Nat.mul_le_mul (by omega) hb.2
  step as ⟨p, hp⟩
  step as ⟨s0, _, ls0⟩
  step as ⟨e', he'⟩
  step with scale_table τ b hb e' he' s0 (by rw [ls0, hp, he, he']) as ⟨s, s1, s2⟩
  step as ⟨q, hq⟩
  step as ⟨L, hL⟩
  step with alloc.vec.from_elem_spec _ _ _ (clone_array _ (clone_array core.clone.CloneU64 fun _ => rfl) _) as ⟨l0, l1, l2⟩
  refine spec_bind (Pₘ := fun r => r = (c.y, wide)) ?_ ?_
  · split <;> rename_i e0 <;> rw [e0] at hw <;> cases wide <;> simp_all [IsSmall]
  rintro _ rfl
  simp only [bind_tc_ok, uncurry_apply_pair, steps size check.SIDE (by simp [side])]
  have start : LeavesAre τ wide l0 (2 * b.val - 2) fun _ => 0 := ⟨by omega, fun m hm => by
    rw [l1, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
    have z (c) (hc : c < 27) : at2 (Array.repeat 27#usize (Array.repeat 1#usize 0#u64)).val c 0 = 0 :=
      congrArg (·.val) (g2_repeat (N := 1#usize) (M := 27#usize) 0#u64 c 0 hc (by simp))
    refine ⟨fun _ c hc k hk => ?_, ?_⟩
    · obtain rfl : k = 0 := by simpa using hk
      rw [z c (by omega)]; norm_num
    · cases wide
      · rw [leafVal, if_neg (by simp), rows]
        exact Finset.sum_eq_zero fun c hc => by rw [z _ (by have := Finset.mem_range.1 hc; omega), poly_zero, mul_zero]
      · exact leavesAt_zero τ (by simp)⟩
  have main : check.Claim.values_loop1 ⟨⟨0#usize, size⟩, check.SIDE⟩ c.x c.y b size s l0 wide ⦃ l w => w = wide ∧
      LeavesAre τ wide l (2 * b.val - 2) fun m => ∑ p ∈ range size.val, F m p ⦄ := by
    unfold check.Claim.values_loop1
    refine Sq.step_loop _ (fun k (z : check.Vector × LeafList × Bool) => z.1 = c.x ∧ z.2.2 = wide ∧
      LeavesAre τ wide z.2.1 (2 * b.val - 2) fun m => ∑ p ∈ range k, F m p) _ _ _ _ _ (by simp [side]) (by simp) ⟨rfl, rfl, start⟩ ?_ ?_
    · rintro k it it' ⟨_, l, wide⟩ hk ek ⟨rfl, rfl, ih⟩
      dsimp only at ih hw
      simp only [check.Claim.values_loop1.body, ek, bind_tc_ok, uncurry_apply_pair]
      rw [← bind_assoc]
      refine spec_bind (here_spec size k hk) fun here hh => ?_
      step with blocks_loop h.1 h.2.1 wide hw b size k here hb hs hk (by omega) (alloc.vec.Vec.with_capacity _ b) (alloc.vec.Vec.with_capacity _ b) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ as ⟨v, x, y, h0, hB⟩; subst h0
      step with near_loop hB hb ih as ⟨l', w, h0, h1⟩; subst h0
      step as ⟨g, hg⟩
      step with far_loop hB hb h1 s g hg (by rw [s1, hg, he']) (lam := fun m j => Engine.lag τ.byte b.val j (τ.byte (b.val + m)))
        (fun m hm => s2 m (by omega)) as ⟨l'', w', h0, h2⟩; subst h0
      rw [wipe_runList, bind_tc_ok, wipe_runList, bind_tc_ok, spec_ok, side, show min (k.val + 32) size.val = k.val + here.val by omega]
      refine ⟨_, rfl, rfl, rfl, h2.congr fun m hm => ?_⟩
      have cut (G : ℕ → τ.E) (hG : ∀ i < here.val, G i = F m (k.val + i)) (h0 : ∀ i, here.val ≤ i → G i = 0) :
          ∑ i ∈ range 32, G i = ∑ i ∈ range here.val, F m (k.val + i) := by
        rw [← Finset.sum_subset (Finset.range_subset_range.2 (show here.val ≤ 32 by omega)) fun i _ hi => h0 i (by simpa using hi)]
        exact Finset.sum_congr rfl fun i hi => hG i (Finset.mem_range.1 hi)
      rw [Finset.sum_range_add, add_assoc]
      congr 1
      by_cases c : m + 1 < b.val
      · rw [if_pos c, if_neg (by omega), add_zero]
        refine cut _ (fun i hi => ?_) fun i hi => by rw [if_neg (by omega), zero_mul]
        have one (Z : ℕ → τ.E) : ∑ j ∈ range b.val, Engine.lag τ.byte b.val j (τ.byte (m + 1)) * Z j = Z (m + 1) := by
          rw [Finset.sum_eq_single (m + 1) (fun j hj d => by rw [lag_node τ hb.2 (Finset.mem_range.1 hj) c, if_neg d, zero_mul])
            (fun d => absurd (Finset.mem_range.2 c) d), lag_node τ hb.2 c c, if_pos rfl, one_mul]
        simp only [F, if_pos hi]
        rw [one fun j => t.X (j * size.val + (k.val + i)), one fun j => t.Y (j * size.val + (k.val + i)), add_assoc]
      · rw [if_neg c, if_pos (by omega), zero_add]
        refine cut _ (fun i hi => ?_) fun i hi => by simp [if_neg (show ¬ i < here.val by omega)]
        simp only [F, if_pos hi, show b.val + (m - g.val) = m + 1 by omega, add_assoc]
    · rintro it it' ⟨_, l, _⟩ ek ⟨rfl, rfl, ih⟩
      simp only [check.Claim.values_loop1.body, ek, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, ih⟩
  step with main as ⟨l, w, h0, hl⟩; subst h0
  step as ⟨q1, hq1⟩
  step as ⟨L1, hL1⟩
  step as ⟨q2, hq2⟩
  step as ⟨L2, hL2⟩
  have eL : L2.val = 2 * b.val - 2 := by omega
  step with read_leaves L2 (by omega) (eL ▸ hl) (alloc.vec.Vec.with_capacity _ L1) (by simp [alloc.vec.Vec.with_capacity]) as ⟨o, ho⟩
  rw [wipe_list _ (wipe_array _ (wipe_array _ fun _ => ⟨_, rfl⟩)), bind_tc_ok, spec_ok, ho, eL]
  refine List.map_congr_left fun m _ => Finset.sum_congr rfl fun p hp => ?_
  simp only [F, Engine.fold, if_pos (Finset.mem_range.1 hp)]

end Refine.Pingo.Eng

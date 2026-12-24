import Refine.Aggregate.Proof.Field.MathEq
import Refine.Aggregate.Proof.Field.Wide
import Rust.Std.SpecIter
open Refine.Aggregate.Math

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

theorem pt_map {α F : Type} [Field F] (f : α → F) (l : List α) {i : ℕ} (h : i < l.length) :
    Field.pt (l.map f) i = f l[i] := by
  rw [pt_lt (by simpa using h), List.getElem_map]

theorem pt4_lt (l : List (field.E 4#usize)) {i : ℕ} (h : i < l.length) : pt4 l i = toE4 l[i] := pt_map toE4 l h

theorem dot_spec (HW : Bool) (a b : Slice (field.E 4#usize)) :
    field.dot HW a b ⦃ e => toE4 e = dotL (a.val.map toE4) (b.val.map toE4) ⦄ := by
  unfold field.dot field.dot_loop
  step as ⟨z, z1, _, z2⟩
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  refine spec_bind (range_loop _ n.val (fun i s => WOk s ∧
      toW s = dotN i (Field.pt (a.val.map toE4)) (Field.pt (b.val.map toE4)))
    (fun s => WOk s ∧ toW s = dotL (a.val.map toE4) (b.val.map toE4)) _ _ rfl (by simp) ⟨z1, z2⟩ ?_ ?_) fun s hs => ?_
  · intro i it it' s hi e hs
    have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    unfold field.dot_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨w, w1, w2⟩
    step as ⟨r, r1, _, r2⟩
    refine ⟨_, rfl, r1 hs.1 w1, ?_⟩
    rw [r2, hs.2, w2, dotN_succ, pt_map _ _ ha, pt_map _ _ hb, hx, hy]
  · intro it s e hs
    unfold field.dot_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hs.1, ?_⟩
    rw [hs.2, dotL_eq, hn]; simp
  · exact spec_mono (Wide_reduce_with_spec HW s hs.1) fun e he => by rw [he, hs.2]

@[step] theorem E_dot_spec (a b : Slice (field.E 4#usize)) :
    field.E.dot a b ⦃ e => toE4 e = dotL (a.val.map toE4) (b.val.map toE4) ⦄ := by
  unfold field.E.dot clmul.hw
  simp only [bind_tc_ok]
  split
  · exact dot_spec _ _ _
  · exact dot_spec _ _ _

@[step] theorem eq_at_spec (r : Slice (field.E 4#usize)) (i : Usize) (h : r.length ≤ 32) :
    field.eq_at r i ⦃ e => toE4 e = eqv r.length (pt4 r.val) i.val ⦄ := by
  unfold field.eq_at field.eq_at_loop
  step as ⟨o, ho⟩
  refine range_loop _ r.length (fun k p => toE4 p = eqv k (pt4 r.val) i.val) _ _ _ (by simp) (by simp) ho ?_ ?_
  · intro k it it' p hk e hp
    have hb : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    unfold field.eq_at_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨s, hs, _⟩
    simp only [Std.lift, bind_tc_ok]
    have hc : (s &&& 1#usize = 1#usize) ↔ (i.val >>> k.val) &&& 1 = 1 := by
      rw [UScalar.eq_equiv, UScalar.val_and, hs]; rfl
    split
    · step as ⟨x, hx⟩
      step as ⟨q, hq⟩
      refine ⟨_, rfl, ?_⟩
      rw [hq, hp, eqv_succ_shift, if_pos (hc.1 ‹_›), pt4_lt _ hk, hx]
    · step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      step as ⟨t, ht⟩
      step as ⟨q, hq⟩
      refine ⟨_, rfl, ?_⟩
      rw [hq, hp, ht, hu, eqv_succ_shift, if_neg (fun c => ‹¬ _› (hc.2 c)), pt4_lt _ hk, hx]
  · intro it p e hp
    unfold field.eq_at_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩

theorem one_shl_spec (k : Usize) (h : k.val ≤ 31) : (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  have hb : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h2 : 2 ^ k.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h
  step as ⟨r, hr, _⟩
  rw [hr, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega

theorem fill_inner_spec (HW : Bool) (t : Slice (field.E 4#usize)) (x : field.E 4#usize) (half : Usize) (m k : ℕ) (s : E4) (p : ℕ → E4)
    (hh : half.val = 2 ^ k) (hm : 2 ^ (k + 1) ≤ m) (hx : toE4 x = p k) (ht : t.val.map toE4 = tabState m s p k 0) :
    field.eq_table.fill_loop0_loop0 HW { start := 0#usize, «end» := half } t x half
      ⦃ t' => t'.val.map toE4 = tabState m s p (k + 1) 0 ⦄ := by
  unfold field.eq_table.fill_loop0_loop0
  refine range_loop _ (2 ^ k) (fun i t => t.val.map toE4 = tabState m s p k i) _ _ _ hh (by simp) ht ?_ ?_
  · intro i it it' t hi e ht
    have hl : t.val.length = m := by simpa [length_tabState] using congrArg List.length ht
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    have hit : i.val < t.val.length := by omega
    have hv : toE4 t.val[i.val] = tabAt s p k i.val i.val := by
      rw [← pt_map toE4 _ hit, ht, pt_tabState _ _ _ _ (by omega)]
    unfold field.eq_table.fill_loop0_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    step as ⟨g, hg⟩
    step as ⟨y', back, hy', hb⟩
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    have hjl : j.val < (back u).length := by rw [hb]; simp; omega
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ht', hb, Slice.set_val_eq, Slice.set_val_eq, List.map_set, List.map_set, ht, hu, hg, hy, hy', hv, hx, hj, hh,
      fill_step _ _ _ hi]
  · intro it t e ht
    unfold field.eq_table.fill_loop0_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ht, tabState_end]⟩

theorem fill_spec (HW : Bool) (r t : Slice (field.E 4#usize)) (s : E4) (h : r.length ≤ 31)
    (ht : t.val.map toE4 = tabState (2 ^ r.length) s (pt4 r.val) 0 0) :
    field.eq_table.fill HW r t ⦃ t' => t'.val.map toE4 = eqTab s r.length (pt4 r.val) ⦄ := by
  unfold field.eq_table.fill field.eq_table.fill_loop0
  refine range_loop _ r.length (fun k t => t.val.map toE4 = tabState (2 ^ r.length) s (pt4 r.val) k 0)
    _ _ _ (by simp) (by simp) ht ?_ ?_
  · intro k it it' t hk e ht
    unfold field.eq_table.fill_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    refine spec_bind (one_shl_spec k (by omega)) fun half hh => ?_
    refine spec_bind (fill_inner_spec HW t x half _ k.val s _ hh (Nat.pow_le_pow_right (by omega) hk)
      (by rw [pt4_lt _ hk, hx]) ht) fun t' ht' => ?_
    exact (spec_ok _).2 ⟨_, rfl, ht'⟩
  · intro it t e ht
    unfold field.eq_table.fill_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ht, tabState_done]⟩

@[step] theorem eq_table_spec (r : Slice (field.E 4#usize)) (s : field.E 4#usize) (h : r.length ≤ 31) :
    field.eq_table r s ⦃ v => v.val.map toE4 = eqTab (toE4 s) r.length (pt4 r.val) ⦄ := by
  unfold field.eq_table clmul.hw
  refine spec_bind (one_shl_spec _ (by simpa using h)) fun n hn => ?_
  have hn : n.val = 2 ^ r.length := by simpa using hn
  step as ⟨z, hz, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ z n rfl) fun v hv => ?_
  have hp : 0 < 2 ^ r.length := Nat.two_pow_pos _
  step as ⟨_, back, _, hb⟩
  have h0 : (back s).slice.val.map toE4 = tabState (2 ^ r.length) (toE4 s) (pt4 r.val) 0 0 := by
    show (back s).val.map toE4 = _
    rw [hb, alloc.vec.Vec.set_val_eq, List.map_set, hv.1, List.map_replicate, hz, hn]
    exact fill_start _ _ _
  simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok, pure,
    uncurry_apply_pair]
  split
  · exact spec_bind (fill_spec true r _ _ h h0) fun t ht => (spec_ok _).2 ht
  · exact spec_bind (fill_spec false r _ _ h h0) fun t ht => (spec_ok _).2 ht

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (E_dot_spec eq_at_spec eq_table_spec)
end Aggregate.Reader

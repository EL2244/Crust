import Refine.GyreHelpedBatch.Proof.Dot
/-! # Shows, views and fresh values -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable {s : shows.Show} {x : Show Fq} {a b : U32} {u v : Fq}
theorem show_new (k : shows.Kind) : shows.Show.new k ⦃ r => IsShow r ⟨[], 0⟩ ∧ r.kind = k ⦄ :=
  (WP.spec_ok _).2 ⟨⟨rfl, rfl, rfl⟩, rfl⟩
theorem show_sized (k : shows.Kind) (n : Usize) : shows.Show.sized k n ⦃ r => IsShow r ⟨[], 0⟩ ∧ r.kind = k ⦄ :=
  (WP.spec_ok _).2 ⟨⟨rfl, rfl, rfl⟩, rfl⟩
theorem IsShow.length (h : IsShow s x) : s.pairs.val.length = x.pairs.length := by simpa using h.left.length
theorem make_room_spec {T : Type} (c z) (l : alloc.vec.Vec T) (more least : Usize) (h : l.val.length + more.val ≤ Usize.max) :
    shows.make_room c z l more least ⦃ r => r = l ⦄ := by
  unfold shows.make_room
  step as ⟨n, hn⟩
theorem show_pair [Wide] (h : IsShow s x) (hx : Small x.pairs) (ha : Is a u) (hb : Is b v) :
    s.pair a b ⦃ r => IsShow r ⟨x.pairs ++ [(u, v)], x.lin⟩ ∧ r.kind = s.kind ⦄ := by
  have := Wide.max
  have hl := h.length
  unfold GyreHelped.Small at hx
  unfold shows.Show.pair
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  step with make_room_spec as ⟨w, hw⟩
  subst hw
  step with alloc.vec.Vec.push_spec s.pairs (a, b) (by omega) as ⟨o, ho⟩
  refine ⟨?_, ?_, h.lin⟩
  · simp only [ho, List.map_append]; exact h.left.push ha
  · simp only [ho, List.map_append]; exact h.right.push hb
theorem show_plus (h : IsShow s x) (ha : Is a u) : s.plus a ⦃ r => IsShow r ⟨x.pairs, x.lin + u⟩ ∧ r.kind = s.kind ⦄ := by
  unfold shows.Show.plus
  step with add_is (show Is s.lin x.lin from h.lin) ha as ⟨i, hi⟩
  exact ⟨h.left, h.right, hi⟩
theorem show_product [Wide] (k : shows.Kind) (ha : Is a u) (hb : Is b v) :
    shows.Show.product a b k ⦃ r => IsShow r ⟨[(u, v)], 0⟩ ∧ r.kind = k ⦄ := by
  unfold shows.Show.product
  step with show_sized as ⟨w, h1, h2⟩
  exact WP.spec_mono (show_pair h1 (by simp [GyreHelped.Small]) ha hb) fun r hr => ⟨hr.1, hr.2.trans h2⟩
theorem show_value (h : IsShow s x) : s.value ⦃ r => Is r x.value ⦄ := by
  have hl := h.length
  have hq : q < 2 ^ 23 := by decide
  unfold shows.Show.value shows.Show.value_loop
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (index_loop _ (fun k (t : U64) => (t.val : Fq) = ((x.pairs.take k).map fun p => p.1 * p.2).sum + x.lin ∧
    t.val < 2 ^ 23 + (k % 32) * 2 ^ 46) (fun t : U64 => (t.val : Fq) = x.value ∧ t.val < 2 ^ 52) _ _ _ (by simp) ?_ ?_ ?_) fun t ht => ?_
  · have := (show Is s.lin x.lin from h.lin)
    refine ⟨by simpa using this.cast, ?_⟩
    have := this.lt
    simp; omega
  · rintro i it it' t hi e ⟨h1, h2⟩
    have hi : i.val < s.pairs.val.length := by simpa using hi
    have hi' : i.val < x.pairs.length := hl ▸ hi
    simp only [shows.Show.value_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, Std.lift]
    have l1 : Is s.pairs.val[i.val].1 x.pairs[i.val].1 := by
      have := h.left.get (i := i.val) (by simpa using hi')
      rw [getElem!_pos _ _ (by simpa using hi)] at this; simpa using this
    have l2 : Is s.pairs.val[i.val].2 x.pairs[i.val].2 := by
      have := h.right.get (i := i.val) (by simpa using hi')
      rw [getElem!_pos _ _ (by simpa using hi)] at this; simpa using this
    obtain ⟨p, ep, hp⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec s.pairs i hi)
    rw [← hp] at l1 l2
    obtain ⟨p1, p2⟩ := p
    simp only [ep, bind_tc_ok, Std.uncurry_apply_pair]
    have b1 := l1.lt
    have b2 := l2.lt
    dsimp only at l1 l2 b1 b2
    have c1 : (UScalar.cast .U64 p1).val = p1.val := by simp
    have c2 : (UScalar.cast .U64 p2).val = p2.val := by simp
    have m : p1.val * p2.val < 2 ^ 46 := by
      calc _ < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' (by omega) (by omega)
        _ = _ := by norm_num
    have m32 : i.val % 32 < 32 := Nat.mod_lt _ (by norm_num)
    step as ⟨w, hw⟩
    rw [c1, c2] at hw
    step as ⟨z, hz⟩
    have sum : (z.val : Fq) = ((x.pairs.take (i.val + 1)).map fun p => p.1 * p.2).sum + x.lin := by
      rw [hz, hw, List.take_add_one, List.getElem?_eq_getElem hi', List.map_append, List.sum_append]
      push_cast
      rw [h1, l1.cast, l2.cast]; simp; ring
    step as ⟨r, hr⟩
    split
    · have : i.val % 32 = 31 := by scalar_tac
      step with Mldsa.reduce_spec z (by omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [← sum, show (UScalar.cast .U64 y).val = y.val by simp, hy, ZMod.natCast_mod]
      · have : y.val < q := hy ▸ Nat.mod_lt _ (by decide)
        rw [show (UScalar.cast .U64 y).val = y.val by simp]; omega
    · have : i.val % 32 ≠ 31 := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, sum, by omega⟩
  · rintro it it' t e ⟨h1, h2⟩
    simp only [shows.Show.value_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have m32 : s.pairs.len.val % 32 < 32 := Nat.mod_lt _ (by norm_num)
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [h1, List.take_of_length_le (by simp [hl])]; rfl
  · exact WP.spec_mono (Mldsa.reduce_spec t ht.2) fun r hr => ht.1 ▸ is_mod hr
theorem at_eq {κ : ℕ} (t : Fq) (o : Fin κ → Fq) : At κ t o = ∑ s, (laneBasis s).eval t * o s := by
  simp [At, GyreHelped.Engine.evalAt, lanePoly, mul_comm]
theorem sum_ofFn {n : ℕ} (f g : Fin n → Fq) :
    ∑ i ∈ range (ofFn f).length, (ofFn f).getD i 0 * (ofFn g).getD i 0 = ∑ i, f i * g i := by
  rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range (fun i => (ofFn f).getD i 0 * (ofFn g).getD i 0)]
  exact sum_congr rfl fun i _ => by simp
theorem view_at {κ : ℕ} {w : shows.View} {t : Fq} (h : IsView κ w t) (l : Slice U32) (o : Fin κ → Fq)
    (hl : Holds l.val (ofFn o)) : w.at l ⦃ r => Is r (At κ t o) ⦄ := by
  unfold shows.View.at
  refine WP.spec_mono (dot_spec _ l (show Holds w.row.deref.val _ by rw [deref_val]; exact h) hl (by simp)) fun r hr => ?_
  rwa [sum_ofFn, ← at_eq] at hr
theorem fresh_take [Wide] {l : List Fq} (f : shows.Fresh) (h : Holds f.values.val l) (hn : f.next.val < 2 ^ 60) :
    f.take ⦃ r f' => Is r (l.getD f.next.val 0) ∧ f'.values = f.values ∧ f'.next.val = f.next.val + 1 ⦄ := by
  have := Wide.max
  unfold shows.Fresh.take
  dsimp only
  split
  · have hi : f.next.val < f.values.val.length := by scalar_tac
    simp only [alloc.vec.Vec.index_slice_index]
    step with vec_get as ⟨r, hr⟩
    step as ⟨i, hi'⟩
    exact ⟨hr ▸ h.getD hi, hi'⟩
  · have hi : l.length ≤ f.next.val := by have := h.length; scalar_tac
    simp only [bind_tc_ok]
    step as ⟨i, hi'⟩
    exact ⟨by rw [List.getD_eq_default _ _ hi]; rfl, hi'⟩
theorem same_spec (p p' : Slice U8) : wire.same p p' ⦃ r => r = true ↔ p.val = p'.val ⦄ := by
  unfold wire.same wire.same_loop
  dsimp only
  split
  · refine (WP.spec_ok _).2 ⟨by simp, fun e => ?_⟩
    have : p.val.length = p'.val.length := by rw [e]
    scalar_tac
  have hl : p.val.length = p'.val.length := by scalar_tac
  refine WP.spec_bind (index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, p.val[j]! = p'.val[j]!)
    (fun d : U8 => d.val = 0 ↔ p.val = p'.val) _ _ _ (by simp) (by simp) ?_ ?_) fun d hd => ?_
  · intro i it it' d hi e h
    have hi : i.val < p.val.length := by simpa using hi
    simp only [wire.same_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨a, ha⟩
    step with slice_get as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, Nat.forall_lt_succ_right, UScalar.val_xor, Nat.xor_eq_zero_iff, ← ha, ← hb]
    exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, fun e => by rw [e]⟩
  · intro it it' d e h
    simp only [wire.same_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (WP.spec_ok _).2 ⟨_, rfl, h.trans ⟨fun k => List.ext_getElem hl fun j h1 h2 => ?_, fun k j _ => by rw [k]⟩⟩
    have := k j (by simpa using h1)
    rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this
  · simp only [ct.open, WP.spec_ok, decide_eq_true_eq]
    rw [← hd]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
end Refine.GyreHelpedBatch

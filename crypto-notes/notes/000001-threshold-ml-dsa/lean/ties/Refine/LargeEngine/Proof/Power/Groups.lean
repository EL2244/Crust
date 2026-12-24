import Refine.LargeEngine.Proof.Power.Tens
import Refine.LargeEngine.Proof.Calls.Planes
/-! # Calls on groups and on their turns -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {P : Parts Self ty}

namespace Kind
variable (K : Kind P ρ)
include K
theorem group_congr (a g h) (e : Grid.Same ρ g h) (ha : (readPower ρ ty).group a g) : (readPower ρ ty).group a h := by
  obtain ⟨n, l, v⟩ := K.group_iff.1 ha
  exact K.group_iff.2 ⟨e.1 ▸ n, e.1 ▸ l, fun c hc t ht => (v c hc t (e.1 ▸ ht)).trans (e.2 c (K.coords ▸ hc) t (e.1 ▸ ht))⟩
theorem turns_congr (a g h) (e : Grid.Same ρ g h) (ha : (readPower ρ ty).turns a g) : (readPower ρ ty).turns a h := by
  obtain ⟨n, l, v⟩ := K.turns_iff.1 ha
  refine K.turns_iff.2 ⟨e.1 ▸ n, e.1 ▸ l, fun c hc d hd t ht => ?_⟩
  rw [← e.1] at ht ⊢
  rw [v c hc d hd t ht, K.turned_congr e c d ht]
/-- Some lanes of a plane. -/
theorem plane_part {x : base.Planes Self (UScalar ty)} {g : Grid} (hx : Holds ρ x g) (c a n : Usize) (hc : c.val < g.planes)
    (h : a.val + n.val ≤ g.count) {β : Type} {f : Slice (UScalar ty) → Result β} {Q : β → Prop}
    (k : ∀ s, s.val.length = n.val → (∀ j < n.val, rd (wd (ZMod (size ρ))) s.val j = g.val c.val (a.val + j)) → f s ⦃ Q ⦄) :
    (do
      let s1 ← base.Planes.plane P.H.BaseInst x c
      let i ← a + n
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice (UScalar ty)) s1 ⟨a, i⟩
      f s2) ⦃ Q ⦄ := by
  haveI := K.held.toLaws
  refine spec_bind (Calls.Planes.plane_spec P.H.BaseInst x g hx c hc) fun s p => ?_
  have l : s.val.length = g.count := p.length.trans (K.words _)
  have := s.property
  step as ⟨i, ei⟩
  step as ⟨u, eu, lu⟩
  exact k u (by scalar_tac) fun j hj => by rw [eu, rd_slice, if_pos (by scalar_tac), ← K.see_rd, p.inside _ (by omega)]
theorem group_spec (x g) (a count first step width : Usize) (hx : Holds ρ x g) (hp : g.planes = coords ρ) (ha : a.val + count.val ≤ g.count)
    (hs : 1 ≤ step.val) (hw : width.val ≤ degreeOf ρ) (hf : first.val + step.val * count.val < width.val + step.val) :
    Form.group P x a count first step width ⦃ r => (readPower ρ ty).group r (spaced g a.val count.val first.val step.val width.val) ⦄ := by
  rw [K.degree] at hw
  rw [K.coords] at hp
  unfold Form.group Form.group_loop
  refine spec_bind (zero_lanes K.onZ) fun z hz => spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_lanes K.onZ z)) fun v ⟨ev, lv⟩ => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec (Ln ty)) => r.val.length = width.val ∧ ∀ c t, rd (cell (wd (ZMod (size ρ))) c) r.val t =
    if c < k then ((spaced g a.val count.val first.val step.val width.val).val c t : ZMod (size ρ)) else 0) _ _ _ _ (by simp)
    ⟨lv, fun c t => by rw [ev, rd_replicate _ (hz c), if_neg (by simp)]⟩ ?_ ?_
  · rintro c it it' t hc e ⟨lt, hI⟩
    have hc : c.val < 8 := hc
    simp only [Form.group_loop.body, e, bind_tc_ok]
    refine spec_bind (lend_vec t) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    refine K.plane_part hx c a count (by omega) ha fun u lu hu => spec_bind (lay_spec (φ := wd (ZMod (size ρ))) s c u first step hc hs
      (by rw [lu, es, lt]; exact hf)) fun r ⟨lr, hr⟩ => (spec_ok _).2 ⟨_, rfl, by rw [eb, lr, es, lt], fun d j => ?_⟩
    rw [eb, hr, es, hI, lu]
    by_cases q : d = c.val
    · subst q
      simp only [spaced, true_and, lt_irrefl, if_false, Nat.lt_succ_self, if_true]
      split
      · rename_i w; exact hu _ w.2.2
      · simp
    · rw [if_neg fun w => q w.1]
      exact if_congr (by omega) rfl rfl
  · rintro it it' t e ⟨lt, hI⟩
    simp only [Form.group_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, K.group_iff.2 ⟨hw, lt, fun c hc j _ => by rw [hI, if_pos (by simpa using hc)]⟩⟩
theorem whole_spec (a g) (ha : (readPower ρ ty).group a g) : Form.whole P a ⦃ r => (readPower ρ ty).ten r (tensor ρ g) ⦄ := by
  obtain ⟨n, l, v⟩ := K.group_iff.1 ha
  unfold Form.whole
  refine spec_bind (to_mut _ _ (by simp; omega)) ?_
  rintro ⟨s, back⟩ ⟨ls, eb⟩
  refine spec_bind (copy_spec _ _ _ (by simpa using ls)) fun _ e => (spec_ok _).2 (K.ten_iff.2 fun c hc => K.ev_tensor (v c hc) fun t _ => ?_)
  rw [e, eb, deref_val, rd_setSlice _ _ _ _ (by simp; omega), rd_none K.none, l]
  simp
theorem point_spec (a g) (t : Usize) (ha : (readPower ρ ty).group a g) (ht : t.val < g.count) :
    Form.point P a t ⦃ r => AreValues ρ r (g.val · t.val) ⦄ := by
  obtain ⟨n, l, v⟩ := K.group_iff.1 ha
  unfold Form.point Form.point_loop
  refine spec_mono (put_loop (w64 (ZMod (size ρ))) (·.val) _ 0 (fun c => rd (cell (wd (ZMod (size ρ))) c) a.val t.val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h c hc => ⟨fun q => absurd q K.notQ, ?_⟩
  · intro i it it' s _ hi e _ _
    simp only [Form.point_loop.body, e, bind_tc_ok]
    refine spec_bind (get_vec (cell (wd (ZMod (size ρ))) i.val) a t (by omega)) fun p hp => ?_
    step with get_array (wd (ZMod (size ρ))) as ⟨u, hu⟩
    refine spec_bind (K.plain.wide u) fun w hw => ?_
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [← hp, cell, ← hu, w64, wd, num, num, hw]⟩
  · intro it it' s e
    simp [Form.point_loop.body, e]
  · rw [K.coords] at hc
    have lr : c < r.val.length := by rw [len_array]; exact hc
    have := h.2 c
    rw [if_pos (by simpa using hc), Nat.sub_zero, ← rd_get lr, v c hc _ ht] at this
    rw [getElem!_pos r.val c lr]
    exact this
theorem turned_turns (out : alloc.vec.Vec (Ln ty)) (g : Grid) (n : g.count ≤ 512) (l : out.val.length = g.count)
    (v : ∀ c < 8, ∀ t < g.count, rd (cell (wd (ZMod (size ρ))) c) out.val t = g.val c t) :
    check.ring.turned P.I out ⦃ r => (readPower ρ ty).turns r g ⦄ :=
  spec_mono (turned_spec K.onZ out l n (fun c d t => (turned ρ g c d t : ZMod (size ρ)))
    (fun d hd t ht => (v d hd t ht).trans (K.turned_zero g t hd).symm) fun c t _ hd => K.turned_succ g c t hd) fun _ h => K.turns_iff.2 ⟨n, h⟩
theorem turns_spec (a g) (ha : (readPower ρ ty).group a g) : Form.turns P a ⦃ r => (readPower ρ ty).turns r g ⦄ := by
  obtain ⟨n, l, v⟩ := K.group_iff.1 ha
  unfold Form.turns
  step as ⟨i, ei⟩
  have := @usize_big
  refine spec_bind (extend_spec' _ (clone_lanes K.onZ) _ _ (by simp [alloc.vec.Vec.with_capacity, deref_val])) fun out e => ?_
  have e' : out.val = a.val := by simpa [alloc.vec.Vec.with_capacity, deref_val] using e
  exact K.turned_turns out g (by omega) (e' ▸ l) (e' ▸ v)
theorem product_spec (a b o g h k) (ha : (readPower ρ ty).group a g) (hb : (readPower ρ ty).turns b h) (ho : (readPower ρ ty).group o k)
    (eh : h.count = g.count) (ek : k.count = g.count) : Form.product P a b o ⦃ r => (readPower ρ ty).group r (g.mul ρ h) ⦄ := by
  obtain ⟨n, la, va⟩ := K.group_iff.1 ha
  obtain ⟨-, lb, vb⟩ := K.turns_iff.1 hb
  have lo := (K.group_iff.1 ho).2.1
  rw [eh] at lb vb
  refine spec_mono (spec_all (n := 8) (P := fun d (r : alloc.vec.Vec (Ln ty)) => r.val.length = g.count ∧ ∀ t < g.count,
    rd (cell (wd (ZMod (size ρ))) d) r.val t = (g.mul ρ h).val d t) (by norm_num) fun d hd => ?_)
    fun _ h => K.group_iff.2 ⟨n, (h 0 (by norm_num)).1, fun c hc => (h c hc).2⟩
  unfold Form.product Form.product_loop
  refine spec_mono (put_loop (cell (wd (ZMod (size ρ))) d) (·.val) _ 0 (fun t => ((g.mul ρ h).val d t : ZMod (size ρ))) _ _ _ (by simp)
    (by simp; omega) ?_ ?_) fun r hr => ⟨by rw [hr.1, lo, ek], fun t ht => ?_⟩
  · intro t it it' s _ ht e ls _
    have ht : t.val < g.count := by rw [← la]; simpa using ht
    simp only [Form.product_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (point_product_spec K.onZ _ _ t (n := g.count) (by rw [deref_val, la]) (by rw [deref_val, lb]) ht) fun p hp => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, p, rfl, by simp [eb], ?_⟩
    have := K.turned_sum h t.val d fun c => g.val (0 * coords ρ + c) t.val
    rw [hp d hd, deref_val, deref_val, show (g.mul ρ h).val d t.val =
      coord ρ (elem ρ (fun c => g.val (0 * coords ρ + c) t.val) * h.point ρ 0 t.val) d from rfl, mul_comm, this]
    exact sum_congr rfl fun c hc => by rw [vb c (mem_range.1 hc) d hd _ ht, va c (mem_range.1 hc) _ ht, zero_mul, zero_add]
  · intro it it' s e
    simp [Form.product_loop.body, e]
  · rw [hr.2, if_pos (by simpa [la] using ht), Nat.sub_zero]
end Kind

end Refine.LargeEngine.Power

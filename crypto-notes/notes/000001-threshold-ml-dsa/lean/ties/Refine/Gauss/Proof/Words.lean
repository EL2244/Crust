import Refine.Gauss.Proof.Shape
/-! # One part, drawn from words that are bit planes -/
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-- The tables of one variance that fits l polynomials. -/
structure IsPlanes (s : gauss.Planes) (v : ℕ × ℕ) (l : ℕ) : Prop where
  fits : FitsPlanes v l
  one : WidthIs s.one (blk v.1 v.2)
  l_eq : s.l.val = l

theorem copy_spec (w : Slice U64) (work : sampler.Work) (n : Usize) (hn : n.val = w.val.length) (h : w.val.length ≤ 7616)
    (h0 : ∀ p : ℕ, (work.planes.val[p]!).val = 0) : sampler.sample_planes_loop ⟨0#usize, n⟩ w work
      ⦃ r => r.ties = work.ties ∧ ∀ p : ℕ, (r.planes.val[p]!).val = if p < w.val.length then (w.val[p]!).val else 0 ⦄ := by
  unfold sampler.sample_planes_loop
  refine range_loop _ w.val.length (fun i (r : sampler.Work) => r.ties = work.ties ∧
    ∀ p : ℕ, (r.planes.val[p]!).val = if p < i then (w.val[p]!).val else 0) _ _ work hn (by simp) ⟨rfl, fun p => h0 p⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [sampler.sample_planes_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with put_spec as ⟨a, ha⟩
    refine ⟨_, rfl, h1, fun p => ?_⟩
    dsimp only
    rw [ha]
    by_cases q : p = i.val
    · rw [if_pos q, if_pos (by omega), hx, q, getElem!_pos]
    · rw [if_neg q, h2]; exact if_congr (by omega) rfl rfl
  · rintro it s e h
    simp only [sampler.sample_planes_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem planes_core (w1 : width.Width) (w : Slice U64) (out : Slice Poly) (B : Blk) (l : ℕ) (h1 : WidthIs w1 B)
    (hl : out.val.length = l) (h15 : l ≤ 15) (hw : w.val.length = 48 * (4 * l) + 177 + 4 * l * B.m.sum) (fit : w.val.length ≤ 7616) :
    sampler.sample_planes w1 w out ⦃ r => r.2.val.length = l ∧ r.1 = fails l 0 (column w.val.length w.val) B B ∧
      ∀ j < l, ∀ c < 256, coeff r.2.val j c = first l 0 (column w.val.length w.val) B j c ⦄ := by
  unfold sampler.sample_planes
  step as ⟨L, eL⟩
  have eL : L.val = 4 * l := by rw [eL, ← hl]; simp
  refine spec_bind (copy_spec w _ _ (by simp) fit fun q => ?_) fun wk ⟨t, hX⟩ => ?_
  · by_cases hq : q < 7616
    · rw [repeat_at _ _ _ hq]; rfl
    · rw [getElem!_neg _ q (by rw [Array.property]; exact hq)]; rfl
  have e : column w.val.length w.val = plane wk.planes := by
    funext i p
    unfold column plane
    rw [hX]
    split_ifs with q <;> simp [q]
  rw [e]
  step as ⟨i2, e2⟩
  step as ⟨p, ep⟩
  refine spec_bind (part_spec wk w1 L 0#usize p out B (fun _ => 0) l h1 hl (by omega) (by simp; omega)
    (by omega) (by omega) fun i _ => by rw [t]; simp) ?_
  rintro ⟨wk', s1⟩ ⟨-, a2, a3, a4⟩
  dsimp only at a2 a3 a4
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨a2, ?_, fun j hj c hc => ?_⟩
  · rw [void_eq a3, fails]
    refine congrArg _ (funext fun i => ?_)
    rw [show 4 * (l + 0) = 4 * l + 0 from rfl, ties_sum, eL]
    simp
  · have := a4 j hj (⟨c / 64, by omega⟩, ⟨c % 64, by omega⟩)
    dsimp only at this
    rw [show 64 * (c / 64) + c % 64 = c by omega] at this
    rw [coeff, this, first, ep, e2, eL]
    simp

@[step] theorem planes_new_spec (v : U64 × U64) (l : Usize) (h : FitsPlanes (v.1.val, v.2.val) l.val) :
    Planes.new v l ⦃ s => IsPlanes s (v.1.val, v.2.val) l.val ⦄ := by
  obtain ⟨a, b⟩ := v
  obtain ⟨h1, h2, h3, h4⟩ := id h
  unfold Planes.new
  unfold words at h4
  dsimp only at h4 ⊢
  refine spec_bind (width_spec a b h1) fun w k => ?_
  have e : w.bits.val = (ladder a.val b.val).sum := k.bits
  rw [← e] at h4
  clear e
  simp only [core.ops.range.RangeInclusive.new, bind_tc_ok, contains_usize]
  step
  step as ⟨i2, g2⟩
  have g2 : i2.val = 192 := g2
  step as ⟨i3, g3⟩
  step as ⟨i4, g4⟩
  step as ⟨i5, g5⟩
  have : i5.val * w.bits.val = 4 * l.val * w.bits.val := by rw [g5]
  step as ⟨i6, g6⟩
  rw [g2] at g3
  step as ⟨i7, g7⟩
  unfold sampler.PLANES
  step
  exact ⟨h, k, rfl⟩
@[step] theorem planes_words_spec {s : gauss.Planes} {v : ℕ × ℕ} {l : ℕ} (h : IsPlanes s v l) :
    Planes.words s ⦃ n => n.val = words v l ⦄ := by
  have el := h.l_eq
  have e : s.one.bits.val = (ladder v.1 v.2).sum := h.one.bits
  obtain ⟨-, -, h3, h4⟩ := h.fits
  unfold words at h4 ⊢
  rw [← e] at h4 ⊢
  unfold Planes.words
  step as ⟨i, g0⟩
  have g0 : i.val = 192 := g0
  step as ⟨i1, g1⟩
  rw [g0] at g1
  step as ⟨i2, g2⟩
  step as ⟨i3, g3⟩
  have : i3.val * s.one.bits.val = 4 * l * s.one.bits.val := by rw [g3, el]
  step as ⟨i4, g4⟩
  step as ⟨n, g⟩
  omega
@[step] theorem planes_sample_spec {s : gauss.Planes} {v : ℕ × ℕ} {l : ℕ} (h : IsPlanes s v l) (w : Slice U64) (out : Slice Poly)
    (hw : words v l ≤ w.val.length) (ho : out.val.length = l) : Planes.sample s w out ⦃ r =>
      r.2.val.length = l ∧ r.1 = (!fails l 0 (column (words v l) w.val) (blk v.1 v.2) (blk v.1 v.2)) ∧ ∀ j < l, ∀ c < 256,
        coeff r.2.val j c = first l 0 (column (words v l) w.val) (blk v.1 v.2) j c ∧ |coeff r.2.val j c| ≤ bound v.1 v.2 ⦄ := by
  have := h.l_eq
  obtain ⟨a1, -, h3, h4⟩ := h.fits
  unfold Planes.sample
  refine spec_bind (planes_words_spec h) fun n hn => ?_
  step
  step
  refine spec_bind (planes_words_spec h) fun m hm => ?_
  step as ⟨u, hu, hu'⟩
  have lu : u.val.length = words v l := by rw [← hm]; simpa using hu'
  have e : column u.val.length u.val = column (words v l) w.val := by
    funext i p
    unfold column
    rw [lu]
    by_cases q : p < words v l
    · rw [hu]; simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hm, q]
    · simp [q]
  refine spec_bind (planes_core _ u out _ l h.one ho h3 (by rw [lu, blk_m]; rfl) (by omega)) ?_
  rintro ⟨b, x⟩ ⟨l1, e1, k1⟩
  dsimp only at l1 e1 k1
  rw [e] at e1 k1
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨l1, by rw [← e1]; cases b <;> rfl, fun j hj c hc => ⟨k1 j hj c hc, ?_⟩⟩
  rw [k1 j hj c hc]; exact lane_le a1 ..
end Refine.Gauss

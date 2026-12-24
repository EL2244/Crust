import Refine.GlazeLasting.Proof.Ring.Transform
/-! # flip, the groups of a vector, inner and adjoint -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin
variable {x : Slice zq.Zq} {n k : ℕ} {f F : ℕ → ZQ} {V : ring.Vectors} {a : List (List ZQ)}

theorem flip_pt [A : Arith.Laws] (h : Pt x.val n f) (hn : 256 ∣ n) (small : n ≤ 2 ^ 24) :
    ring.flip x ⦃ r => Pt r.val n fun m => if m % 256 = 0 then f (256 * (m / 256)) else -f (256 * (m / 256) + (256 - m % 256)) ⦄ := by
  have dv := degree_val; have := usize_big; have len := h.1
  unfold ring.flip ring.flip_loop
  step with zeros_spec as ⟨o, ho⟩
  generalize hF : (fun m => if m % 256 = 0 then f (256 * (m / 256)) else -f (256 * (m / 256) + (256 - m % 256))) = F
  refine range_loop _ n (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val n fun m => if m < j then F m else 0) _ _ _ (by simpa using len) (by simp)
    (by rw [ho, show x.len.val = n by simpa using len]; exact (Pt.replicate A.zero n).congr fun _ _ => by simp) ?_ ?_
  · rintro i it it' s hi e hs
    have := hs.1
    unfold ring.flip_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    rw [dv] at h1
    have : (if i1 = 0#usize then Slice.index_usize x i else do
        let i2 ← i + params.DEGREE
        let i3 ← i % params.DEGREE
        let i4 ← 2#usize * i3
        let i5 ← i2 - i4
        let z1 ← Slice.index_usize x i5
        zq.Zq.Insts.CoreOpsArithNegZq.neg z1) ⦃ z => IsZ z (F i.val) ⦄ := by
      subst hF
      split
      · next c =>
        have c : i1.val = 0 := by rw [c]; rfl
        step as ⟨z, hz⟩
        rw [if_pos (by omega), show 256 * (i.val / 256) = i.val by omega, hz, ← getElem!_pos x.val i.val (by omega)]
        exact h.2 _ hi
      · next c =>
        have c : i1.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        rw [dv] at h2 h3
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨z, hz⟩
        have := h.2 i5.val (by omega)
        rw [getElem!_pos x.val i5.val (by omega), ← hz] at this
        refine spec_mono (A.neg this) fun r hr => ?_
        rwa [if_neg (by omega), show 256 * (i.val / 256) + (256 - i.val % 256) = i5.val by omega]
    step with this as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    refine (hs.set i.val hz).congr fun m _ => ?_
    by_cases c : m = i.val
    · simp [c]
    · rw [if_neg c]; congr 1; apply propext; omega
  · rintro it s e hs
    unfold ring.flip_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => if_pos hm⟩

theorem group_spec (h : IsVectors V k a) (g j : Usize) (hg : g.val < 64) (hj : j.val < a.length) :
    ring.Vectors.at ⟨V.samples, V.rank, V.hat⟩ g j ⦃ s => All s.val k (2 ^ 27) fun u l => entry k a j.val u (4 * g.val + l) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := usize_big
  have b1 : g.val * a.length ≤ 63 * a.length := Nat.mul_le_mul_right _ (by omega)
  have b2 : (g.val * a.length + j.val + 1) * k ≤ 64 * a.length * k := Nat.mul_le_mul_right _ (by omega)
  have b3 : 64 * a.length * k ≤ 64 * 64 * 64 := Nat.mul_le_mul (by omega) h4
  rw [add_mul _ 1, one_mul] at b2
  unfold ring.Vectors.at
  dsimp only
  have e0 : g.val * V.samples.val = g.val * a.length := by rw [h1]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e : i1.val * V.rank.val = (g.val * a.length + j.val) * k := by rw [hi1, hi, h1, h2]
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨r, hr, _⟩
  rw [hr, ht, hs, e, h2]
  refine ⟨by simp [List.slice]; omega, fun u hu => ?_⟩
  rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; exact h6 _ hg _ hj _ hu

/-- The places of the groups below g are done, and those of group g in the elements below j. -/
def cols (F : ℕ → ZQ) (g j m : ℕ) : ZQ := if m % 256 < 4 * g ∨ (m % 256 < 4 * g + 4 ∧ m / 256 < j) then F m else 0
theorem cols_next {c g m : ℕ} (hm : m < 256 * c) : cols F g c m = cols F (g + 1) 0 m := by unfold cols; congr 1; apply propext; omega
variable [L : Quad.Laws]
theorem scatter_col {y w b} {g j : ℕ} (first : Usize) (h : Pt x.val n (cols F g j)) (hy : IsFour b y w) (hb : b ≤ 2 ^ 32) (hg : g < 64) (hj : j ≤ 64)
    (e : first.val = 256 * j + 4 * g) (hF : ∀ l < 4, F (256 * j + (4 * g + l)) = w l) :
    y.scatter x first 1#usize ⦃ r => Pt r.val n (cols F g (j + 1)) ⦄ := by
  have := usize_big
  have one : (1#usize).val = 1 := rfl
  refine scatter_pt h (hy.mono hb) first _ (by omega) (by omega) (fun l hl lt => ?_) fun m _ ne => ?_
  · rw [one, cols, if_pos (by omega), ← hF l hl]; congr 1; omega
  · rw [one] at ne
    have := ne 0; have := ne 1; have := ne 2; have := ne 3
    unfold cols; congr 1; apply propext; omega

theorem load_inner {here : Fours} (c g : Usize) (h : Pt x.val (256 * c.val) f) (hl : here.val.length = c.val) (hc : c.val ≤ 64) (hg : g.val < 64) :
    ring.Vectors.inner_loop0_loop0 ⟨0#usize, c⟩ x here g ⦃ r => All r.val c.val (2 ^ 27) fun u l => f (256 * u + (4 * g.val + l)) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big
  unfold ring.Vectors.inner_loop0_loop0
  refine range_loop _ c.val (fun j (s : Fours) => Upto s.val c.val (2 ^ 27) j fun u l => f (256 * u + (4 * g.val + l)))
    _ _ _ rfl (by simp) ⟨hl, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro u it it' s hu e hs
    have := hs.1
    unfold ring.Vectors.inner_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut]
    have m1 : params.DEGREE.val * u.val = 256 * u.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with at_pt h i2 (by omega) as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    exact hs.set hu (hy.congr fun l _ => by congr 1; omega)
  · rintro it s e hs
    unfold ring.Vectors.inner_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

theorem inner_row {here : Fours} {out : alloc.vec.Vec zq.Zq} {w} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hh : All here.val k (2 ^ 27) w)
    (h : Pt out.val (256 * a.length) (cols F g.val 0))
    (hF : ∀ j < a.length, ∀ l < 4, F (256 * j + (4 * g.val + l)) = ∑ u ∈ range k, entry k a j u (4 * g.val + l) * w u l) :
    ring.Vectors.inner_loop0_loop1 ⟨0#usize, V.samples⟩ V.samples V.rank V.hat out here g ⦃ r => Pt r.val (256 * a.length) (cols F (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1
  unfold ring.Vectors.inner_loop0_loop1
  refine range_loop _ a.length (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * a.length) (cols F g.val j)) _ _ _ hV.1 (by simp) h ?_ ?_
  · rintro j it it' s hj e hs
    unfold ring.Vectors.inner_loop0_loop1.body
    simp only [e, bind_tc_ok, secret_deref_mut, secret_deref, lift, alloc.vec.Vec.deref_mut]
    step with group_spec hV g j hg hj as ⟨p, hp⟩
    have l1 : p.length = k := hp.1
    step with L.products (w := w) p (alloc.vec.Vec.deref here) (by omega) (by rw [l1]; simp [Slice.length, hh.1]) hp.areFour
      (fun i hi => by rw [deref_val]; exact hh.2 i (by omega)) (by norm_num) as ⟨y, hy⟩
    have m1 : params.DEGREE.val * j.val = 256 * j.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with scatter_col (x := s.slice) i2 hs hy (by norm_num) hg (by omega) (by omega) (fun l hl => by rw [hF _ hj l hl, l1]) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold ring.Vectors.inner_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm⟩

variable [A : Arith.Laws]
theorem inner_pt (hV : IsVectors V k a) (h : Pt x.val (256 * k) f) :
    V.inner x ⦃ r => Pt r.val (256 * a.length) fun m => ∑ u ∈ range k, entry k a (m / 256) u (m % 256) * f (256 * u + m % 256) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  unfold ring.Vectors.inner
  have m1 : params.DEGREE.val * V.samples.val = 256 * a.length := by rw [dv, h1]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  simp only [secret_new, bind_tc_ok]
  step with fours_spec as ⟨q, hq⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  unfold ring.Vectors.inner_loop0
  generalize hF : (fun m => ∑ u ∈ range k, entry k a (m / 256) u (m % 256) * f (256 * u + m % 256)) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours) => Pt s.1.val (256 * a.length) (cols F g 0) ∧ s.2.val.length = k) _ _ _ hc (by simp)
    ⟨by rw [ho, hi, m1]; exact (Pt.replicate A.zero _).congr fun _ _ => by simp [cols], by simp [hq, h2]⟩ ?_ ?_
  · rintro g it it' ⟨s, p⟩ hg e ⟨hs, hp⟩
    unfold ring.Vectors.inner_loop0.body
    simp only [e, bind_tc_ok]
    step with load_inner V.rank g (h2 ▸ h) (hp.trans h2.symm) (by omega) hg as ⟨p1, hp1⟩
    rw [h2] at hp1
    step with inner_row hV g hg hp1 hs (fun j _ l hl => by
      rw [← hF]; dsimp only
      rw [show (256 * j + (4 * g.val + l)) / 256 = j by omega, show (256 * j + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hp1.1⟩
  · rintro it ⟨s, p⟩ e ⟨hs, hp⟩
    unfold ring.Vectors.inner_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩
end Refine.GlazeLasting.Ring

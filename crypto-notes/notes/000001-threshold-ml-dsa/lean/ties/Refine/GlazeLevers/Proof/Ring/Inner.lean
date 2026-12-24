import Refine.GlazeLevers.Proof.Ring.Same
/-! # The groups of a vector, and inner -/
set_option maxRecDepth 20000
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring
variable {x : Slice zq.Zq} {n k : ℕ} {f F : ℕ → ZQ} {V : glaze_lasting_levers.ring.Vectors} {a : List (List ZQ)}

theorem group_spec (h : IsVectors V k a) (g j : Usize) (hg : g.val < 64) (hj : j.val < a.length) :
    glaze_lasting_levers.ring.Vectors.at ⟨V.samples, V.rank, V.hat⟩ g j ⦃ s => All s.val k (2 ^ 27) fun u l => entry k a j.val u (4 * g.val + l) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := usize_big
  have b1 : g.val * a.length ≤ 63 * a.length := Nat.mul_le_mul_right _ (by omega)
  have b2 : (g.val * a.length + j.val + 1) * k ≤ 64 * a.length * k := Nat.mul_le_mul_right _ (by omega)
  have b3 : 64 * a.length * k ≤ 64 * 256 * 64 := Nat.mul_le_mul (by omega) h4
  rw [add_mul _ 1, one_mul] at b2
  unfold glaze_lasting_levers.ring.Vectors.at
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

variable [L : Quad.Laws]
theorem scatter_col {y w b} {g j : ℕ} (first : Usize) (h : Pt x.val n (cols F g j)) (hy : IsFour b y w) (hb : b ≤ 2 ^ 32) (hg : g < 64) (hj : j ≤ 2 ^ 16)
    (e : first.val = 256 * j + 4 * g) (hF : ∀ l < 4, F (256 * j + (4 * g + l)) = w l) :
    y.scatter x first 1#usize ⦃ r => Pt r.val n (cols F g (j + 1)) ⦄ := by
  have := usize_big
  have one : (1#usize).val = 1 := rfl
  refine scatter_pt h (hy.mono hb) first _ (by omega) (by omega) (fun l hl lt => ?_) fun m _ ne => ?_
  · rw [one, cols, if_pos (by omega), ← hF l hl]; congr 1; omega
  · rw [one] at ne
    have := ne 0; have := ne 1; have := ne 2; have := ne 3
    unfold cols; congr 1; apply propext; omega

theorem load_inner {here : Fours} (c g : Usize) (h : Pt x.val (256 * c.val) f) (hl : here.val.length = c.val) (hc : c.val ≤ 256) (hg : g.val < 64) :
    glaze_lasting_levers.ring.Vectors.inner_loop0_loop0 ⟨0#usize, c⟩ x here g ⦃ r => All r.val c.val (2 ^ 27) fun u l => f (256 * u + (4 * g.val + l)) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big
  unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop0
  refine range_loop _ c.val (fun j (s : Fours) => Upto s.val c.val (2 ^ 27) j fun u l => f (256 * u + (4 * g.val + l)))
    _ _ _ rfl (by simp) ⟨hl, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro u it it' s hu e hs
    have := hs.1
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut]
    have m1 : glaze_lasting_samples.params.DEGREE.val * u.val = 256 * u.val := by rw [dv]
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
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

theorem inner_row {here : Fours} {out : alloc.vec.Vec zq.Zq} {w} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hh : All here.val k (2 ^ 27) w)
    (h : Pt out.val (256 * a.length) (cols F g.val 0))
    (hF : ∀ j < a.length, ∀ l < 4, F (256 * j + (4 * g.val + l)) = ∑ u ∈ range k, entry k a j u (4 * g.val + l) * w u l) :
    glaze_lasting_levers.ring.Vectors.inner_loop0_loop1 ⟨0#usize, V.samples⟩ V.samples V.rank V.hat out here g ⦃ r => Pt r.val (256 * a.length) (cols F (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1
  unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop1
  refine range_loop _ a.length (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * a.length) (cols F g.val j)) _ _ _ hV.1 (by simp) h ?_ ?_
  · rintro j it it' s hj e hs
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop1.body
    simp only [e, bind_tc_ok, secret_deref_mut, secret_deref, lift, alloc.vec.Vec.deref_mut]
    step with group_spec hV g j hg hj as ⟨p, hp⟩
    have l1 : p.length = k := hp.1
    step with L.products (w := w) p (alloc.vec.Vec.deref here) (by omega) (by rw [l1]; simp [Slice.length, hh.1]) hp.areFour
      (fun i hi => by rw [deref_val]; exact hh.2 i (by omega)) (by norm_num) as ⟨y, hy⟩
    have m1 : glaze_lasting_samples.params.DEGREE.val * j.val = 256 * j.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with scatter_col (x := s.slice) i2 hs hy (by norm_num) hg (by omega) (by omega) (fun l hl => by rw [hF _ hj l hl, l1]) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm⟩

variable [A : Arith.Laws]
theorem inner_pt (hV : IsVectors V k a) (h : Pt x.val (256 * k) f) :
    V.inner x ⦃ r => Pt r.val (256 * a.length) fun m => ∑ u ∈ range k, entry k a (m / 256) u (m % 256) * f (256 * u + m % 256) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  unfold glaze_lasting_levers.ring.Vectors.inner
  have m1 : glaze_lasting_samples.params.DEGREE.val * V.samples.val = 256 * a.length := by rw [dv, h1]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  simp only [secret_new, bind_tc_ok]
  step with fours_spec as ⟨q, hq⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  unfold glaze_lasting_levers.ring.Vectors.inner_loop0
  generalize hF : (fun m => ∑ u ∈ range k, entry k a (m / 256) u (m % 256) * f (256 * u + m % 256)) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours) => Pt s.1.val (256 * a.length) (cols F g 0) ∧ s.2.val.length = k) _ _ _ hc (by simp)
    ⟨by rw [ho, hi, m1]; exact (Pt.replicate A.zero _).congr fun _ _ => by simp [cols], by simp [hq, h2]⟩ ?_ ?_
  · rintro g it it' ⟨s, p⟩ hg e ⟨hs, hp⟩
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0.body
    simp only [e, bind_tc_ok]
    step with load_inner V.rank g (h2 ▸ h) (hp.trans h2.symm) (by omega) hg as ⟨p1, hp1⟩
    rw [h2] at hp1
    step with inner_row hV g hg hp1 hs (fun j _ l hl => by
      rw [← hF]; dsimp only
      rw [show (256 * j + (4 * g.val + l)) / 256 = j by omega, show (256 * j + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hp1.1⟩
  · rintro it ⟨s, p⟩ e ⟨hs, hp⟩
    unfold glaze_lasting_levers.ring.Vectors.inner_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩
end Refine.GlazeLevers.Ring

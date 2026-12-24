import Refine.GlazeLasting.Proof.Ring.Inner
/-! # adjoint -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin
variable {n k : ℕ} {f F : ℕ → ZQ} {V : ring.Vectors} {a : List (List ZQ)} [L : Quad.Laws]

theorem load_adjoint {x : alloc.vec.Vec zq.Zq} {here : Fours} (c g : Usize) (h : Pt x.val (256 * c.val) f) (hl : here.val.length = c.val) (hc : c.val ≤ 64)
    (hg : g.val < 64) : ring.Vectors.adjoint_loop0_loop0 ⟨0#usize, c⟩ x here g ⦃ r => All r.val c.val (2 ^ 27) fun u l => f (256 * u + (4 * g.val + l)) ⦄ := by
  rw [show ring.Vectors.adjoint_loop0_loop0 ⟨0#usize, c⟩ x here g = ring.Vectors.inner_loop0_loop0 ⟨0#usize, c⟩ (alloc.vec.Vec.deref x) here g by
    unfold ring.Vectors.adjoint_loop0_loop0 ring.Vectors.inner_loop0_loop0 ring.Vectors.adjoint_loop0_loop0.body ring.Vectors.inner_loop0_loop0.body
    simp only [secret_deref_mut, bind_tc_ok]; rfl]
  exact load_inner c g (by rwa [deref_val]) hl hc hg

theorem adjoint_sum {here : Fours} {w} (hV : IsVectors V k a) (g u : Usize) (hg : g.val < 64) (hu : u.val < k) (hh : All here.val a.length (2 ^ 27) w) :
    ring.Vectors.adjoint_loop0_loop1_loop0 ⟨0#usize, V.samples⟩ V.samples V.rank V.hat here g u zq.four.Sums.ZERO ⦃ s =>
      IsSums (a.length * (5 * 2 ^ 27 * 2 ^ 27)) s fun l => ∑ j ∈ range a.length, w j l * entry k a j u.val (4 * g.val + l) ⦄ := by
  have := hV.2.2.1; have := hh.1
  unfold ring.Vectors.adjoint_loop0_loop1_loop0
  refine range_loop _ a.length (fun j (s : zq.four.Sums) => IsSums (j * (5 * 2 ^ 27 * 2 ^ 27)) s fun l => ∑ j ∈ range j, w j l * entry k a j u.val (4 * g.val + l))
    _ _ _ hV.1 (by simp) (by rw [show (0#usize).val = 0 from rfl, zero_mul]; exact L.sums_zero.congr fun _ _ => by simp) ?_ ?_
  · rintro j it it' s hj e hs
    unfold ring.Vectors.adjoint_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with group_spec hV g j hg hj as ⟨p, hp⟩
    have := hp.1
    step as ⟨z, hz⟩
    step with L.add_product hs (hy ▸ hh.get _) (hz ▸ hp.get _) (by omega) as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [add_mul, one_mul]
    exact ht.congr fun l _ => (sum_range_succ _ _).symm
  · rintro it s e hs
    unfold ring.Vectors.adjoint_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

theorem adjoint_row {here : Fours} {out : alloc.vec.Vec zq.Zq} {w} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hh : All here.val a.length (2 ^ 27) w)
    (h : Pt out.val (256 * k) (cols F g.val 0))
    (hF : ∀ u < k, ∀ l < 4, F (256 * u + (4 * g.val + l)) = ∑ j ∈ range a.length, w j l * entry k a j u (4 * g.val + l)) :
    ring.Vectors.adjoint_loop0_loop1 ⟨0#usize, V.rank⟩ V.samples V.rank V.hat out here g ⦃ r => Pt r.val (256 * k) (cols F (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1
  unfold ring.Vectors.adjoint_loop0_loop1
  refine range_loop _ k (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * k) (cols F g.val j)) _ _ _ hV.2.1 (by simp) h ?_ ?_
  · rintro u it it' s hu e hs
    unfold ring.Vectors.adjoint_loop0_loop1.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with adjoint_sum hV g u hg hu hh as ⟨t, ht⟩
    step with L.reduce ht (by omega) as ⟨y, hy⟩
    have m1 : params.DEGREE.val * u.val = 256 * u.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with scatter_col (x := s.slice) i2 hs hy (by norm_num) hg (by omega) (by omega) (hF _ hu) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold ring.Vectors.adjoint_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm⟩

theorem adjoint_all {x out : alloc.vec.Vec zq.Zq} {here : Fours} (hV : IsVectors V k a) (c : Usize) (hc : c.val = 64) (h : Pt x.val (256 * a.length) f)
    (ho : Pt out.val (256 * k) fun _ => 0) (hh : here.val.length = a.length) :
    ring.Vectors.adjoint_loop0 ⟨0#usize, c⟩ V.samples V.rank V.hat x out here ⦃ r =>
      Pt r.val (256 * k) fun m => ∑ j ∈ range a.length, f (256 * j + m % 256) * entry k a j (m / 256) (m % 256) ⦄ := by
  have := hV.2.2.1; have h1 := hV.1
  unfold ring.Vectors.adjoint_loop0
  generalize hF : (fun m => ∑ j ∈ range a.length, f (256 * j + m % 256) * entry k a j (m / 256) (m % 256)) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours) => Pt s.1.val (256 * k) (cols F g 0) ∧ s.2.val.length = a.length) _ _ _ hc (by simp)
    ⟨ho.congr fun _ _ => by simp [cols], hh⟩ ?_ ?_
  · rintro g it it' ⟨s, p⟩ hg e ⟨hs, hp⟩
    unfold ring.Vectors.adjoint_loop0.body
    simp only [e, bind_tc_ok]
    step with load_adjoint V.samples g (h1 ▸ h) (hp.trans h1.symm) (by omega) hg as ⟨p1, hp1⟩
    rw [h1] at hp1
    step with adjoint_row hV g hg hp1 hs (fun j _ l hl => by
      rw [← hF]; dsimp only
      rw [show (256 * j + (4 * g.val + l)) / 256 = j by omega, show (256 * j + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hp1.1⟩
  · rintro it ⟨s, p⟩ e ⟨hs, hp⟩
    unfold ring.Vectors.adjoint_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩

omit L in
theorem Pt.each {x : List zq.Zq} {g : ℕ → ℕ → ZQ} (h : Pt x n fun m => g (m / 256) (m % 256)) : AreZ x (each n g) := h.areZ
omit L in
theorem each_len {α : Type} (g : ℕ → ℕ → α) : (each n g).length = n := by simp [each]
variable [A : Arith.Laws] {v : List ZQ}
omit L in
theorem flip_list {x : Slice zq.Zq} (h : AreZ x.val v) (hn : 256 ∣ v.length) (small : v.length ≤ 2 ^ 24) : ring.flip x ⦃ r => AreZ r.val (flip v) ⦄ :=
  spec_mono (flip_pt h.pt hn small) fun _ hr => Pt.each hr
theorem forward_list {x : Slice zq.Zq} (h : AreZ x.val v) (hn : 256 ∣ v.length) (small : v.length ≤ 2 ^ 24) : ring.forward x ⦃ r => AreZ r.val (forward v) ⦄ :=
  spec_mono (forward_pt h.pt hn small) fun _ hr => Pt.each (g := fun j i => ∑ u ∈ range 256, v[256 * j + u]! * root i ^ u) hr
theorem backward_list {x : Slice zq.Zq} (h : AreZ x.val v) (hn : 256 ∣ v.length) (small : v.length ≤ 2 ^ 24) : ring.backward x ⦃ r => AreZ r.val (backward v) ⦄ :=
  spec_mono (backward_pt h.pt hn small) fun _ hr => Pt.each (g := fun j u => (∑ i ∈ range 256, v[256 * j + i]! / root i ^ u) / 256) hr

theorem adjoint_list {x : Slice zq.Zq} (hV : IsVectors V k a) (h : AreZ x.val v) (hn : v.length = 256 * a.length) :
    V.adjoint x ⦃ r => AreZ r.val (text.adjoint k a v) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  unfold ring.Vectors.adjoint
  step with flip_list h (by omega) (by omega) as ⟨t, ht⟩
  have m1 : params.DEGREE.val * V.rank.val = 256 * k := by rw [dv, h2]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  step with fours_spec as ⟨q, hq⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have l1 : (flip v).length = 256 * a.length := (each_len _).trans hn
  step with forward_list (x := t.slice) ht (by omega) (by omega) as ⟨s, hs⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  have l2 : (forward (flip v)).length = 256 * a.length := (each_len _).trans l1
  step with adjoint_all (x := ⟨s⟩) (out := o) (here := q) hV c hc (l2 ▸ hs.pt) (by rw [ho, hi, m1]; exact Pt.replicate A.zero _) (by simp [hq, h1]) as ⟨r, hr⟩
  have hr' := Pt.each (g := fun u i => ∑ j ∈ range a.length, (forward (flip v))[256 * j + i]! * entry k a j u i) hr
  step with backward_list (x := r.slice) hr' (by rw [each_len]; omega) (by rw [each_len]; omega) as ⟨b, hb⟩
  exact flip_list (x := alloc.vec.Vec.deref ⟨b⟩) (by rw [deref_val]; exact hb) (by rw [backward, each_len, each_len]; omega) (by rw [backward, each_len, each_len]; omega)
end Refine.GlazeLasting.Ring

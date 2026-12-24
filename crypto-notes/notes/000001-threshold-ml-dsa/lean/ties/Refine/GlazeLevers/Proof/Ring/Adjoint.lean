import Refine.GlazeLevers.Proof.Ring.Inner
/-! # adjoint, in runs of 64 samples -/
set_option maxRecDepth 20000
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring
variable {n k : ℕ} {f F : ℕ → ZQ} {V : glaze_lasting_levers.ring.Vectors} {a : List (List ZQ)} [L : Quad.Laws]

theorem load_adjoint {x : alloc.vec.Vec zq.Zq} {here : Fours} (c g : Usize) (h : Pt x.val (256 * c.val) f) (hl : here.val.length = c.val) (hc : c.val ≤ 256)
    (hg : g.val < 64) : glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0 ⟨0#usize, c⟩ x here g ⦃ r =>
      All r.val c.val (2 ^ 27) fun u l => f (256 * u + (4 * g.val + l)) ⦄ := by
  rw [show glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0 ⟨0#usize, c⟩ x here g =
      glaze_lasting_levers.ring.Vectors.inner_loop0_loop0 ⟨0#usize, c⟩ (alloc.vec.Vec.deref x) here g by
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0 glaze_lasting_levers.ring.Vectors.inner_loop0_loop0
      glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0.body glaze_lasting_levers.ring.Vectors.inner_loop0_loop0.body
    simp only [secret_deref_mut, bind_tc_ok]; rfl]
  exact load_inner c g (by rwa [deref_val]) hl hc hg

/-- The terms below m, with zero past the last sample. -/
def part (t : ℕ → ℕ → ZQ) (s m l : ℕ) : ZQ := ∑ j ∈ range m, if j < s then t j l else 0
theorem run_sum {here : Fours} {w} (hV : IsVectors V k a) (g u lo hi : Usize) (hg : g.val < 64) (hu : u.val < k) (hh : All here.val a.length (2 ^ 27) w)
    (e : hi.val = lo.val + 64) : glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0 ⟨lo, hi⟩ V.samples V.rank V.hat here g u zq.four.Sums.ZERO ⦃ s =>
      IsSums (64 * (5 * 2 ^ 27 * 2 ^ 27)) s fun l => part (fun j l => w j l * entry k a j u.val (4 * g.val + l)) a.length hi.val l -
        part (fun j l => w j l * entry k a j u.val (4 * g.val + l)) a.length lo.val l ⦄ := by
  have := hh.1; have h1 := hV.1
  generalize ht : (fun j l => w j l * entry k a j u.val (4 * g.val + l)) = t
  unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0
  refine range_loop _ hi.val (fun j (s : zq.four.Sums) => lo.val ≤ j ∧ ∃ B ≤ (j - lo.val) * (5 * 2 ^ 27 * 2 ^ 27),
    IsSums B s fun l => part t a.length j l - part t a.length lo.val l) _ _ _ rfl (by simp; omega)
    ⟨le_rfl, 0, by simp, L.sums_zero.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro j it it' s hj e' ⟨h0, B, hB, hs⟩
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    split
    · next lt =>
      have lt : j.val < a.length := h1 ▸ lt
      step as ⟨y, hy⟩
      step with group_spec hV g j hg lt as ⟨p, hp⟩
      have := hp.1
      step as ⟨z, hz⟩
      step with L.add_product hs (hy ▸ hh.get _) (hz ▸ hp.get _) (by omega) as ⟨r, hr⟩
      refine ⟨_, rfl, by omega, _, by omega, hr.congr fun l _ => ?_⟩
      rw [part, part, part, sum_range_succ, if_pos lt, ← ht]; ring
    · next ge =>
      have ge : ¬ j.val < a.length := h1 ▸ ge
      refine spec_ok _ |>.2 ⟨_, rfl, by omega, B, hB.trans (Nat.mul_le_mul_right _ (by omega)), hs.congr fun l _ => ?_⟩
      rw [part, part, part, sum_range_succ, if_neg ge, add_zero]
  · rintro it s e' ⟨_, B, hB, hs⟩
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, fun l hl => ⟨fun i hi => ((hs l hl).1 i hi).trans (hB.trans (by rw [e, Nat.add_sub_cancel_left])), (hs l hl).2⟩⟩

omit L in
theorem add_four [A : Arith.Laws] {out : alloc.vec.Vec zq.Zq} {p : Std.Array zq.Zq 4#usize} {w : ℕ → ZQ} (g u : Usize) (hg : g.val < 64) (hu : u.val < k) (hk : k ≤ 64)
    (h : Pt out.val (256 * k) f) (hp : ∀ l < 4, IsZ p.val[l]! (w l)) :
    glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1 ⟨0#usize, zq.four.LANES⟩ out g u p ⦃ r => Pt r.val (256 * k) fun m =>
      if 256 * u.val + 4 * g.val ≤ m ∧ m < 256 * u.val + 4 * g.val + 4 then f m + w (m - (256 * u.val + 4 * g.val)) else f m ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big
  unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1
  refine range_loop _ 4 (fun l (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * k) fun m =>
    if 256 * u.val + 4 * g.val ≤ m ∧ m < 256 * u.val + 4 * g.val + l then f m + w (m - (256 * u.val + 4 * g.val)) else f m) _ _ _ lv (by simp)
    (h.congr fun m _ => by rw [if_neg (by simp)]) ?_ ?_
  · rintro l it it' s hl e hs
    have := hs.1
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1.body
    simp only [e, bind_tc_ok]
    have m1 : glaze_lasting_samples.params.DEGREE.val * u.val = 256 * u.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨z, back, hz, hb⟩
    step as ⟨y, hy⟩
    have a1 := hs.2 i3.val (by omega)
    dsimp only at a1
    rw [if_neg (by omega), getElem!_pos s.val i3.val (by omega), ← hz] at a1
    have a2 := hp l.val hl
    rw [getElem!_pos p.val l.val (by simpa using hl), ← hy] at a2
    step with A.add_assign a1 a2 as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    refine (hs.set i3.val hr).congr fun m _ => ?_
    by_cases c : m = i3.val
    · rw [if_pos c, if_pos (by omega), c]; congr 2; omega
    · rw [if_neg c]; congr 1; apply propext; omega
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

variable [A : Arith.Laws]
theorem all_runs {here : Fours} {out : alloc.vec.Vec zq.Zq} {w} (hV : IsVectors V k a) (g u c : Usize) (hg : g.val < 64) (hu : u.val < k)
    (hc : c.val = (a.length + 63) / 64) (hh : All here.val a.length (2 ^ 27) w) (h : Pt out.val (256 * k) (cols F g.val u.val))
    (hF : ∀ l < 4, F (256 * u.val + (4 * g.val + l)) = ∑ j ∈ range a.length, w j l * entry k a j u.val (4 * g.val + l)) :
    glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0 ⟨0#usize, c⟩ V.samples V.rank V.hat out here g u ⦃ r => Pt r.val (256 * k) (cols F g.val (u.val + 1)) ⦄ := by
  have := usize_big; have := hV.2.2.1; have hk := hV.2.2.2.1
  have rv : glaze_lasting_levers.ring.RUN.val = 64 := by unfold glaze_lasting_levers.ring.RUN; rfl
  unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0
  refine range_loop _ c.val (fun r (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * k) fun m => if 256 * u.val + 4 * g.val ≤ m ∧ m < 256 * u.val + 4 * g.val + 4 then
    part (fun j l => w j l * entry k a j u.val (4 * g.val + l)) a.length (64 * r) (m - (256 * u.val + 4 * g.val)) else cols F g.val u.val m) _ _ _ rfl (by simp)
    (h.congr fun m _ => ?_) ?_ ?_
  · split_ifs with d
    · rw [cols, if_neg (by omega)]; simp [part]
    · rfl
  · rintro r it it' s hr e hs
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    have m1 : glaze_lasting_levers.ring.RUN.val * r.val = 64 * r.val := by rw [rv]
    step as ⟨lo, hlo⟩
    step as ⟨r1, hr1⟩
    have m2 : glaze_lasting_levers.ring.RUN.val * r1.val = 64 * r.val + 64 := by rw [rv, hr1]; ring
    step as ⟨hi, hhi⟩
    step with run_sum hV g u lo hi hg hu hh (by omega) as ⟨t, ht⟩
    step with L.reduce ht (by norm_num) as ⟨y, hy⟩
    step with L.residues (hy.mono (by norm_num)) as ⟨p, hp⟩
    step with add_four g u hg hu hk hs hp as ⟨o, ho⟩
    refine ⟨_, rfl, ho.congr fun m _ => ?_⟩
    split_ifs with d
    · rw [hlo, hhi, m1, m2, show 64 * (r.val + 1) = 64 * r.val + 64 by ring]; ring
    · rfl
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => ?_⟩
    split_ifs with d
    · obtain ⟨l, rfl⟩ : ∃ l, m = 256 * u.val + (4 * g.val + l) := ⟨m - (256 * u.val + 4 * g.val), by omega⟩
      rw [cols, if_pos (by omega), hF l (by omega), show 256 * u.val + (4 * g.val + l) - (256 * u.val + 4 * g.val) = l by omega, part, ← sum_filter]
      exact sum_congr (by ext j; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
    · unfold cols; congr 1; apply propext; omega

theorem adjoint_row {here : Fours} {out : alloc.vec.Vec zq.Zq} {w} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hh : All here.val a.length (2 ^ 27) w)
    (h : Pt out.val (256 * k) (cols F g.val 0))
    (hF : ∀ u < k, ∀ l < 4, F (256 * u + (4 * g.val + l)) = ∑ j ∈ range a.length, w j l * entry k a j u (4 * g.val + l)) :
    glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1 ⟨0#usize, V.rank⟩ V.samples V.rank V.hat out here g ⦃ r => Pt r.val (256 * k) (cols F (g.val + 1) 0) ⦄ := by
  have := usize_big; have := hV.2.2.1; have h1 := hV.1
  have rv : glaze_lasting_levers.ring.RUN.val = 64 := by unfold glaze_lasting_levers.ring.RUN; rfl
  unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1
  refine range_loop _ k (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * k) (cols F g.val j)) _ _ _ hV.2.1 (by simp) h ?_ ?_
  · rintro u it it' s hu e hs
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨c, hc⟩
    rw [rv, h1] at hc
    step with all_runs hV g u c hg hu (by omega) hh hs (hF _ hu) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm⟩

theorem adjoint_all {x out : alloc.vec.Vec zq.Zq} {here : Fours} (hV : IsVectors V k a) (c : Usize) (hc : c.val = 64) (h : Pt x.val (256 * a.length) f)
    (ho : Pt out.val (256 * k) fun _ => 0) (hh : here.val.length = a.length) :
    glaze_lasting_levers.ring.Vectors.adjoint_loop0 ⟨0#usize, c⟩ V.samples V.rank V.hat x out here ⦃ r =>
      Pt r.val (256 * k) fun m => ∑ j ∈ range a.length, f (256 * j + m % 256) * entry k a j (m / 256) (m % 256) ⦄ := by
  have := hV.2.2.1; have h1 := hV.1
  unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0
  generalize hF : (fun m => ∑ j ∈ range a.length, f (256 * j + m % 256) * entry k a j (m / 256) (m % 256)) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours) => Pt s.1.val (256 * k) (cols F g 0) ∧ s.2.val.length = a.length) _ _ _ hc (by simp)
    ⟨ho.congr fun _ _ => by simp [cols], hh⟩ ?_ ?_
  · rintro g it it' ⟨s, p⟩ hg e ⟨hs, hp⟩
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0.body
    simp only [e, bind_tc_ok]
    step with load_adjoint V.samples g (h1 ▸ h) (hp.trans h1.symm) (by omega) hg as ⟨p1, hp1⟩
    rw [h1] at hp1
    step with adjoint_row hV g hg hp1 hs (fun j _ l hl => by
      rw [← hF]; dsimp only
      rw [show (256 * j + (4 * g.val + l)) / 256 = j by omega, show (256 * j + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hp1.1⟩
  · rintro it ⟨s, p⟩ e ⟨hs, hp⟩
    unfold glaze_lasting_levers.ring.Vectors.adjoint_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩

theorem adjoint_list {v : List ZQ} {x : Slice zq.Zq} (hV : IsVectors V k a) (h : AreZ x.val v) (hn : v.length = 256 * a.length) :
    V.adjoint x ⦃ r => AreZ r.val (text.adjoint k a v) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  unfold glaze_lasting_levers.ring.Vectors.adjoint
  rw [flip_eq, forward_eq, backward_eq]
  step with flip_list h (by omega) (by omega) as ⟨t, ht⟩
  have m1 : glaze_lasting_samples.params.DEGREE.val * V.rank.val = 256 * k := by rw [dv, h2]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  step with fours_spec as ⟨q, hq⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have l1 : (GlazeLasting.Ring.flip v).length = 256 * a.length := (each_len _).trans hn
  step with forward_list (x := t.slice) ht (by omega) (by omega) as ⟨s, hs⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  have l2 : (forward (GlazeLasting.Ring.flip v)).length = 256 * a.length := (each_len _).trans l1
  step with adjoint_all (x := ⟨s⟩) (out := o) (here := q) hV c hc (l2 ▸ hs.pt) (by rw [ho, hi, m1]; exact Pt.replicate A.zero _) (by simp [hq, h1]) as ⟨r, hr⟩
  have hr' := GlazeLasting.Ring.Pt.each (g := fun u i => ∑ j ∈ range a.length, (forward (GlazeLasting.Ring.flip v))[256 * j + i]! * entry k a j u i) hr
  step with backward_list (x := r.slice) hr' (by rw [each_len]; omega) (by rw [each_len]; omega) as ⟨b, hb⟩
  exact flip_list (x := alloc.vec.Vec.deref ⟨b⟩) (by rw [deref_val]; exact hb) (by rw [backward, each_len, each_len]; omega) (by rw [backward, each_len, each_len]; omega)
end Refine.GlazeLevers.Ring

import Refine.GlazeLasting.Proof.Ring.Layers
import Refine.GlazeLasting.Proof.Ring.Consts
/-! # forward and backward -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.Moulin.Slots
variable [L : Quad.Laws] {x : Slice zq.Zq} {four : Fours} {n : ℕ} {f F : ℕ → ZQ}

theorem gather_all (g : Usize) (h : Pt x.val n f) (hl : four.val.length = 256) (fit : 1024 * g.val < 2 ^ 24) :
    ring.forward_loop0_loop0 ⟨0#usize, params.DEGREE⟩ x four g ⦃ r =>
      All r.val 256 (2 ^ 27) fun i l => if 1024 * g.val + i + 256 * l < n then f (1024 * g.val + i + 256 * l) else 0 ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big
  unfold ring.forward_loop0_loop0
  refine range_loop _ 256 (fun k (s : Fours) => Upto s.val 256 (2 ^ 27) k fun i l => if 1024 * g.val + i + 256 * l < n then f (1024 * g.val + i + 256 * l) else 0)
    _ _ _ dv (by simp) ⟨hl, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro i it it' s hi e hs
    have := hs.1
    unfold ring.forward_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut]
    have m1 : zq.four.LANES.val * params.DEGREE.val = 1024 := by rw [dv, lv]
    step as ⟨i1, h1⟩
    have m2 : i1.val * g.val = 1024 * g.val := by rw [h1, m1]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with gather_pt h i3 params.DEGREE (by omega) as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    exact hs.set hi (by rw [dv, show i3.val = 1024 * g.val + i.val by omega] at hy; exact hy)
  · rintro it s e hs
    unfold ring.forward_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

/-- The groups of g are done, and of group g the places below i of each element. -/
def upTo (F f : ℕ → ZQ) (g i m : ℕ) : ZQ := if m < 1024 * g ∨ (m < 1024 * g + 1024 ∧ m % 256 < i) then F m else f m
omit L in
theorem upTo_next (g m : ℕ) : upTo F f g 256 m = upTo F f (g + 1) 0 m := by
  unfold upTo; congr 1; apply propext; omega
theorem scatter_one {y w} (g i first : Usize) (h : Pt x.val n (upTo F f g.val i.val)) (hy : IsFour (2 ^ 32) y w) (hi : i.val < 256)
    (fit : 1024 * g.val < 2 ^ 24) (e : first.val = 1024 * g.val + i.val) (hF : ∀ l < 4, first.val + 256 * l < n → F (first.val + 256 * l) = w l) :
    y.scatter x first params.DEGREE ⦃ r => Pt r.val n (upTo F f g.val (i.val + 1)) ⦄ := by
  have dv := degree_val; have := usize_big
  refine scatter_pt h hy first _ (by omega) (by omega) (fun l hl lt => ?_) fun m _ ne => ?_
  · rw [dv] at lt ⊢; rw [upTo, if_pos (by omega), hF l hl lt]
  · rw [dv] at ne
    have := ne 0; have := ne 1; have := ne 2; have := ne 3
    unfold upTo; congr 1; apply propext; omega

theorem scatter_forward {W} (g : Usize) (h : Pt x.val n (upTo F f g.val 0)) (hw : All four.val 256 (2 ^ 32) W) (fit : 1024 * g.val < 2 ^ 24)
    (hF : ∀ i < 256, ∀ l < 4, 1024 * g.val + i + 256 * l < n → F (1024 * g.val + i + 256 * l) = W i l) :
    ring.forward_loop0_loop2 ⟨0#usize, params.DEGREE⟩ x four g ⦃ r => Pt r.val n (upTo F f (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hw.1
  unfold ring.forward_loop0_loop2
  refine range_loop _ 256 (fun k (s : Slice zq.Zq) => Pt s.val n (upTo F f g.val k)) _ _ _ dv (by simp) h ?_ ?_
  · rintro i it it' s hi e hs
    unfold ring.forward_loop0_loop2.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨y, hy⟩
    have m1 : zq.four.LANES.val * params.DEGREE.val = 1024 := by rw [dv, lv]
    step as ⟨i1, h1⟩
    have m2 : i1.val * g.val = 1024 * g.val := by rw [h1, m1]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e3 : i3.val = 1024 * g.val + i.val := by omega
    step with scatter_one g i i3 hs (hy ▸ hw.get _) hi fit e3 (by rw [e3]; exact hF _ hi) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold ring.forward_loop0_loop2.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => upTo_next _ m⟩

theorem scatter_backward {W} {scales : Fours} {sc : ℕ → ZQ} (g : Usize) (h : Pt x.val n (upTo F f g.val 0)) (hw : All four.val 256 (2 ^ 32) W)
    (hc : All scales.val 256 (2 ^ 27) fun i _ => sc i) (fit : 1024 * g.val < 2 ^ 24)
    (hF : ∀ i < 256, ∀ l < 4, 1024 * g.val + i + 256 * l < n → F (1024 * g.val + i + 256 * l) = W i l * sc i) :
    ring.backward_loop0_loop2 ⟨0#usize, params.DEGREE⟩ x four scales g ⦃ r => Pt r.val n (upTo F f (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hw.1; have := hc.1
  unfold ring.backward_loop0_loop2
  refine range_loop _ 256 (fun k (s : Slice zq.Zq) => Pt s.val n (upTo F f g.val k)) _ _ _ dv (by simp) h ?_ ?_
  · rintro i it it' s hi e hs
    unfold ring.backward_loop0_loop2.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step with L.times (hy ▸ hw.get _) (hz ▸ hc.get _) as ⟨p, hp⟩
    have m1 : zq.four.LANES.val * params.DEGREE.val = 1024 := by rw [dv, lv]
    step as ⟨i1, h1⟩
    have m2 : i1.val * g.val = 1024 * g.val := by rw [h1, m1]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e3 : i3.val = 1024 * g.val + i.val := by omega
    step with scatter_one g i i3 hs (hp.mono (by norm_num)) hi fit e3 (by rw [e3]; exact hF _ hi) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold ring.backward_loop0_loop2.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => upTo_next _ m⟩

omit L in
theorem lane_read {g i l u : ℕ} (hn : 256 ∣ n) (hi : i < 256) (hu : u < 256) (lt : 1024 * g + i + 256 * l < n) :
    (if 1024 * g + u + 256 * l < n then upTo F f g 0 (1024 * g + u + 256 * l) else 0) = f (256 * ((1024 * g + i + 256 * l) / 256) + u) := by
  rw [if_pos (by omega), upTo, if_neg (by omega)]; congr 1; omega

variable [A : Arith.Laws]
theorem forward_pt (h : Pt x.val n f) (hn : 256 ∣ n) (small : n ≤ 2 ^ 24) :
    ring.forward x ⦃ r => Pt r.val n fun m => ∑ u ∈ range 256, f (256 * (m / 256) + u) * root (m % 256) ^ u ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := h.1
  unfold ring.forward
  step with (A.from_big ring.PSI) as ⟨z, hz⟩
  rw [psi_val] at hz
  step with powers_spec A.one hz as ⟨roots, hr⟩
  replace hr : All roots.val 256 (2 ^ 27) fun i _ => psi ^ i := hr.congr fun _ _ _ _ => one_mul _
  step with fours_spec as ⟨v, hv⟩
  simp only [secret_new, bind_tc_ok]
  have m1 : zq.four.LANES.val * params.DEGREE.val = 1024 := by rw [dv, lv]
  step as ⟨i1, h1⟩
  step as ⟨c, hc⟩
  replace hc : c.val = (n + 1023) / 1024 := by rw [hc, h1, m1]; simp only [Slice.len_val, Slice.length]; omega
  unfold ring.forward_loop0
  generalize hF : (fun m => ∑ u ∈ range 256, f (256 * (m / 256) + u) * root (m % 256) ^ u) = F
  refine range_loop _ _ (fun g (s : Slice zq.Zq × Fours) => Pt s.1.val n (upTo F f g 0) ∧ s.2.val.length = 256) _ _ _ hc (by simp)
    ⟨h.congr fun m _ => by simp [upTo], by rw [hv, List.length_replicate, dv]⟩ ?_ ?_
  · rintro g it it' ⟨s, q⟩ hg e ⟨hs, hq⟩
    unfold ring.forward_loop0.body
    simp only [e, bind_tc_ok]
    step with gather_all g hs hq (by omega) as ⟨q1, hq1⟩
    step as ⟨len, hlen⟩
    step with forward_layers (x := fun l i => if 1024 * g.val + i + 256 * l < n then upTo F f g.val 0 (1024 * g.val + i + 256 * l) else 0)
      psi_half hr len (by omega) hq1 as ⟨q2, hq2⟩
    step with scatter_forward g hs hq2 (by omega) (fun i hi l _ lt => by
      rw [← hF]; dsimp only
      refine sum_congr rfl fun u hu => ?_
      rw [hF, lane_read hn hi (mem_range.1 hu) lt, root, show (1024 * g.val + i + 256 * l) % 256 = i by omega]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hq2.1⟩
  · rintro it ⟨s, q⟩ e ⟨hs, hq⟩
    unfold ring.forward_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [upTo, if_pos (by omega)]⟩

theorem backward_pt (h : Pt x.val n f) (hn : 256 ∣ n) (small : n ≤ 2 ^ 24) :
    ring.backward x ⦃ r => Pt r.val n fun m => (∑ i ∈ range 256, f (256 * (m / 256) + i) / root i ^ (m % 256)) / 256 ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := h.1
  unfold ring.backward
  step with (A.from_big ring.OVER_PSI) as ⟨z, hz⟩
  rw [over_psi_val] at hz
  step with fours_spec as ⟨v, hv⟩
  simp only [secret_new, bind_tc_ok]
  step with powers_spec A.one hz as ⟨roots, hr⟩
  replace hr : All roots.val 256 (2 ^ 27) fun i _ => psi⁻¹ ^ i := hr.congr fun _ _ _ _ => one_mul _
  step with (A.from_big ring.OVER_N) as ⟨o, ho⟩
  rw [over_n_val] at ho
  step with powers_spec ho hz as ⟨scales, hsc⟩
  have m1 : zq.four.LANES.val * params.DEGREE.val = 1024 := by rw [dv, lv]
  step as ⟨i1, h1⟩
  step as ⟨c, hc⟩
  replace hc : c.val = (n + 1023) / 1024 := by rw [hc, h1, m1]; simp only [Slice.len_val, Slice.length]; omega
  unfold ring.backward_loop0
  generalize hF : (fun m => (∑ i ∈ range 256, f (256 * (m / 256) + i) / root i ^ (m % 256)) / 256) = F
  refine range_loop _ _ (fun g (s : Slice zq.Zq × Fours) => Pt s.1.val n (upTo F f g 0) ∧ s.2.val.length = 256) _ _ _ hc (by simp)
    ⟨h.congr fun m _ => by simp [upTo], by rw [hv, List.length_replicate, dv]⟩ ?_ ?_
  · rintro g it it' ⟨s, q⟩ hg e ⟨hs, hq⟩
    unfold ring.backward_loop0.body
    simp only [e, bind_tc_ok]
    rw [show ring.backward_loop0_loop0 = ring.forward_loop0_loop0 from rfl]
    step with gather_all g hs hq (by omega) as ⟨q1, hq1⟩
    step with backward_layers (x := fun l i => if 1024 * g.val + i + 256 * l < n then upTo F f g.val 0 (1024 * g.val + i + 256 * l) else 0)
      chi_half hr hq1 as ⟨q2, hq2⟩
    step with scatter_backward g hs hq2 hsc (by omega) (fun i hi l _ lt => by
      rw [mul_left_comm, stage_last (fun i => if 1024 * g.val + i + 256 * l < n then upTo F f g.val 0 (1024 * g.val + i + 256 * l) else 0) hi,
        ← div_eq_inv_mul, ← hF]; dsimp only
      refine congrArg (· / 256) (sum_congr rfl fun u hu => ?_)
      rw [hF, lane_read hn hi (mem_range.1 hu) lt, root, show (1024 * g.val + i + 256 * l) % 256 = i by omega, inv_pow, inv_pow, div_eq_mul_inv]) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hq2.1⟩
  · rintro it ⟨s, q⟩ e ⟨hs, hq⟩
    unfold ring.backward_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [upTo, if_pos (by omega)]⟩
end Refine.GlazeLasting.Ring

import Refine.GlazeProof.Proof.Prover.Open
/-! # The prover of the IOP -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {L : Level} {fr : lppc.Frame} {sys : lppc.System} {s : Input}

@[step] theorem on_domain_safe (p : Slice field.Fp) (n : Usize) (w) (hn : n.val = 256) (hp : p.val.length ≤ 256) :
    lppc.on_domain p n w ⦃ r => r.val.length = 256 ⦄div := by
  unfold lppc.on_domain; simp only [plain]
  step as ⟨a, ha, _⟩
  step as ⟨xy, h1, h2, h3⟩; obtain ⟨x, back⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨y, hy⟩
  step with ntt_safe (back y).slice w 8 (by omega) (by have := h3 y; simp_all) as ⟨r, hr⟩
  exact .ret hr
theorem spread_safe (h : Based fr.omega 16) (rows : Slice Fps) (k) (hr : Mx rows.val k 16) (n : Usize) (w) (hn : n.val = 256) :
    lppc.spread fr rows n w ⦃ r => Mx r.val k 256 ⦄div := by
  unfold lppc.spread lppc.spread_loop
  have := rows.property; have := hr.1
  refine dspan _ (fun k s => Mx s.val k 256)
    _ _ _ _ (by sizes) (by exact Mx.nil _) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [lppc.spread_loop.body, e, plain] at hI ⊢; sizes
  simp only [lppc.spread_loop.body, e, plain] at hI ⊢
  have := hI.1
  step as ⟨u, _, mu⟩
  step with coeffs_safe _ u.slice 16 h (hr.2 u mu).le as ⟨c, hc⟩
  step as ⟨d, hd⟩; step as ⟨o', ho⟩
  exact .ret (turn_cont.2 (ho ▸ hI.push hd))
theorem across_safe (rows : Slice Fps) (x : Usize) (v : Slice field.Fp) (hr : Mx rows.val v.val.length 256) (hx : x.val < 256) :
    lppc.across rows x v ⦃ _ => True ⦄div := by
  unfold lppc.across lppc.across_loop
  have := hr.1
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [lppc.across_loop.body, e, plain] at hI ⊢
  simp only [lppc.across_loop.body, e, plain] at hI ⊢
  step as ⟨u, _, mu⟩
  have := hr.2 u mu
  onward
@[step] theorem add_mask_safe (q m : Slice field.Fp) : lppc.add_mask q m ⦃ r => r.val.length = q.val.length ⦄div := by
  unfold lppc.add_mask lppc.add_mask_loop
  refine dspan _ (fun _ s => s.val.length = q.val.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [lppc.add_mask_loop.body, e, plain] at hI ⊢; sizes
  simp only [lppc.add_mask_loop.body, e, plain] at hI ⊢
  step as ⟨xy, _, _, hb⟩; obtain ⟨f, back⟩ := xy; simp only [uncurry_apply_pair] at *
  split <;> onward
theorem parallel_at_safe (c f) (h : ParallelIs c f) (p : Slice field.Fp) (hp : p.val.length = 146) :
    lppc.System.parallel_at sys c p ⦃ _ => True ⦄div := by
  cases c <;> simp only [lppc.System.parallel_at, lppc.digit_poly, ParallelIs] at * <;> onward
theorem read_safe (h : SystemIs sys s) (ev : Slice Fps) (he : Mx ev.val 146 256) (x : Usize) (hx : x.val < 256) (a b c : Slice field.Fp)
    (ha' : a.val.length = 146) (hb : b.val.length = 103) (hc : c.val.length = sys.pairs.val.length) : lppc.System.read sys ev x a b c
      ⦃ r => r.1.val.length = 146 ∧ r.2.1.val.length = 103 ∧ r.2.2.val.length = sys.pairs.val.length ⦄div := by
  unfold lppc.System.read
  have := h.rows; have := he.1; have := h.lengths.1
  refine dspec_bind' (Pₘ := fun r => r.val.length = 146) ?_ fun a ha' => ?_
  · unfold lppc.System.read_loop0
    refine dspan _ (fun _ s => s.val.length = 146)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
        simp only [lppc.System.read_loop0.body, e, plain] at hI ⊢; sizes
    simp only [lppc.System.read_loop0.body, e, plain] at hI ⊢
    step as ⟨u, _, mu⟩
    have := he.2 u mu
    onward
  refine dspec_bind' (Pₘ := fun r => r.val.length = 103) ?_ fun b hb => ?_
  · unfold lppc.System.read_loop1
    refine dspan _ (fun _ s => s.val.length = 103)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
        simp only [lppc.System.read_loop1.body, e, plain] at hI ⊢; sizes
    simp only [lppc.System.read_loop1.body, e, plain] at hI ⊢
    step as ⟨u, _, mu⟩
    obtain ⟨f, q⟩ := partner h.parallel mu
    step with parallel_at_safe u f q a ha'
    onward
  refine dspec_bind' (Pₘ := fun r => r.val.length = sys.pairs.val.length) ?_ fun c hc => .ret ⟨ha', hb, hc⟩
  unfold lppc.System.read_loop2
  refine dspan _ (fun _ s => s.val.length = sys.pairs.val.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [lppc.System.read_loop2.body, e, plain] at hI ⊢; sizes
  simp only [lppc.System.read_loop2.body, e, plain] at hI ⊢
  step as ⟨xy, _, m⟩; obtain ⟨u, v⟩ := xy; simp only [uncurry_apply_pair] at *
  have := h.inside _ m
  onward
theorem quotients_safe (m : L ∈ levels) (h : FrameIs fr L) (hv : 0 < fr.vanish.val.length) (f g : Slice field.Fp) (w m1 m2)
    (hf : f.val.length = 256) (hg : g.val.length = 256) : lppc.quotients fr f g w m1 m2
      ⦃ r => r.1.1.val.length ≤ 256 ∧ r.1.2.val.length ≤ 256 ∧ r.2.1.val.length = 256 ∧ r.2.2.val.length = 256 ⦄div := by
  unfold lppc.quotients; simp only [plain]
  have := numbers m; have := h.dw; have := h.d1; have := h.dgl
  have : lppc.DEGREE.val = 9 := by simp [lppc.DEGREE]
  simp only [Level.d1, Level.d2, Level.dRow] at *
  step with intt_safe f w 8 (by omega) hf as ⟨f', _⟩
  step with intt_safe g w 8 (by omega) hg as ⟨g', _⟩
  step; step; step
  step as ⟨xy⟩; obtain ⟨q, r⟩ := xy; simp only [uncurry_apply_pair] at *
  step; step
  step as ⟨q', hq⟩
  onward
theorem Mx.grid {v n f} (h : Grid v n f) : Mx v n 16 :=
  ⟨h.1, fun u m => by obtain ⟨i, q, rfl⟩ := List.getElem_of_mem m; simpa using (h.2 i q).length⟩
/-- Few rows of few words. -/
def Few (q : List Fps) : Prop := q.length ≤ 8 ∧ ∀ x ∈ q, x.val.length ≤ 256
set_option maxHeartbeats 1000000 in
theorem iop_safe (m : L ∈ levels) (h : FrameIs fr L) (hv : 0 < fr.vanish.val.length) (ho : Based fr.omega 16) (hs : SystemIs sys s)
    (p m1 m2 g : Slice Fps) (hp : Mx p.val 146 (16 + L.points)) (h1 : m1.val.length = L.reps) (h2 : m2.val.length = L.reps)
    {γ} (hg : Rows g.val γ) (hγ : Sized γ L.reps 762) : lppc.prove sys fr p m1 m2 g ⦃ r => Few r.1.val ∧ Few r.2.val ⦄div := by
  unfold lppc.prove; simp only [plain]
  have := numbers m; have := h.dw; have := h.dgl; have := hp.1; have hG := Mx.of hg hγ; have := hG.1; have := hs.rows; have := hs.lengths.1
  have : lppc.DEGREE.val = 9 := by simp [lppc.DEGREE]
  simp only [Level.d2, Level.dRow] at *
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  have hc : 128 < (core.num.Usize.saturating_add b 1#usize).val ∧ (core.num.Usize.saturating_add b 1#usize).val ≤ 256 := by
    have : b.val + 1 ≤ 256 ∧ 128 < b.val := by rw [hb]; simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
    have e : min (UScalar.max .Usize) (b.val + (1#usize).val) = b.val + 1 := by scalar_tac
    simp only [core.num.Usize.saturating_add, UScalar.saturating_add, e]
    rw [usize_mk_val _ (by scalar_tac)]; omega
  refine dspec_bind' (Pₘ := fun n => n.val = 256) ?_ fun n hn => ?_
  · generalize core.num.Usize.saturating_add b 1#usize = c at *
    have : (if c.val ≤ 1 then 1 else 2 ^ ((c.val - 1).log2 + 1)) = 256 := by
      rw [if_neg (by omega), show (c.val - 1).log2 = 7 from (Nat.log2_eq_iff (by omega)).2 (by omega)]; rfl
    exact total (core.num.Usize.next_power_of_two_spec c (by rw [this]; scalar_tac)) fun _ q => q.trans this
  step with root_safe n ⟨8, hn⟩ (by omega) as ⟨w⟩
  refine dspec_bind' (Pₘ := fun r => Mx r.val.val 146 256) ?_ fun ev hev => ?_
  · unfold lppc.prove_loop0
    refine dspan _ (fun k s => Mx s.val.val k 256)
      _ _ _ _ (by sizes) (by exact Mx.nil _) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
        simp only [lppc.prove_loop0.body, e, plain] at hI ⊢; sizes
    simp only [lppc.prove_loop0.body, e, plain] at hI ⊢
    have := hI.1
    step as ⟨u, _, mu⟩
    have := hp.2 u mu
    step as ⟨d, hd⟩; step as ⟨o', ho⟩
    exact .ret (turn_cont.2 (ho ▸ hI.push hd))
  let P := sys.pairs.val.length
  refine dspec_bind' (Pₘ := fun r => r.1.val.length = L.reps ∧ r.2.val.length = L.reps ∧ (∀ x ∈ r.1.val, Mx x.val 146 256) ∧
    ∀ x ∈ r.2.val, Mx x.val P 256) ?_ ?_
  · unfold lppc.prove_loop1
    refine dspan _ (fun k r => r.1.val.length = k ∧ r.2.val.length = k ∧ (∀ x ∈ r.1.val, Mx x.val 146 256) ∧
      ∀ x ∈ r.2.val, Mx x.val P 256)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨x, y⟩ ha hi e hI => ?_) fun _ _ ⟨x, y⟩ e hI => by
        simp only [lppc.prove_loop1.body, e, plain] at hI ⊢; sizes
    simp only [lppc.prove_loop1.body, e, plain] at hI ⊢
    obtain ⟨i1, i2, i3, i4⟩ := hI
    step as ⟨u, hu, mu⟩
    have q : Holds u.slice.val (u.val.map fp) := let ⟨_, q⟩ := partner hg mu; Holds.of q.1
    refine dspec_bind' (total (weights_spec' sys s hs u.slice _ q (by simpa using hG.2 u mu)) fun _ q => q) ?_
    rintro ⟨lin, quad⟩ ⟨_, _, g1, g2, -⟩
    simp only [uncurry_apply_pair]
    step with spread_safe (fr := fr) ho lin.slice _ (Mx.grid g1) n w hn as ⟨l', hl⟩
    step as ⟨x', hx⟩
    step with spread_safe (fr := fr) ho quad.slice _ (Mx.grid g2) n w hn as ⟨q', hq⟩
    step as ⟨y', hy⟩
    refine .ret (turn_cont.2 ⟨by simp [*], by simp [*], fun z t => ?_, fun z t => ?_⟩)
    exacts [(List.mem_append.1 (hx ▸ t)).elim (i3 z) fun t => List.mem_singleton.1 t ▸ hl,
      (List.mem_append.1 (hy ▸ t)).elim (i4 z) fun t => List.mem_singleton.1 t ▸ hq]
  rintro ⟨lin, quad⟩ ⟨l1, l2, l3, l4⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨v, hv1, _⟩; step as ⟨fs, hfs, _⟩; step as ⟨v', hv2, _⟩; step as ⟨gls, hgl, _⟩
  step as ⟨pt, hpt, _⟩; step as ⟨par, hpar, _⟩; step as ⟨pr, hpr, _⟩
  have e : g.len.val = L.reps := by scalar_tac
  rw [hv1, hn, e] at hfs; rw [hv2, hn, e] at hgl
  refine dspec_bind' (Pₘ := fun r => Mx r.1.val.val L.reps 256 ∧ Mx r.2.val.val L.reps 256) ?_ ?_
  · unfold lppc.prove_loop2
    refine dspan _ (fun _ r => (Mx r.1.val.val L.reps 256 ∧ Mx r.2.1.val.val L.reps 256) ∧
      r.2.2.1.val.val.length = 146 ∧ r.2.2.2.1.val.val.length = 103 ∧ r.2.2.2.2.val.val.length = P)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨fs, gls, pt, par, pr⟩ ha hi e hI => ?_) fun _ _ ⟨fs, gls, pt, par, pr⟩ e hI => by
        simp only [lppc.prove_loop2.body, e, plain] at hI ⊢; sizes
    simp only [lppc.prove_loop2.body, e, plain] at hI ⊢
    refine dspec_bind' (read_safe hs ev.val.slice hev i (by omega) pt.val.slice par.val.slice pr.val.slice hI.2.1 hI.2.2.1 hI.2.2.2) ?_
    rintro ⟨pt, par, pr⟩ ⟨r1, r2, r3⟩
    simp only [uncurry_apply_pair] at *
    refine dspec_bind' (Pₘ := fun r => Mx r.1.val.val L.reps 256 ∧ Mx r.2.val.val L.reps 256) ?_
      fun r hr => .ret (turn_cont.2 ⟨hr, r1, r2, r3⟩)
    unfold lppc.prove_loop2_loop0
    have hx : i.val < 256 := by omega
    rename' i => x
    refine dspan _ (fun _ r => Mx r.1.val.val L.reps 256 ∧ Mx r.2.val.val L.reps 256)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨fs, gls⟩ ha hi e hI => ?_) fun _ _ ⟨fs, gls⟩ e hI => by
        simp only [lppc.prove_loop2_loop0.body, e, plain] at hI ⊢; sizes
    simp only [lppc.prove_loop2_loop0.body, e, plain] at hI ⊢
    obtain ⟨i1, i2⟩ := hI
    have := i1.1; have := i2.1
    step as ⟨u, _, mu⟩
    have := hG.2 u mu
    refine dspec_bind' (dot_safe _ _ _ (by simp; omega) (by simp)) fun f _ => ?_
    step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
    have := i1.2 v mv
    step as ⟨xy, _, _, hb'⟩; obtain ⟨_, back'⟩ := xy; simp only [uncurry_apply_pair] at *
    step as ⟨y, _, my⟩
    step with across_safe y.slice x pt (r1 ▸ l3 y my) hx
    step as ⟨z, _, mz⟩
    step with across_safe z.slice x pr (r3 ▸ l4 z mz) hx
    step
    step as ⟨xy, _, mv2, hb2⟩; obtain ⟨v2, back2⟩ := xy; simp only [uncurry_apply_pair] at *
    have := i2.2 v2 mv2
    step as ⟨xy, _, _, hb2'⟩; obtain ⟨_, back2'⟩ := xy; simp only [uncurry_apply_pair] at *
    exact .ret (turn_cont.2 ⟨hb _ ▸ i1.set _ (by rw [hb', List.length_set]; exact i1.2 v mv),
      hb2 _ ▸ i2.set _ (by rw [hb2', List.length_set]; exact i2.2 v2 mv2)⟩)
  rintro ⟨fs, gls⟩ ⟨hfs, hgl⟩
  simp only [uncurry_apply_pair] at *
  unfold lppc.prove_loop3
  refine dspan _ (fun k r => Mx r.1.val.val L.reps 256 ∧ Mx r.2.1.val.val L.reps 256 ∧
    (r.2.2.1.val.length = k ∧ ∀ x ∈ r.2.2.1.val, x.val.length ≤ 256) ∧ r.2.2.2.val.length = k ∧ ∀ x ∈ r.2.2.2.val, x.val.length ≤ 256)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨fs, gls, x, y⟩ ha hi e hI => ?_) fun _ _ ⟨fs, gls, x, y⟩ e hI => by
      simp only [lppc.prove_loop3.body, e, plain] at hI ⊢; exact ⟨⟨by omega, hI.2.2.1.2⟩, by omega, hI.2.2.2.2⟩
  simp only [lppc.prove_loop3.body, e, plain] at hI ⊢
  obtain ⟨i1, i2, ⟨i3, i4⟩, i5, i6⟩ := hI
  have := i1.1; have := i2.1
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨xy, _, mv2, hb2⟩; obtain ⟨v2, back2⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨a⟩; step as ⟨b⟩
  refine dspec_bind' (quotients_safe (fr := fr) m h hv v.slice v2.slice w a.slice b.slice (i1.2 v mv) (i2.2 v2 mv2)) ?_
  rintro ⟨⟨q1, q2⟩, f, gl⟩ ⟨c1, c2, c3, c4⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨x', hx⟩; step as ⟨y', hy⟩
  refine .ret (turn_cont.2 ⟨hb _ ▸ i1.set _ c3, hb2 _ ▸ i2.set _ c4, by simp [*], fun z t => ?_, by simp [*], fun z t => ?_⟩)
  exacts [(List.mem_append.1 (hx ▸ t)).elim (i4 z) fun t => List.mem_singleton.1 t ▸ c1,
    (List.mem_append.1 (hy ▸ t)).elim (i6 z) fun t => List.mem_singleton.1 t ▸ c2]

end Refine.Glaze.Safe

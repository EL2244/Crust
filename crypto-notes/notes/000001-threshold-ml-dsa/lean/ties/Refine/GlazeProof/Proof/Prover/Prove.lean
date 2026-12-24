import Refine.GlazeProof.Proof.Prover.Iop
import Refine.GlazeProof.Proof.Prover.Witness
/-! # The proof -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {L : Level}

@[step] theorem absorb_tag (t : hash.Transcript) (a b : Slice U8) (h : Takes t.x) (ha : a.val.length < 2 ^ 32) (hb : b.val.length < 2 ^ 32) :
    hash.Transcript.absorb t a b ⦃ r => Takes r.x ⦄div := by
  unfold hash.Transcript.absorb
  onward
@[step] theorem absorb_words (t : hash.Transcript) (a : Slice U8) (v) (h : Takes t.x) (ha : a.val.length < 2 ^ 32) :
    hash.Transcript.absorb_fps t a v ⦃ r => Takes r.x ⦄div := by
  unfold hash.Transcript.absorb_fps
  onward
@[step] theorem absorb_count (t : hash.Transcript) (a : Slice U8) (n) (h : Takes t.x) (ha : a.val.length < 2 ^ 32) :
    hash.Transcript.absorb_number t a n ⦃ r => Takes r.x ⦄div := by
  unfold hash.Transcript.absorb_number
  onward
/-- A stream at its start. -/
def Fresh (s : mldsa.keccak.Stream) : Prop := ∃ f, Gives s f 0
@[step] theorem stream_safe (t : hash.Transcript) (a : Slice U8) (h : Takes t.x) (ha : a.val.length < 2 ^ 32) :
    hash.Transcript.stream t a ⦃ Fresh ⦄div := by
  unfold hash.Transcript.stream; simp only [plain]
  step as ⟨x, hx⟩
  rw [← hx] at h
  step; step as ⟨y, hy⟩
  obtain ⟨_, _, _, _, hy⟩ := hy
  exact total (Mldsa.finish_spec y hy) fun _ q => ⟨_, q⟩
theorem opening_safe (p) (hL : Small L) (h : ParamsIs p L) (st) (hs : InputOk st) (root test post) :
    proof.opening p st root test post ⦃ t => Takes t.x ⦄div := by
  unfold proof.opening
  have := hL.hash; have := h.hash
  step as ⟨s, e⟩
  step with transcript_new s "glaze-proof/transcript" (by rw [e]; decide) (by decide) (by rw [e]; simp) as ⟨t, ht⟩
  step with absorb_statement_spec t ht p L hL h st hs as ⟨t1, h1⟩
  have := After.takes h1
  onward
@[step] theorem absorb_q_safe (t : hash.Transcript) (q) (h : Takes t.x) : proof.absorb_q t q ⦃ r => Takes r.x ⦄div := by
  unfold proof.absorb_q proof.absorb_q_loop
  refine dspan _ (fun _ s => Takes s.x)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' y ha hi e hI => ?_) fun _ _ y e hI => by
      simp only [proof.absorb_q_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.absorb_q_loop.body, e, plain] at hI ⊢
  onward
@[step] theorem grind_safe (t : hash.Transcript) (n) (k : U32) (h : Takes t.x) (hk : k.val = 12) : proof.grind t n k ⦃ _ => True ⦄div := by
  unfold proof.grind proof.grind_loop
  refine dloop _ (fun _ => True) _ _ trivial fun n _ => ?_
  simp only [proof.grind_loop.body]
  refine dspec_bind' (Pₘ := fun _ => True) ?_ fun _ _ => by onward
  unfold proof.grind_ok; simp only [plain]
  refine dspec_bind' (Pₘ := fun r => Takes r.x) ?_ fun t ht => ?_
  · unfold hash.Transcript.Insts.CoreCloneClone.clone
    onward
  step; step as ⟨s, hs⟩; obtain ⟨f, hs⟩ := hs
  have : Live s := ⟨_, _, hs⟩
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨xy, _, _⟩; obtain ⟨_, b⟩ := xy; simp only [uncurry_apply_pair] at *
  split
  · exact .ret trivial
  step as ⟨i, hi, _⟩
  have : i.val = 4096 := by rw [hi, hk]; simp [U64.size, U64.numBits]
  onward
@[step] theorem open_rows_safe (q) : proof.open_rows q ⦃ _ => True ⦄div := by
  unfold proof.open_rows proof.open_rows_loop
  refine dloop _ (fun it => it.end = q.len) _ _ rfl fun it h => ?_
  unfold proof.open_rows_loop.body; simp only [deref_eq]
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  split at e1 <;> obtain ⟨rfl, -⟩ := e1
  · onward
  · exact .ret trivial
@[step] theorem masked_safe (w m : Slice Fps) (p : Slice (Usize × Usize)) (hw : Mx w.val 146 16) (hm : Mx m.val 146 16) (hp : Within p.val) :
    proof.masked w m p ⦃ r => r.val.length = p.val.length ⦄div := by
  unfold proof.masked proof.masked_loop
  have := p.property; have := hw.1; have := hm.1
  refine dspan _ (fun k s => s.val.length = k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [proof.masked_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.masked_loop.body, e, plain] at hI ⊢
  step as ⟨xy, _, m1⟩; obtain ⟨r, _⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨xy, _, m2⟩; obtain ⟨_, c⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hp _ m1; have := hp _ m2
  step as ⟨u, _, mu⟩
  have := hw.2 u mu
  step; step as ⟨v, _, mv⟩
  have := hm.2 v mv
  onward
@[step] theorem place_safe (d : Slice Fps) (p : Slice (Usize × Usize)) (v : Slice field.Fp) (hd : Mx d.val 146 16) (hp : Within p.val)
    (hv : p.val.length ≤ v.val.length) : proof.place d p v ⦃ r => Mx r.val 146 16 ⦄div := by
  unfold proof.place proof.place_loop
  refine dspan _ (fun _ s => Mx s.val 146 16)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [proof.place_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.place_loop.body, e, plain] at hI ⊢
  step as ⟨x, _, m⟩; step
  obtain ⟨r, c⟩ := x
  have := hp _ m; have := hI.1
  simp only [uncurry_apply_pair] at *
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hI.2 v mv
  step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
  exact .ret (turn_cont.2 (hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)))
theorem offsets_safe (su) (h : SetupIs su L) (a b : Slice field.Fp) (ha : a.val.length = 1035) (hb : b.val.length = 671) :
    proof.offsets su a b ⦃ r => Mx r.val 146 16 ⦄div := by
  unfold proof.offsets; simp only [plain]
  have := h.layout
  step as ⟨v, hv, _⟩; step as ⟨w, hw, _⟩
  rw [hv, h.p.s, this.rows] at hw
  step as ⟨p, _, hp⟩
  step with place_safe w.slice p.slice a hw hp (by simp; omega) as ⟨w, hw⟩
  step as ⟨p, _, hp⟩
  step with place_safe w p.slice b hw hp (by simp; omega) as ⟨w, hw⟩
  exact .ret hw
theorem witness_polys_safe (su) (h : Ready su L) (p o : Slice Fps) (hp : Bounded p.val L) (ho : Mx o.val 146 16) :
    proof.witness_polys su.frame p o ⦃ r => Mx r.val.val 146 (16 + L.points) ⦄div := by
  unfold proof.witness_polys; simp only [plain]
  have := numbers h.level; have := h.frame.s; have := h.frame.lp; have := h.frame.dw; have := hp.1; have := ho.1
  simp only [Level.polys, Level.dRow] at *
  unfold proof.witness_polys_loop
  refine dspan _ (fun k s => Mx s.val.val k (16 + L.points))
    _ _ _ _ (by sizes) (by exact Mx.nil _) (fun i _ it' z ha hi e hI => ?_) fun _ _ z e hI => by
      simp only [proof.witness_polys_loop.body, e, plain] at hI ⊢; sizes
  simp only [proof.witness_polys_loop.body, e, plain] at hI ⊢
  have := hI.1
  step as ⟨u, hu, _⟩
  have : u.val.length = 16 + L.points := by rw [hu, hp.2, Level.degree, if_pos (by scalar_tac), Level.dRow]; omega
  step as ⟨v⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = 16 + L.points) ?_ fun r hr => ?_
  · unfold lppc.Frame.row_poly_public; simp only [deref_eq]
    step; step
    step as ⟨y, hy⟩
    exact coeffs_safe _ _ _ h.rows (by simp [hy]; omega)
  step as ⟨n, hn⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = n.val) ?_ fun r hr => ?_
  · unfold proof.added proof.added_loop
    refine dspan _ (fun k s => s.val.length = k)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' z ha hi e hI => ?_) fun _ _ z e hI => by
        simp only [proof.added_loop.body, e, plain] at hI ⊢; sizes
    simp only [proof.added_loop.body, e, plain] at hI ⊢
    onward
  step as ⟨z', hz⟩
  exact .ret (turn_cont.2 (hz ▸ hI.push (by omega)))
theorem argue_safe (su) (h : Ready su L) (st) (hs : InputOk st) (wf : WellFormed (input st)) (sys) (hy : SystemIs sys (input st))
    (w : Slice Fps) (hw : Mx w.val 146 16) (b) (hb : Block b L) (seed) :
    proof.argue su st sys w b b seed ⦃ r => r.val.length < 2 ^ 24 ⦄div := by
  unfold proof.argue; simp only [plain]
  have := numbers h.level; have hl := h.layout; have := hl.rows; have := h.p.lp; have := h.p.rho; have := h.p.hash; have := h.p.grind
  have := h.p.queries; have := hb.polys.1; have := hs.2.2.2.2.1; have sm := small h.level
  simp only [Level.polys] at *
  step as ⟨p, _, hp⟩
  step with masked_safe w b.mask.val.slice p.slice hw hb.mask hp as ⟨post, hpost⟩
  step; step; step
  step with offsets_safe su h.toSetupIs st.opened post.slice (by simpa [input] using wf.1) (by simp_all) as ⟨offs, ho⟩
  step with witness_polys_safe su h b.polys.val.slice offs.slice hb.polys ho as ⟨polys, hpolys⟩
  step; step as ⟨m1, _, l1⟩; step; step as ⟨m2, _, l2⟩
  step with opening_safe _ sm h.p st hs as ⟨t, ht⟩
  step as ⟨s, hf⟩; obtain ⟨f, hf⟩ := hf
  step with challenges_spec sys _ hy as ⟨n, hn⟩
  refine dspec_bind' (sample_rows_runs s hf su.p.rho n).dspec ?_
  rintro ⟨g, _⟩ ⟨γ, m, hg⟩
  simp only [uncurry_apply_pair] at *
  refine dspec_bind' (iop_safe h.level h.frame h.vanish h.omega hy polys.val.slice m1 m2 g.slice hpolys (by scalar_tac) (by scalar_tac) hg
    (hn ▸ h.p.rho ▸ matrix_sized m)) ?_
  rintro ⟨q1, q2⟩ ⟨hq1, hq2⟩
  simp only [uncurry_apply_pair] at *
  step; step; step; step; step as ⟨s, hf⟩; obtain ⟨f, hf⟩ := hf
  refine dspec_bind' (draw_points_runs s hf su.p.lp (by omega)).dspec ?_
  rintro ⟨e, _⟩ ⟨E, m, he⟩
  simp only [uncurry_apply_pair] at *
  refine dspec_bind' (evals_safe h.level h.shape b.batch hb.batch e.slice
    (by have := (points_of (h.p.lp ▸ m)).1; have := he.length; simp; omega)) ?_
  rintro ⟨v, vbar⟩ ⟨hv, hvb⟩
  simp only [uncurry_apply_pair, Array.to_slice_mut] at *
  iterate 9 step
  step as ⟨xy, _, _⟩; obtain ⟨_, x⟩ := xy; simp only [uncurry_apply_pair] at *
  step; step; step; step; step as ⟨s, hf⟩; obtain ⟨f, hf⟩ := hf
  refine dspec_bind' (draw_positions_runs s hf su.p.queries (by omega) su.p.log_n h.p.log_n).dspec ?_
  rintro ⟨ps, _⟩ ⟨D, m, hd⟩
  simp only [uncurry_apply_pair] at *
  step with hashers_safe su L h.p sm st.block_context hs.2.2.2.2.1 as ⟨k, _, _, k3⟩
  refine dspec_bind' (open_safe h.level h.shape b.batch hb.batch ps.slice (short_of sm (hd ▸ positions_of (h.p.queries ▸ m))) k k3) ?_
  rintro ⟨c, s, n⟩ ⟨o1, o2, o3⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨t, ht⟩
  have : L.tests * (L.nc + L.queries) ≤ 22 * 91 := Nat.mul_le_mul (by omega) (by omega)
  exact encode_safe su (by omega) _ ⟨by rw [ht, hb.test]; omega, by simp_all, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hq1, hq2⟩
theorem leaf_differs_safe (p : Slice (Usize × Usize)) (a b : Slice field.Fp) (m : Slice Fps) (hp : Within p.val) (hm : Mx m.val 146 16)
    (ha' : p.val.length ≤ a.val.length) (hb : p.val.length ≤ b.val.length) : proof.leaf_differs p a b m ⦃ _ => True ⦄div := by
  unfold proof.leaf_differs proof.leaf_differs_loop
  have := hm.1
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [proof.leaf_differs_loop.body, e, plain] at hI ⊢
  simp only [proof.leaf_differs_loop.body, e, plain] at hI ⊢
  step as ⟨xy, _, m1⟩; obtain ⟨r, _⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨xy, _, m2⟩; obtain ⟨_, c⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hp _ m1; have := hp _ m2
  step; step; step; step as ⟨v, _, mv⟩
  have := hm.2 v mv
  onward
@[step] theorem block_differs_safe (a b) (n : Usize) (h : n.val ≤ 64) : proof.block_differs a b n ⦃ _ => True ⦄div := by
  unfold proof.block_differs proof.block_differs_loop
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [proof.block_differs_loop.body, e, plain] at hI ⊢
  simp only [proof.block_differs_loop.body, e, plain] at hI ⊢
  onward
@[step] theorem links_differ_safe (a b x) : proof.links_differ a b x ⦃ _ => True ⦄div := by
  unfold proof.links_differ proof.links_differ_loop
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [proof.links_differ_loop.body, e, plain] at hI ⊢
  simp only [proof.links_differ_loop.body, e, plain] at hI ⊢
  onward
theorem prove_safe (p st) (hs : InputOk st) (x r s s') : proof.prove_body p st x r s s' ⦃ Good fun v => v.val.length < 2 ^ 24 ⦄div := by
  unfold proof.prove_body; simp only [plain]
  unfold proof.proving
  step as ⟨r, hr⟩
  refine try_res hr (fun su ⟨_, L, h⟩ => ?_) (by simp)
  unfold proof.prove_honest; simp only [plain]
  have := h.layout; have := numbers h.level; have := h.p.hash
  step as ⟨b, hb⟩
  split
  swap; · exact .ret trivial
  have wf := hb.1 ‹_›
  step with block_state_safe su h _ hs.2.2.2.2.1 as ⟨r, hr⟩
  refine try_res hr (fun bl hbl => ?_) (by simp)
  step as ⟨r, hr⟩; step as ⟨r1, hr1⟩
  refine try_res (hr1 _ hr) (fun z ⟨l, _, _⟩ => ?_) (by simp)
  step as ⟨pl, p1, p2⟩
  step with leaf_differs_safe pl.slice st.opened z.val.slice bl.mask.val.slice p2 hbl.mask
    (by have : st.opened.val.length = 1035 := by simpa [input] using wf.1
        simp; omega) (by simp; omega)
  step; step; step
  split
  · exact .ret trivial
  step with witness_safe h.layout st wf as ⟨r, hr⟩; step as ⟨r1, hr1⟩
  refine try_res (hr1 _ hr) (fun w hw => ?_) (by simp)
  step with system_spec _ h.layout st hs wf as ⟨sys, hy⟩
  step with argue_safe su h st hs wf sys hy w.val.slice hw bl hbl as ⟨v, hv⟩
  exact .ret hv

end Refine.Glaze.Safe

import Refine.GlazeJoined.Proof.Keys.Lists
import Refine.Glaze.Proof.Nonce.Build
import Refine.Mldsa.Proof.Wipe
import Fips204.Proof.Transform
/-! # The image of a vector: its value on short entries, and no panic on any -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Fips204 (Rq toRq modq)
open Mldsa (Poly Red AllRed rq vq IsMatrix lens_facts block_facts)
open mldsa

/-- A loop that keeps I. -/
theorem keep_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : σ → Prop) (b : Usize) (s : σ) (h0 : I s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I s → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) : loop body (⟨0#usize, b⟩, s) ⦃ I ⦄ :=
  index_loop body (fun _ => I) I _ b s (by simp) h0 hs fun it it' s e h => by rw [hd it it' s e]; exact (spec_ok _).2 ⟨s, rfl, h⟩
theorem mask_any (x) : ring.sign_mask x ⦃ _ => True ⦄ := by unfold ring.sign_mask; step*
theorem once_any (x) : ring.reduce_once x ⦃ _ => True ⦄ := by
  unfold ring.reduce_once; simp only [lift, bind_tc_ok]; exact spec_bind (mask_any _) fun _ _ => (spec_ok _).2 trivial
theorem sub_any (a b) : ring.sub a b ⦃ _ => True ⦄ := by
  unfold ring.sub; simp only [lift, bind_tc_ok]; exact spec_bind (mask_any _) fun _ _ => (spec_ok _).2 trivial
theorem reduce_any (x) : ring.reduce x ⦃ _ => True ⦄ := by
  unfold ring.reduce; simp only [lift, bind_tc_ok]; step; step; exact once_any _
theorem signed_any (x) : ring.reduce_signed x ⦃ _ => True ⦄ := by
  unfold ring.reduce_signed; simp only [lift, bind_tc_ok]; step; exact reduce_any _
theorem add_any (a b) : ring.add a b ⦃ _ => True ⦄ := by unfold ring.add; simp only [lift, bind_tc_ok]; exact once_any _
theorem mul_any (a b) : ring.mul a b ⦃ _ => True ⦄ := by unfold ring.mul; simp only [lift, bind_tc_ok]; exact reduce_any _
theorem row_any (x : Ints) : glaze.fips.reduce x ⦃ _ => True ⦄ := by
  unfold glaze.fips.reduce glaze.fips.reduce_loop
  refine keep_loop _ (fun _ => True) _ _ trivial (fun i it it' s hi e _ => ?_) fun it it' s e => by simp [glaze.fips.reduce_loop.body, e]
  simp only [glaze.fips.reduce_loop.body, e, bind_tc_ok]
  step; step with signed_any; step; exact ⟨_, rfl⟩
theorem add_assign_any (a b : Poly) : ring.add_assign a b ⦃ _ => True ⦄ := by
  unfold ring.add_assign ring.add_assign_loop
  refine keep_loop _ (fun _ => True) _ _ trivial (fun i it it' s hi e _ => ?_) fun it it' s e => by simp [ring.add_assign_loop.body, e]
  simp only [ring.add_assign_loop.body, e, bind_tc_ok]
  step; step; step with add_any; step; exact ⟨_, rfl⟩
theorem scale_any (a : Poly) (c) : ring.scale a c ⦃ _ => True ⦄ := by
  unfold ring.scale ring.scale_loop
  refine keep_loop _ (fun _ => True) _ _ trivial (fun i it it' s hi e _ => ?_) fun it it' s e => by simp [ring.scale_loop.body, e]
  simp only [ring.scale_loop.body, e, bind_tc_ok]
  step; step with mul_any; step; exact ⟨_, rfl⟩
theorem forward_any (a out : Poly) (len : Usize) (hl : len.val ∈ Fips204.Ntt.lens) : ring.forward_layer a len out ⦃ _ => True ⦄ := by
  obtain ⟨d0, d1, d2, -, d4, d5⟩ := lens_facts hl
  unfold ring.forward_layer ring.forward_layer_loop0
  step as ⟨n, en⟩
  refine keep_loop _ (fun _ => True) _ _ trivial (fun b it it' s hb e _ => ?_) fun it it' s e => by simp [ring.forward_layer_loop0.body, e]
  have := (block_facts hl b (en ▸ hb)).1
  simp only [ring.forward_layer_loop0.body, e, bind_tc_ok]
  step; step; step
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
  unfold ring.forward_layer_loop0_loop0
  refine keep_loop _ (fun _ => True) _ _ trivial (fun j it it' s hj e _ => ?_) fun it it' s e => by simp [ring.forward_layer_loop0_loop0.body, e]
  simp only [ring.forward_layer_loop0_loop0.body, e, bind_tc_ok]
  step as ⟨u, eu⟩
  have : u.val * b.val + 2 * len.val ≤ 256 := by rw [eu]; assumption
  step as ⟨v, ev⟩
  step; step; step; step with mul_any; step; step with add_any; step; step; step with sub_any; step; step; exact ⟨_, rfl⟩
theorem inverse_any (a out : Poly) (len : Usize) (hl : len.val ∈ Fips204.Ntt.lens) : ring.inverse_layer a len out ⦃ _ => True ⦄ := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := lens_facts hl
  have hq := Mldsa.Q_val
  unfold ring.inverse_layer ring.inverse_layer_loop0
  step as ⟨n, en⟩
  refine keep_loop _ (fun _ => True) _ _ trivial (fun b it it' s hb e _ => ?_) fun it it' s e => by simp [ring.inverse_layer_loop0.body, e]
  have := (block_facts hl b (en ▸ hb)).1
  simp only [ring.inverse_layer_loop0.body, e, bind_tc_ok]
  step; step; step as ⟨m, em⟩
  step with read_spec ring.ZETAS m (show _ < 256 by omega) as ⟨z, ez⟩
  have := (Mldsa.zetas_range m (by omega)).2
  rw [← ez] at this
  step
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
  unfold ring.inverse_layer_loop0_loop0
  refine keep_loop _ (fun _ => True) _ _ trivial (fun j it it' s hj e _ => ?_) fun it it' s e => by simp [ring.inverse_layer_loop0_loop0.body, e]
  simp only [ring.inverse_layer_loop0_loop0.body, e, bind_tc_ok]
  step as ⟨u, eu⟩
  have : u.val * b.val + 2 * len.val ≤ 256 := by rw [eu]; assumption
  step as ⟨v, ev⟩
  step; step; step; step; step with add_any; step; step; step; step; step with sub_any; step with mul_any; step; step; exact ⟨_, rfl⟩
theorem wipe32 (a : Poly) : Array.Insts.ZeroizeZeroize.zeroize (mldsa.zeroize.Zeroize.Blanket mldsa.U32.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨y, e⟩ := Mldsa.array_zeroize_returns _ Mldsa.u32_returns a; rw [e, spec_ok]; trivial
theorem ntt_any (a : Poly) : ring.ntt a ⦃ _ => True ⦄ := by
  unfold ring.ntt
  iterate 8 refine spec_bind (forward_any _ _ _ (by decide)) fun _ _ => ?_
  exact spec_bind (wipe32 _) fun _ _ => (spec_ok _).2 trivial
theorem intt_any (a : Poly) : ring.intt a ⦃ _ => True ⦄ := by
  unfold ring.intt
  iterate 8 refine spec_bind (inverse_any _ _ _ (by decide)) fun _ _ => ?_
  exact spec_bind (wipe32 _) fun _ _ => scale_any _ _
theorem ntts_any (v : Slice Poly) (n : Usize) (h : n.val ≤ v.length) :
    ring.vector_ntt v n ⦃ r => r.length = v.length ⦄ ∧ ring.vector_intt v n ⦃ r => r.length = v.length ⦄ := by
  unfold ring.vector_ntt ring.vector_ntt_loop ring.vector_intt ring.vector_intt_loop
  refine ⟨keep_loop _ _ _ _ rfl (fun i it it' s hi e g => ?_) fun it it' s e => by simp [ring.vector_ntt_loop.body, e],
    keep_loop _ _ _ _ rfl (fun i it it' s hi e g => ?_) fun it it' s e => by simp [ring.vector_intt_loop.body, e]⟩
  · simp only [ring.vector_ntt_loop.body, e, bind_tc_ok]
    step as ⟨a, back, _, eb⟩; step with ntt_any; exact ⟨_, rfl, by simpa [eb] using g⟩
  · simp only [ring.vector_intt_loop.body, e, bind_tc_ok]
    step as ⟨a, back, _, eb⟩; step with intt_any; exact ⟨_, rfl, by simpa [eb] using g⟩
theorem inner_any (row) (v : Slice Poly) (l : Usize) (h : l.val ≤ 7 ∧ l.val ≤ v.length) : ring.inner row v l ⦃ _ => True ⦄ := by
  unfold ring.inner ring.inner_loop0 ring.inner_loop1
  refine spec_bind (keep_loop _ (fun _ => True) _ _ trivial (fun i it it' s hi e _ => ?_) fun it it' s e => by simp [ring.inner_loop0.body, e]) fun s _ => ?_
  · simp only [ring.inner_loop0.body, e, bind_tc_ok]
    step; step
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
    unfold ring.inner_loop0_loop0
    refine keep_loop _ (fun _ => True) _ _ trivial (fun j it it' s hj e _ => ?_) fun it it' s e => by simp [ring.inner_loop0_loop0.body, e]
    simp only [ring.inner_loop0_loop0.body, e, bind_tc_ok, lift]
    step; step; step; step; exact ⟨_, rfl⟩
  refine spec_bind (keep_loop _ (fun _ => True) _ _ trivial (fun i it it' s hi e _ => ?_) fun it it' s e => by simp [ring.inner_loop1.body, e]) fun _ _ => ?_
  · simp only [ring.inner_loop1.body, e, bind_tc_ok]
    step; step with reduce_any; step; exact ⟨_, rfl⟩
  obtain ⟨y, e⟩ := Mldsa.array_zeroize_returns _ Mldsa.u64_returns s
  rw [e, bind_tc_ok, spec_ok]; trivial
theorem times_any (m : ring.Matrix) (v out : Slice Poly) (h : m.k.val ≤ 8 ∧ m.l.val ≤ 7 ∧ m.l.val ≤ v.length ∧ m.k.val ≤ out.length) :
    ring.Matrix.times m v out ⦃ r => r.length = out.length ⦄ := by
  unfold ring.Matrix.times
  refine spec_bind (Mldsa.copy_rows_spec v m.l _ h.2.1 h.2.2.1) fun hat _ => ?_
  step as ⟨s, back, s0, b0⟩
  step with (ntts_any s m.l (by simp [s0]; omega)).1 as ⟨s1, _⟩
  step as ⟨s2, e2⟩
  refine spec_bind (Pₘ := fun r : Slice Poly => r.length = out.length) ?_ fun o ho => ?_
  · unfold ring.Matrix.times_ntt ring.Matrix.times_ntt_loop
    refine keep_loop _ _ _ _ rfl (fun i it it' s hi e g => ?_) fun it it' s e => by simp [ring.Matrix.times_ntt_loop.body, e]
    simp only [ring.Matrix.times_ntt_loop.body, e, bind_tc_ok]
    step as ⟨row, _⟩; step with inner_any row s2 m.l ⟨h.2.1, by simp [e2]; omega⟩; step as ⟨s', es⟩; exact ⟨_, rfl, by simpa [es] using g⟩
  obtain ⟨y, e⟩ := Mldsa.array_zeroize_returns (mldsa.Array.Insts.ZeroizeZeroize 256#usize (mldsa.zeroize.Zeroize.Blanket mldsa.U32.Insts.ZeroizeDefaultIsZeroes))
    (fun a => Mldsa.array_zeroize_returns _ Mldsa.u32_returns a) (back s1)
  rw [e, bind_tc_ok]
  exact spec_mono (ntts_any o m.k (by omega)).2 fun r hr => hr.trans ho
/-- The image returns on all entries. -/
theorem image_any {k l : ℕ} (hw : Words64) (p : glaze.fips.Public) (A : Vector (Vector Rq l) k) (hl : (par (setOf p.format)).l = l)
    (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (y : Slice Ints) (ly : y.val.length = l + k) :
    glaze.fips.Public.image p y ⦃ w => w.val.length = k ⦄ := by
  have big := hw.max
  obtain ⟨mk, ml, k8, l7, -⟩ := hA
  unfold glaze.fips.Public.image glaze.fips.Public.image_loop0
  step as ⟨K, eK⟩
  step as ⟨L, eL⟩
  rw [hk] at eK; rw [hl] at eL
  refine spec_bind (index_loop _ (fun u (v : Vec Poly) => v.val.length = u) (fun v => v.val.length = l) _ _ _ (by simp) rfl (fun i it it' s hi e g => ?_)
    fun it it' s e g => by simp only [glaze.fips.Public.image_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, eL ▸ g⟩) fun y1 l1 => ?_
  · simp only [glaze.fips.Public.image_loop0.body, e, bind_tc_ok]
    step; step with row_any; step as ⟨v, ev⟩; exact ⟨_, rfl, by simp [ev, g]⟩
  step with Glaze.Nonce.rows_spec core.clone.CloneU32 (fun _ => rfl) as ⟨w, lw⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have lw' : w.slice.length = k := lw.trans eK
  step with times_any p.a y1.deref w.slice ⟨by omega, by omega, by simp; omega, by omega⟩ as ⟨s, ls⟩
  rw [Glaze.Nonce.wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  unfold glaze.fips.Public.image_loop1
  refine keep_loop _ _ _ _ (ls.trans lw') (fun j it it' r hj e n => ?_) fun it it' s e => by simp [glaze.fips.Public.image_loop1.body, e]
  simp only [glaze.fips.Public.image_loop1.body, e, bind_tc_ok]
  step; step; step with row_any; step as ⟨b, back, _, eb⟩; step with add_assign_any; exact ⟨_, rfl, by simp [eb, n]⟩
/-- The image, on entries below 2^49. -/
theorem image_spec {k l : ℕ} (hw : Words64) (p : glaze.fips.Public) (A : Vector (Vector Rq l) k) (hl : (par (setOf p.format)).l = l)
    (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (y : Slice Ints) (x : ℕ → R) (ly : y.val.length = l + k)
    (hy : ∀ j < l + k, ip y.val[j]! = x j ∧ Small 49 (x j)) :
    glaze.fips.Public.image p y ⦃ w => w.val.length = k ∧ AllRed w.val k ∧ vq w.val k = image A x ⦄ := by
  have big := hw.max
  have k8 := hA.2.2.1
  have l7 := hA.2.2.2.1
  have small (j : ℕ) (hj : j < l + k) : Small 49 (ip y.val[j]!) := (hy j hj).1 ▸ (hy j hj).2
  unfold glaze.fips.Public.image
  step as ⟨K, eK⟩
  step as ⟨L, eL⟩
  rw [hk] at eK; rw [hl] at eL
  have first : glaze.fips.Public.image_loop0 ⟨0#usize, L⟩ y (alloc.vec.Vec.with_capacity _ L) ⦃ r =>
      AllRed r.val L.val ∧ ∀ i < L.val, rq r.val[i]! = toRq (ip y.val[i]!) ⦄ :=
    Glaze.Comb.reduce_rows hw y L _ rfl (by simp; omega) (by omega) fun i hi => small i (by omega)
  step with first as ⟨y1, r1, e1⟩
  rw [eL] at r1 e1
  step with Glaze.Nonce.rows_spec core.clone.CloneU32 (fun _ => rfl) as ⟨w, lw⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have d1 : (alloc.vec.Vec.deref y1).val = y1.val := by simp
  step with Mldsa.times_spec p.a A (alloc.vec.Vec.deref y1) w.slice hA (d1 ▸ r1) (by rw [← eK]; exact lw.ge) as ⟨s, rs, es, ls⟩
  rw [Glaze.Nonce.wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have ls : s.val.length = k := ls.1.trans (lw.trans eK)
  have ev : vq y1.val l = modq (Vector.ofFn fun j : Fin l => x j) := Vector.ext fun j hj => by
    rw [vq, modq, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, e1 j hj, (hy j (by omega)).1]
  rw [d1, ev, Fips204.matrixVectorNTT_intt] at es
  unfold glaze.fips.Public.image_loop1
  refine index_loop _ (fun u (r : Vec Poly) => r.val.length = k ∧ ∀ j < k, Red r.val[j]! ∧ rq r.val[j]! =
    if j < u then Vector.zipWith (· + ·) (rq s.val[j]!) (toRq (ip y.val[l + j]!)) else rq s.val[j]!) _ _ _ _ (by simp)
    ⟨ls, fun j hj => ⟨rs.2 j hj, by simp⟩⟩ ?_ ?_
  · rintro j it it' r hj e ⟨n, a⟩
    have hj : j.val < k := eK ▸ hj
    simp only [glaze.fips.Public.image_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step with slice_read y m (by omega) as ⟨u, eu⟩
    step with Glaze.Comb.fips_reduce_spec u (eu ▸ small _ (by omega)) as ⟨v, v1, v2⟩
    step as ⟨b, back, eb, ebk⟩
    have eb : b = r.val[j.val]! := by rw [eb, getElem!_pos]
    step with Mldsa.add_assign_spec b v (eb ▸ (a _ hj).1) v1 as ⟨c, c1, c2⟩
    refine ⟨_, rfl, by simp [ebk, n], fun i hi => ?_⟩
    have get : (back c).val[i]! = if i = j.val then c else r.val[i]! := by
      rw [ebk, alloc.vec.Vec.set_val_eq]
      split_ifs with d
      · rw [d, getElem!_pos _ _ (by simp; omega)]; simp
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos]
    rw [get]
    split_ifs with d1 d2 d3
    · exact ⟨c1, by rw [c2, eb, (a _ hj).2, if_neg (by omega), v2, eu, em, eL, d1]⟩
    · omega
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_pos (by omega)]⟩
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_neg (by omega)]⟩
  · rintro it it' r e ⟨n, a⟩
    simp only [glaze.fips.Public.image_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, n, ⟨n.ge, fun j hj => (a j hj).1⟩, ?_⟩
    unfold image Fips204.add
    rw [← es]
    unfold vq modq
    refine Vector.ext fun j hj => ?_
    rw [Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, (a j hj).2,
      if_pos (by omega), (hy _ (by omega)).1]

end Refine.GlazeJoined.Held

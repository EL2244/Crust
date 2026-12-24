import Refine.PingoHelped.Proof.Ahead.Called
/-! # Helpers ahead: Coin, the second part and Open -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Holder (put blocking)
variable {Γ : Family}

theorem namedP : Named blocks.PAD "pingo/helped-pad-p" := by
  unfold blocks.PAD; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem namedL : Named blocks.TWIN "pingo/helped-pad-l" := by
  unfold blocks.TWIN; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem holds_one {l : List field.Fe} {d w} (e : l = [d]) (h : Is d w) : Holds l [w] := e ▸ ⟨by simpa using h.1, by simpa using h.2⟩
theorem holds_to {l l' v} (h : Holds l v) (e : l' = l) : Holds l' v := e ▸ h
theorem halved_length (μ : List F) : ∀ n l X Y h, (halved μ n l X Y h).length = 2 * n + 1
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => by simp only [halved, List.length_cons, halved_length μ n]; omega
theorem flat_putF (v : List F) : (v.flatMap putF).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.flatMap_cons, List.length_append, ih, putF, le_length, List.length_cons]; omega
theorem left_move {H : Holder Γ} {O p q r b a y} (h : Left' H O p q (put r b .used) b a y) : Left' H O p q r b a y := by
  rcases y with e | v
  · exact h
  · obtain ⟨out, u, w, e1, e2, e3, e4⟩ := h
    exact ⟨out, u, w, e1, e2, e3, e4.move rfl rfl rfl⟩
theorem left_ok {H : Holder Γ} {O p r} {q : pool.Ready} {b : Usize} {back : blocks.Block → alloc.vec.Vec blocks.Block} (hb : back = q.pool.blocks.set b) {out u v y s}
    (e : bytes out.val = v) (h : BlockIs H O r b.val u y) :
    Left' H O p q r b.val (.Ok out, { p with stage := .Ready { q with pool := { q.pool with blocks := back u } } }) (.ok ((v, y), s)) :=
  ⟨out, u, _, rfl, e, by rw [hb]; simp, h⟩
/-- The bytes of a request that name the call. -/
theorem call_cut (hw : Words64) (req : Slice U8) (n : Usize) (hn : n.val ≤ 17) (h2 : 2 ≤ req.length) (hl : 50 + 2 * n.val ≤ ((bytes req.val).drop 2).length)
    {γ : Type} (k : Slice U8 → Result γ) {Q : Result γ → Prop} (go : ∀ s : Slice U8, bytes s.val = ((bytes req.val).drop 2).take (50 + 2 * n.val) → Short s → Q (k s)) :
    Q (do let i ← 4#usize + names.HASH; let i1 ← 2#usize * n; let i2 ← i + i1
          let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req ⟨2#usize, i2⟩; k s) := by
  have big := hw.max
  have hh : names.HASH.val = 48 := by simp [names.HASH]
  obtain ⟨i, e1, h1⟩ := spec_imp_exists (Usize.add_spec (x := 4#usize) (y := names.HASH) (by rw [hh]; simp; omega))
  obtain ⟨j, e2, h2'⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := n) (by simp; omega))
  have v8 : i.val = 52 ∧ j.val = 2 * n.val := ⟨by rw [h1, hh]; rfl, by rw [h2']; rfl⟩
  obtain ⟨l, e3, h3⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := j) (by omega))
  have rl : l.val ≤ req.val.length := by simp at hl; omega
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req ⟨2#usize, l⟩ ⦃ s =>
      bytes s.val = ((bytes req.val).drop 2).take (50 + 2 * n.val) ∧ Short s ⦄ := by
    step as ⟨s, g1, g2⟩
    refine ⟨?_, by simp only [Short]; scalar_tac⟩
    rw [g1, ← bytes_drop, ← bytes_take, List.slice]; congr 2; omega
  obtain ⟨s, e4, h4⟩ := spec_imp_exists cut
  simp only [e1, e2, e3, e4, bind_tc_ok]
  exact go s h4.1 h4.2

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
theorem coin_step (x : Slice U8) : Runs (blocks.Pool.coin p x) (Holder.blocking (fun r _ => r) (H.coin O) (bytes x.val) s) (Gave (Stands key H O live)) := by
  have hk := h.1; have hz := h.2.1; have hw := c.c.words; have big := hw.max; have f := c.c.facts
  unfold blocks.Pool.coin
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk]
  rcases e : p.stage with _ | _ | _ | _ | _ | q | _ <;> first | exact unready h (by simp [e]) _ _ _ | skip
  obtain ⟨r, rfl, hq⟩ := h.ready e
  refine block_frame hk hz hq x _ _ (fun _ _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q rd s hb hl hs h2 hu hq hused
  replace hu := hu.move (r' := put r b.val .used) rfl rfl rfl
  generalize r.x.blocks[b.val]! = y at hu ⊢
  refine Runs.mono (R := Left' H O p q (put r b.val .used) b.val) ?_ fun _ _ _ => left_move
  rw [show H.coin O r b.val y = H.coin O (put r b.val .used) b.val y from rfl]
  generalize put r b.val .used = r at hu hq ⊢
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rcases u with _ | _ | _ | _ | own | _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | y | _ | _ | _ | _ <;> first | exact hu.elim | exact Runs.ok rfl | skip
  obtain ⟨ho, hr⟩ := hu
  have rg := c.rigged hz; have zn := hz.2.2.2.2.2.1; have zb := hz.2.2.1
  have lb : b.val < q.pool.blocks.val.length := hq.lengths.1 ▸ hb
  have bp : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  simp only [Holder.coin]
  rw [run_bind, run_need, hz.1]
  by_cases co : H.Z.coin = true
  swap
  · rw [if_neg co, if_neg co]; exact Runs.ok rfl
  rw [if_pos co, if_pos co]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind]
  refine (called_reads c hz hq b hb ho hl).bind ?_ fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rintro ⟨seen, all⟩ r3 ⟨w, l⟩ s3 - ⟨g1, g2, g3, g4, g5⟩ - -
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine call_cut hw x p.z.signers (by omega) h2 (by rw [zn, ← hs]; exact g5) _ (Q := fun t => Runs t _ _) fun cut hc sc => ?_
  rw [zn, ← hs] at hc
  refine Runs.some (spec_bind (first_view_spec hw own.ct cut sc all.deref (by rw [deref_val]; exact g4)) fun a ha => ?_)
  rw [hc, deref_val, g2, ho.1] at ha
  rw [parts_eq', bind_tc_ok]
  step as ⟨n, hn⟩
  step with coin_spec rg q.pool.pid n as ⟨pt, hpt⟩
  step with among_spec c hz hq.1 as ⟨wt, sm, iw, _⟩
  step with mul_is iw hpt as ⟨m, hm⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  step with staged_spec a as ⟨v, hv⟩
  refine spec_bind (pad_spec rg namedP _ (by omega) _ _ (holds_one rfl hm)) fun t ht => ?_
  step as ⟨_, back, _, hback⟩
  refine spec_bind (write_spec hw _ (holds_to ht (by simp)) (by simp [padded])) fun out hout => (spec_ok _).2 (left_ok hback ?_ ⟨ho, hr, ?_, co⟩)
  · rw [hout, deref_val, hv, ha, zn, hn, zb, hq.2.1.1]; simp [Holder.covered, Holder.both, paddedL]; rfl
  · obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := g1
    exact ⟨a1, a2, a3, a4, a5, ha, a7⟩
theorem second_step (x : Slice U8) : Runs (blocks.Pool.second p x) (Holder.blocking (fun r _ => r) (fun _ _ => H.second) (bytes x.val) s) (Gave (Stands key H O live)) := by
  have hk := h.1; have hz := h.2.1; have hw := c.c.words; have big := hw.max
  unfold blocks.Pool.second
  rcases e : p.stage with _ | _ | _ | _ | _ | q | _ <;> first | exact unready h (by simp [e]) _ _ _ | skip
  obtain ⟨r, rfl, hq⟩ := h.ready e
  refine block_frame hk hz hq x _ _ (fun _ _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q rd s hb hl hs h2 hu hq hused
  generalize r.x.blocks[b.val]! = y at hu ⊢
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rcases u with _ | _ | _ | _ | _ | ⟨own, seen⟩ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | _ | ⟨y, w⟩ | _ | _ | _ <;>
    first | exact hu.elim | exact Runs.ok rfl | skip
  obtain ⟨ho, hr, ⟨a1, a2, a3, a4, a5, a6, -, -, a9⟩, co⟩ := hu
  obtain ⟨cl, m, er, hc, hm, lm⟩ := hr co
  have lb : b.val < q.pool.blocks.val.length := hq.lengths.1 ▸ hb
  simp only [Holder.second]
  rw [run_bind]
  refine (field_reads hl).bind (fun v r4 ζ s4 _ hv l4 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (done_spec l4) ?_)
  rintro _ rfl
  rw [run_bind, run_done]
  by_cases emp : s4 = []
  swap
  · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, core.option.Option.take, er, uncurry_apply_pair,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, hk, values.Held.impl.basis, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.some (spec_bind c.c.party_spec fun i hi => spec_bind (start_spec hw seen.first hv i) fun g hg => ?_)
  refine spec_bind (second_spec hw (hq.2.1.2.2.2.2.1.basis co) hc _ (holds_to hm (by simp)) hv g lm) fun t ht => ?_
  have lt : (secondPart y.rest.1 ζ (bytes g.val) y.rest.2).length = 11 := halved_length ..
  refine spec_bind (write_spec hw _ (holds_to ht (by simp)) (by omega)) fun out hout => ?_
  rw [vec_clone, bind_tc_ok]
  step as ⟨_, back, _, hback⟩
  rw [hg, a6, hi] at hout lt
  exact left_ok hback hout ⟨ho, ⟨a1, a2, a3, a4, a5, a6, hv, hout, a9⟩, co, by rw [flat_putF]; exact congrArg (32 * ·) lt⟩

end Refine.PingoHelped.Ahead

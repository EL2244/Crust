import Refine.FrazilRobust.Proof.Ahead.Ready
/-! # A step in the batch or in the run -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_slice passed_on)

theorem tested_eq (r : Res Unit) : ahead.tested r = ok (decide (r = .Err .Test)) := by
  rcases r with _ | e
  · simp [ahead.tested]
  · cases e <;> simp [ahead.tested]
theorem no_cut (x : Usize) : (core.num.Usize.saturating_sub x 0#usize).val = x.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  exact (usize_mk_val _ (by scalar_tac)).trans (by simp)
theorem blanked_eq (reply : Slice U8) (cut : Usize) (h : cut.val = reply.val.length) : ahead.blanked reply cut ⦃ v => v.deref = reply ⦄ := by
  unfold ahead.blanked ahead.blanked_loop
  step as ⟨v, hv⟩
  refine index_loop _ (fun k u => u = v ∧ k = cut.val) _ _ _ _ (by simp [h, hv]) ⟨rfl, rfl⟩ (fun i _ _ _ hi _ c => by simp [hv] at hi; omega) ?_
  rintro it it' _ en ⟨rfl, -⟩
  simp only [ahead.blanked_loop.body, en, bind_tc_ok, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨_, rfl, Slice.ext _ _ (by simp [hv])⟩
theorem setIn_fits {n b K} (h : setIn n b = some K) : K.Pairwise (· < ·) ∧ K.length ≤ 8 ∧ ∀ y ∈ K, y < n := by
  obtain ⟨h, l⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨List.pairwise_lt_range.filter _, by simpa using l, fun y hy => List.mem_range.1 (List.mem_of_mem_filter hy)⟩

variable [X : Ext] [L : Laws]
/-- The run after the audited set is marked. -/
theorem run_tail (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (F : b.AllFormed) (T : b.Tied) (pos : 0 < b.work.source.order.attempts.val)
    (none' : ∀ x ∈ b.shelf.held (bytes b.work.digest.val), ∀ a ∈ x.attempts.val, a = none) (st : stock.Stock) (hs : st.val = b.shelf) (r : Run) (O : Opening)
    (hO : O.rows.val.length = min b.work.source.slots.val b.work.source.order.attempts.val) (count : Usize) (hc : count.val = b.work.source.order.attempts.val) :
    Follows (γ := Res (alloc.vec.Vec U8) × Ahead × stock.Stock) (do
      let b2 ← seed_engine.run.firm.Run.has_passed r O.check
      if b2 then
        let shown ← ahead.all_shown O b.work.source r count
        let s1 ← seed_engine.run.firm.Run.views r
        let a ← Slice.index_usize s1 r.done
        Ahead.pass { (off b).work with last := a } b.holder st shown
      else
        let (x, run2) ← Run.send r b.holder.keys
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch x
        match cf1 with
        | .Continue val => ok (.Ok val, { b.work with stage := .Run run2 O }, st)
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame Abort) residual
          ok (r1, (off b).work, st)) (fun y => After b.holder y.1 y.2.1 b.holder y.2.2) (do
      let passed ← inside (ask (seed_engine.run.firm.Run.has_passed r O.check))
      if passed then
        let views ← inside (ask (seed_engine.run.firm.Run.views r))
        inside (demand ((∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < r.store.publics.val.length ∧ Sized (256 * inSlotOf b.work.source.order.attempts.val
          b.work.source.slots.val a.2) (2 ^ 17) ((heardIn r.store.publics).wide a.1.shown.val)) ∧ r.done.val < views.val.length))
        modify fun b => { b with work.last := views.val[r.done.val]! }
        passes (openedU (heardIn r.store.publics) b.work.source O)
      else
        let y ← sends r b.holder.keys
        modify fun b => { b with work.stage := .Run y.2 O }
        pure y.1) b := by
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  refine .ask fun passed e => ?_
  rw [e, bind_tc_ok]
  cases passed
  · rw [if_neg (by simp), if_neg (by simp)]
    refine sends_rule (fun out r2 e => .modify (.pure ?_)) fun err r2 e => ?_ <;> simp only [e, bind_tc_ok, go_on, stop_at, passed_on, uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C.shelf, ⟨I, recalls_to C.source.2 rfl⟩, C.nonces, C.kits, C.audited, F, T, pos, none', hO⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩
  rw [if_pos rfl, if_pos rfl]
  refine .ask fun views e => .demand fun ⟨d1, d2⟩ => .modify (.step (all_shown_spec W R I O r count hc hO d1) fun shown he => ?_)
  rw [e, bind_tc_ok, at_slice _ _ d2, bind_tc_ok, getElem!_pos views.val _ d2]
  exact pass_spec W (b := { b with work.last := views.val[r.done.val] }) H ⟨C.shelf, ⟨I, recalls_to C.source.2 rfl⟩, C.nonces, C.kits, C.audited, trivial⟩ F T pos
    st hs shown (hc ▸ he) fun y hy => opened_bounded (counts_of W R.robust I) hO d1 hy

theorem in_run_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (st : stock.Stock) (hs : st.val = b.shelf) {r O}
    (S : b.work.stage = .Run r O) (reply) :
    Follows (Ahead.in_run (off b).work b.holder st (r, O) reply) (fun y => After b.holder y.1 y.2.1 b.holder y.2.2) (inRun r O reply) b := by
  have C := core_of B
  obtain ⟨F, T, pos, none', hO⟩ := show b.AllFormed ∧ _ by simpa only [S] using B.stage
  have N := (counts_of W (holder_row H).robust C.source.1).attempts
  obtain ⟨l, hl, ll, -⟩ := formed_list C F pos
  have hc : (alloc.vec.Vec.len (off b).work.nonces).val = b.work.source.order.attempts.val := by simp [off, hl, ll]
  obtain ⟨rule, er⟩ := rule_view
  unfold inRun Ahead.in_run phaseOf
  refine .get (.ask fun φ e => .ask fun ⟨x, r'⟩ e' => .ask fun φ' e'' => ?_)
  simp only [uncurry_apply_pair, e, bind_tc_ok, done_eq, er, holds_eq, ite_self, if_true, lift_eq]
  refine .step (blanked_eq reply _ (by simp [no_cut])) fun v hv => ?_
  dsimp only at e''
  simp only [hv, e', e'', bind_tc_ok, uncurry_apply_pair, tested_eq, phase_eq, phase_ne, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  rcases x with _ | err
  swap
  · simp only [stop_at, bind_tc_ok, passed_on]
    by_cases c : (.Err err : Res Unit) = .Err .Test ∧ φ = .Working ∧ φ' = .Closed
    · rw [if_pos c, if_pos c.1, if_neg (· c.2.1), if_neg (· c.2.2)]
      exact .becomes (.pure ((spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, B.shelf, ⟨B.source.1, recalls_to B.source.2 rfl⟩, B.nonces, B.kits, B.audited, F, T, pos, none', hO⟩))
    · rw [if_neg c]
      refine .clear (by rintro _ ⟨⟩) ?_
      rintro _ ⟨⟩
      split_ifs <;> first | exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩ | exact absurd ⟨‹_›, by tauto⟩ c
  rw [if_neg (by simp), if_neg (c := _ ∧ _ ∧ _) (by simp)]
  refine .clear (fun _ _ => ?_) (by rintro _ ⟨⟩)
  simp only [go_on, bind_tc_ok]
  by_cases c : r'.done.val = 1 ∧ φ = .Working
  swap
  · rw [if_neg c, show ∀ (α : Type) (a z : α), (if r'.done = 1#usize then if φ = .Working then a else z else z) = z from fun _ _ _ => by
      split_ifs; exacts [absurd ⟨by scalar_tac, ‹_›⟩ c, rfl, rfl]]
    exact run_tail W H C F T pos none' st hs r' O hO _ hc
  rw [if_pos c, if_pos (by scalar_tac), if_pos c.2]
  refine .ask fun bits e => ?_
  rw [e, bind_tc_ok]
  refine .step (P := fun _ => True) (by step; simp [no_cut]) fun loose _ => ?_
  simp only [Ahead.mark, er, holds_eq, bind_tc_ok, if_true, bind_assoc]
  refine .step (((L.sets W).2 _ (by rw [hc]; exact N)).2.1 bits).1 fun x hx => .clear (fun K eK => ?_) fun err eK => ?_ <;> rw [hc, eK] at hx
  swap
  · simp only [matches_err' hx, stop_at, bind_tc_ok, passed_on, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩
  obtain ⟨u, rfl, hu⟩ := matches_ok' hx
  have fit := setIn_fits (K := K) (by cases e : setIn _ _ <;> rw [e] at eK <;> cases eK; rfl)
  simp only [go_on, bind_tc_ok, uncurry_apply_pair, words_to hu]
  exact .becomes (run_tail W (b := { b with work.audited := u }) H ⟨C.shelf, ⟨C.source.1, recalls_to C.source.2 rfl⟩, C.nonces, C.kits,
    ⟨hu ▸ fit.1, by simpa [← hu, off] using fit.2.1, fun y hy => fit.2.2 _ (hu ▸ mem_nats hy)⟩, trivial⟩ F T pos none' st hs r' O hO _ hc)

/-- The batch after its next message is formed. -/
theorem batch_tail {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (C : Core b) (st : stock.Stock) (hs : st.val = b.shelf) (r : Run) {Y}
    (S : Shaped b.work.source Y) (room : b.shelf.length < 64) (all : ∀ x ∈ b.work.nonces.val, x.isSome) (out : alloc.vec.Vec U8) :
    Follows (γ := Res (alloc.vec.Vec U8) × Ahead × Holder × stock.Stock) (do
      let p1 ← seed_engine.run.firm.Run.phase r
      if p1 = .Locked then
        if b.work.nonces.val = [] then ok (.Ok out, { b.work with stage := .Batch r Y }, b.holder, st) else
          let s ← Terms.small b.holder.keys.terms
          let (r1, self2) ← Ahead.form (off b).work s.m r Y
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf2 with
          | .Continue _ =>
            let (a, self3, h1) ← Ahead.root self2 b.holder
            let val1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a.to_slice
            ok (.Ok val1, { self3 with stage := .Batch r Y }, h1, st)
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame Abort) residual
            ok (r2, self2, b.holder, st)
      else ok (.Ok out, { b.work with stage := .Batch r Y }, b.holder, st)) (fun y => After b.holder y.1 y.2.1 y.2.2.1 y.2.2.2) (do
      let φ ← inside (ask (seed_engine.run.firm.Run.phase r))
      let b ← get
      inside (demand ((bytes out.val).length < 2 ^ 60))
      let root ← if φ = .Locked ∧ b.work.nonces.val ≠ [] then rooted r Y else pure []
      modify fun b => { b with work.stage := .Batch r Y }
      pure (bytes out.val ++ root)) b := by
  have R := holder_row H
  have := huge E.words
  refine .ask fun φ e => .get (.demand fun lo => ?_)
  rw [e, bind_tc_ok]
  by_cases c : φ = .Locked ∧ b.work.nonces.val ≠ []
  swap
  · rw [if_neg c, show ∀ (α : Type) (a z : α), (if φ = .Locked then if b.work.nonces.val = [] then a else z else a) = a from fun _ _ _ => by
      split_ifs; exacts [rfl, absurd ⟨‹_›, ‹_›⟩ c, rfl]]
    exact .value (.modify (.pure ((spec_ok _).2 ⟨by simp, rfl, hs, rfl, rfl, C.shelf, ⟨C.source.1, recalls_to C.source.2 rfl⟩, C.nonces, C.kits, C.audited,
      S, room, all, fun u v => absurd ⟨ok_inj (e.symm.trans u), v⟩ c⟩)))
  rw [if_pos c, if_pos c.1, if_neg c.2]
  refine .step (small_m R) fun m hm => .bind (fun root t u => ?_) fun err t u => ?_ <;>
    obtain ⟨A, form, spec⟩ := rooted_spec E H C m.m (hm.trans R.deg.symm) r S all c.2 _ u
  swap; · obtain ⟨_, -, ⟨⟩, -⟩ := spec_imp_exists spec
  simp only [form, bind_tc_ok, uncurry_apply_pair, go_on]
  refine .modify (.pure (spec_bind spec ?_))
  rintro ⟨a, _, _⟩ ⟨⟨⟩, rfl, rfl, et, C', F, all'⟩
  dsimp only at et C' F all' ⊢
  refine spec_bind (extend_spec out _ (by simp at lo ⊢; omega)) fun v hv => (spec_ok _).2 ⟨by simp [hv], rfl, by rw [et]; exact hs, by rw [et], rfl, C'.shelf,
    ⟨C'.source.1, recalls_to C'.source.2 rfl⟩, C'.nonces, C'.kits, C'.audited, by rw [et]; exact S, by rw [et]; exact room, all', fun _ _ => F⟩

theorem in_batch_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (st : stock.Stock) (hs : st.val = b.shelf) {r Y}
    (S : b.work.stage = .Batch r Y) (reply) :
    Follows (Ahead.in_batch (off b).work b.holder st (r, Y) reply) (fun y => After b.holder y.1 y.2.1 y.2.2.1 y.2.2.2) (inBatch aes r Y reply) b := by
  have W := E.words
  have C := core_of B
  have R := holder_row H
  obtain ⟨shaped, room, all, F⟩ := show Shaped _ _ ∧ _ by simpa only [S] using B.stage
  unfold inBatch Ahead.in_batch phaseOf
  refine .ask fun φ e => ?_
  simp only [uncurry_apply_pair, e, bind_tc_ok, phase_eq, phase_ne, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, empty_eq, lift_eq, tested_eq]
  by_cases c : φ = .Locked
  · rw [if_pos c, if_pos c]
    exact .last (ready_spec W H C st hs r shaped room (F (c ▸ e)) reply) fun ⟨_, _, _, _, _⟩ _ h => (spec_ok _).2 h
  rw [if_neg c, if_neg c]
  refine .get (.ask fun ⟨x, r'⟩ e' => .ask fun φ' e'' => ?_)
  dsimp only at e''
  simp only [e', bind_tc_ok, uncurry_apply_pair]
  refine .step (P := fun f : Bool => f = true ↔ x = .Err .Test ∧ (φ' = .Apart ∨ φ' = .Closed)) ?_ fun f hf => ?_
  · rw [e'', bind_tc_ok]; split
    · cases φ' <;> simp [*]
    · simp [*]
  rcases x with _ | err
  swap
  · simp only [stop_at, bind_tc_ok, passed_on]
    by_cases d : (.Err err : Res Unit) = .Err .Test ∧ (φ' = .Apart ∨ φ' = .Closed) ∧ (φ = .Joining ∨ φ = .Working)
    · rw [if_pos d, if_pos (hf.2 ⟨d.1, d.2.1⟩), show ∀ (α : Type) (a z : α), (if ¬ φ = .Joining then if ¬ φ = .Working then a else z else z) = z from
        fun _ _ _ => by split_ifs; exacts [rfl, rfl, by tauto]]
      exact .value (batch_tail E H C st hs r' shaped room all (alloc.vec.Vec.new U8))
    · rw [if_neg d]
      refine .clear (by rintro _ ⟨⟩) ?_
      rintro _ ⟨⟩
      split_ifs <;> first | exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩ | exact absurd ⟨(hf.1 ‹_›).1, (hf.1 ‹_›).2, by tauto⟩ d
  rw [if_neg (by simp [hf]), if_neg (c := _ ∧ _ ∧ _) (by simp)]
  refine .clear (fun _ _ => ?_) (by rintro _ ⟨⟩)
  simp only [go_on, bind_tc_ok]
  have rest (b' : Bench) (eh : b'.holder = b.holder) (es : b'.shelf = b.shelf) (src : b'.work.source = b.work.source) (C' : Core b')
      {k : Res (alloc.vec.Vec U8) × Run → Result (Res (alloc.vec.Vec U8) × Ahead × Holder × stock.Stock)} {f : Bytes × Run → Acts Bench Bytes}
      (hk : ∀ out r2, Follows (k (.Ok out, r2)) (fun y => After b.holder y.1 y.2.1 y.2.2.1 y.2.2.2) (f (bytes out.val, r2)) b')
      (he : ∀ e r2, k (.Err e, r2) = ok (.Err e, (off b').work, b.holder, st)) :
      Follows (Ahead.cover (off b').work b.holder r' Y >>= fun r2 => Run.send r2 b.holder.keys >>= k) (fun y => After b.holder y.1 y.2.1 y.2.2.1 y.2.2.2)
        (get >>= fun b'' => Y.kits.val.zipIdx.foldlM (covers b'') r' >>= fun r2 => sends r2 b.holder.keys >>= f) b' := by
    refine .get (.both (eh ▸ cover_spec (b := off b') (eh ▸ R) (eh ▸ (show Counts _ b'.work.source from src ▸ counts_of W R.robust C.source.1)) r' (src ▸ shaped) b') ?_ (by rintro _ _ _ ⟨⟩))
    rintro r2 _ _ ⟨⟩
    refine sends_rule (fun out r3 e => by rw [e, bind_tc_ok]; exact hk _ _) fun err r3 e => ?_
    rw [e, bind_tc_ok, he]; exact (spec_ok _).2 ⟨rfl, eh.symm, hs.trans es.symm, rfl, rfl, C'⟩
  by_cases d : φ = .Joining ∧ φ' = .Working
  · rw [if_pos d, if_pos d.1, e'', bind_tc_ok, if_pos d.2]
    refine .modify (.step (draw_spec E (b := off b) H C) ?_)
    rintro _ ⟨rfl, C', all'⟩
    refine rest (drawnAll aes b) rfl rfl rfl C' (fun out r2 => ?_) fun _ _ => ?_ <;> simp only [uncurry_apply_pair, go_on, stop_at, bind_tc_ok, passed_on]
    exacts [batch_tail E (b := drawnAll aes b) H C' st hs r2 shaped room all' out, rfl]
  · rw [if_neg d, e'', bind_tc_ok, show ∀ (α : Type) (a z : α), (if φ = .Joining then if φ' = .Working then a else z else z) = z from fun _ _ _ => by
      split_ifs; exacts [absurd ⟨‹_›, ‹_›⟩ d, rfl, rfl], bind_tc_ok]
    refine rest b rfl rfl rfl C (fun out r2 => ?_) fun _ _ => ?_ <;> simp only [uncurry_apply_pair, go_on, stop_at, bind_tc_ok, passed_on]
    exact batch_tail E H C st hs r2 shaped room all out

omit X L in
theorem signer_only {h h' : Holder} (e : h' = { h with signer := h'.signer }) : h' = { h with signer := h'.signer, crew := h'.crew } := by rw [e]
omit X L in
theorem ending {h : Holder} {c : Result (Res (alloc.vec.Vec U8) × Ahead × Holder × stock.Stock)} {x : Acts Bench Bytes} {b} {k}
    (hc : Follows c (fun y => After h y.1 y.2.1 y.2.2.1 y.2.2.2) x b) (ho : ∀ v A h st, k (.Ok v, A, h, st) = ok (.Ok v, A, h, st))
    (he : ∀ e (t : Bench) st, st.val = t.shelf → k (.Err e, (off t).work, t.holder, st) ⦃ y => y.1 = .Err e ∧ y.2.1 = t.ended.work ∧ y.2.2.1 = t.holder ∧
      y.2.2.2.val = t.ended.shelf ⦄) :
    Does (bytes ·.val = ·) (Benched h) (c >>= k) (tryCatch x fun e => do modify Bench.ended; throw e) b := by
  refine Follows.catch' (fun a t e => spec_bind (hc _ e) ?_) fun err t e => .modify (.throw (spec_bind (hc _ e) ?_))
  · rintro ⟨r, A, h', st⟩ ⟨m, rfl, hs, eh, rfl, fit⟩
    obtain ⟨v, rfl, m⟩ := matches_ok' m
    rw [ho]; exact (spec_ok _).2 ⟨m, rfl, rfl, hs, fit, signer_only eh⟩
  · rintro ⟨r, A, h', st⟩ ⟨m, rfl, hs, eh, rfl, C⟩
    obtain rfl := matches_err' m
    refine spec_mono (he err t st hs) ?_
    rintro ⟨_, _, _, _⟩ ⟨rfl, rfl, rfl, s⟩
    exact ⟨rfl, rfl, rfl, s, ended_fit C, signer_only eh⟩
theorem step_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (st : stock.Stock) (hs : st.val = b.shelf) (reply) :
    Does (bytes ·.val = ·) (Benched b.holder) (Ahead.step b.work b.holder st reply) (stepped aes reply) b := by
  unfold stepped Ahead.step
  refine Follows.get ?_
  simp only [core.mem.replace, uncurry_apply_pair]
  have stop (e : Abort) (t : Bench) (st : stock.Stock) (hs : st.val = t.shelf) : (do
      let (self2, stock3) ← Ahead.end (off t).work st
      ok ((.Err e : Res (alloc.vec.Vec U8)), self2, t.holder, stock3)) ⦃ y => y.1 = .Err e ∧ y.2.1 = t.ended.work ∧ y.2.2.1 = t.holder ∧ y.2.2.2.val = t.ended.shelf ⦄ :=
    spec_bind (end_spec (off t) st hs) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, h.1, rfl, h.2⟩
  cases S : b.work.stage with
  | Batch r Y =>
    refine ending (in_batch_spec E H B st hs S reply) (fun _ _ _ _ => ?_) fun e t st hs => ?_ <;>
      simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
    exact stop e t st hs
  | Run r O =>
    have := ending (k := fun y => do
        let c ← core.result.Result.is_err y.1
        if c then do let (self2, stock3) ← Ahead.end y.2.1 y.2.2.2; ok (y.1, self2, y.2.2.1, stock3) else ok y)
      (Follows.last (k := fun y => ok (y.1, y.2.1, b.holder, y.2.2)) (in_run_spec E.words H B st hs S reply) fun _ _ h => (spec_ok _).2 h)
      (fun _ _ _ _ => by simp [core.result.Result.is_err]) fun e t st hs => by
        simp only [core.result.Result.is_err, bind_tc_ok, if_true]; exact stop e t st hs
    simp only [bind_assoc, bind_tc_ok] at this
    exact this
  | _ => exact .throw ((spec_ok _).2 ⟨rfl, by rw [← S], rfl, hs, B, rfl⟩)

end Refine.FrazilRobust.Proof.Ahead

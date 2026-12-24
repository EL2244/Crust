import Refine.Ogive.Proof.Blocks.Commit
/-! # Take -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : keeper.Keeper} {K : Keeper}

/-- The start of Open and Take: the head, the block and the pool. -/
theorem on_block {α β : Type} {R : α → β → Prop} (h : IsKeeper x K) (b : Slice U8) (step : Keeper → Block → ℕ → Step (Keeper × β))
    (next : pack.Reader → Array U8 16#usize → U16 → Usize → keeper.Keeper → block.Block → Usize → Result (Res α × keeper.Keeper))
    (hn : ∀ rd id a k x' K' z y n, At rd 19 .Malformed → 19 ≤ b.length → readHead (bytes b.val) = (bytes id.val, a.val, k.val) →
      IsKeeper x' K' → IsBlock K'.s.g.τ z y → y.pool = bytes id.val → y.first = a.val → K'.blocks.length < 16 →
      K'.load + y.count ≤ 1024 → n.val < K'.pools.length → next rd id a k x' z n ⦃ r x'' =>
        match step K' y n.val with
        | .ok (K'', v) => Moves IsKeeper R (K'', .ok v) r x''
        | .error w => Moves IsKeeper R (K', .error w) r x'' ⦄) :
    (do let r ← pack.Reader.new Abort.Malformed
        let (r1, r2) ← block.read_head r b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | .Continue val =>
          let (id, first, count) := val
          let (r3, self1) ← block.Keeper.take_block x id first
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | .Continue val1 =>
            let r4 ← keeper.Keeper.pool self1 id
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf2 with
            | .Continue val2 => next r2 id first count self1 val1 val2
            | .Break residual =>
              let r5 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
                (core.convert.FromSame Abort) residual
              ok (r5, self1)
          | .Break residual =>
            let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
              (core.convert.FromSame Abort) residual
            ok (r4, self1)
        | .Break residual =>
          let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
            (core.convert.FromSame Abort) residual
          ok (r3, x)) ⦃ r x' => Moves IsKeeper R (K.onBlock (bytes b.val) step) r x' ⦄ := by
  unfold Keeper.onBlock
  refine spec_bind (reader_new _) fun r0 h0 => spec_bind (read_head_spec h0 b) ?_
  rintro ⟨_, rd⟩ (⟨c, rfl⟩ | ⟨c, id, a, k, rfl, hrd, eh, -⟩)
  · simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    rw [if_pos (by simpa using c)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg (by simpa using c), eh]
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  refine spec_bind (take_block_spec h id a) ?_
  rintro ⟨r, x'⟩
  simp only [uncurry_apply_pair]
  cases takeOut K.blocks fun y => y.pool = bytes id.val ∧ y.first = a.val with
  | none =>
    rintro ⟨rfl, rfl⟩
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  | some u =>
  obtain ⟨y, rest⟩ := u
  rintro ⟨z, rfl, hz, e1, e2, h', r16, rl⟩
  simp only [bind_tc_ok, branch_ok]
  refine spec_bind (pool_spec h' id) fun r hr => ?_
  rcases hr.cases with ⟨n, _, rfl, en, rfl⟩ | ⟨w, rfl, en⟩
  · rw [en, step_ok]
    simp only [bind_tc_ok, branch_ok]
    refine spec_mono (hn rd id a k x' _ z y n hrd c eh h' hz e1 e2 r16 rl (Keeper.pool_ok en).1) ?_
    rintro ⟨r, x''⟩
    cases step { K with blocks := rest } y n.val <;> exact fun k => k
  · rw [en, step_err]
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h'⟩
theorem take_loop_spec {τ : Terms} (k : Usize) (free : alloc.vec.Vec keeper.Attempt) {f : List Attempt} (hf : List.Forall₂ (IsAttempt τ) free.val f)
    (id : Array U8 16#usize) (a S : U16) (ct : Array U8 64#usize) (dr : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) {d : List (List Drawn)}
    (hd : List.Forall₂ (fun v d => AreDrawn τ v.val d) dr.val d) (w : alloc.vec.Vec (alloc.vec.Vec (Array U32 256#usize)))
    {l : List (Vec 6 Fq)} (hw : List.Forall₂ (fun y w => IsImage y.val w) w.val l) (ld : d.length = k.val) (ll : l.length = k.val)
    (ha : a.val + k.val ≤ 4096) (lf : f.length ≤ 1024) : block.Keeper.take_loop ⟨0#usize, k⟩ free id a dr S ct w ⦃ v =>
      List.Forall₂ (IsAttempt τ) v.val (f ++ upTo k.val fun m => ⟨bytes id.val, S.val, a.val + m, bytes ct.val, l[m]!, d[m]!⟩) ⦄ := by
  have big := usize_big
  unfold block.Keeper.take_loop
  refine index_loop _ (fun i (z : alloc.vec.Vec keeper.Attempt × alloc.vec.Vec (alloc.vec.Vec keeper.Drawn) ×
      alloc.vec.Vec (alloc.vec.Vec (Array U32 256#usize))) => z.2.1.val = dr.val.drop i ∧ z.2.2.val = w.val.drop i ∧
    List.Forall₂ (IsAttempt τ) z.1.val (f ++ upTo i fun m => ⟨bytes id.val, S.val, a.val + m, bytes ct.val, l[m]!, d[m]!⟩)) _ _ _ _
    (by simp) ⟨rfl, rfl, by simpa [upTo] using hf⟩ ?_ ?_
  · rintro i it it' ⟨v, dr', w'⟩ hi e ⟨e1, e2, r⟩
    dsimp only at e1 e2 r
    have l1 := hd.length_eq; have l2 := hw.length_eq; have l3 := r.length_eq
    simp only [block.Keeper.take_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (remove_at w' _ (by simp [e2]; omega)) ?_
    rintro ⟨y, w2⟩ ⟨y1, y2⟩
    refine spec_bind (remove_at dr' _ (by simp [e1]; omega)) ?_
    rintro ⟨u, dr2⟩ ⟨u1, u2⟩
    simp only [uncurry_apply_pair]
    have ci := cast16 i (by omega)
    step as ⟨j, ej⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at l3; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [u2, e1]
    · simp [y2, e2]
    · rw [hv', upTo_succ, ← List.append_assoc]
      exact rel_concat r ⟨⟨rfl, rfl, by rw [ej, ci], rfl⟩, rel_get hw (by simpa [e2] using y1), rel_get hd (by simpa [e1] using u1)⟩
  · rintro it it' ⟨v, dr', w'⟩ e ⟨-, -, r⟩
    simp only [block.Keeper.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, r⟩
theorem take_spec (hX : Computes φ) (h : IsKeeper x K) (b : Slice U8) :
    block.Keeper.take x b ⦃ r x' => Moves IsKeeper (fun _ _ => True) (K.take φ (bytes b.val)) r x' ⦄ := by
  have big := usize_big
  unfold block.Keeper.take Keeper.take
  refine on_block h b _ _ fun rd id a k x K z y n hrd c eh h hz e1 e2 r16 rl hn => ?_
  refine spec_bind (pools_index h n hn) fun p ⟨hp, _⟩ => ?_
  have ⟨w1, _, w3⟩ := hp.width
  have w4 : K.s.g.τ.width ≤ 4 := by rcases K.s.g.τ.width_cases with c | c <;> omega
  have ⟨o1, o2⟩ := hz.opened
  simp only [core.option.Option.take, uncurry_apply_pair, eh]
  revert o1
  cases z.opened with
  | none => intro o1; rw [← o1]; exact (spec_ok _).2 ⟨rfl, h⟩
  | some u =>
  obtain ⟨cms, sums, ct⟩ := u
  intro o1
  obtain ⟨s1, s2, s3⟩ := o2 _ o1.symm
  have cnt := hz.names.2.2.1
  rw [← o1]
  simp only [Option.map_some, must, step_ok, uncurry_apply_pair]
  split
  · rename_i c
    rw [need_neg (by simp [UScalar.eq_equiv] at c; omega)]; exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i ck
  have ek : k.val = y.count := by simp [UScalar.eq_equiv] at ck; omega
  rw [need_pos ek, step_ok]
  have seed := consts.2.2.1
  step as ⟨m, em⟩
  have em : m.val = 48 * K.s.g.τ.width := by scalar_tac
  by_cases c1 : 19 + m.val ≤ b.length
  swap
  · rw [take_err hrd b m c c1, need_neg (by rw [bytes_length, w1]; scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  refine spec_bind (take_ok hrd b m c1) ?_
  rintro ⟨_, rd'⟩ ⟨⟨sds, rfl, es⟩, hrd'⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, done_eq hrd']
  by_cases c2 : 19 + m.val = b.length
  swap
  · rw [if_neg c2, need_neg (by rw [bytes_length, w1]; scalar_tac)]
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_pos c2, need_pos (by rw [bytes_length, w1]; scalar_tac), step_ok]
  simp only [bind_tc_ok, branch_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, block.own_seed, kept_eq, if_true]
  have es' : sds.val = b.val.drop 19 := by rw [es, part, List.take_of_length_le (by simp; scalar_tac)]
  have cc := hz.count
  refine spec_bind (opened_sums_spec hX h.s.group p.pid _ a k _ _ _ (by omega) (by simpa using w3) (by simpa using s1)
    (by simp [es']; scalar_tac) (by rw [ek]; simpa using s2) (by simpa using s3)) fun r hr => ?_
  simp only [deref_val, vec_mk_val, hp.names.2.1, hp.places.1] at hr
  rw [show bytes sds.slice.val = (bytes b.val).drop 19 from (congrArg bytes es').trans (bytes_drop ..), ← e2] at hr
  rcases hr.cases with ⟨w, l, rfl, el, hw⟩ | ⟨e, rfl, el⟩
  · rw [el]
    simp only [branch_ok, bind_tc_ok]
    have ld := h.load
    refine spec_bind (take_loop_spec k x.free h.free id a p.set ct z.drawn hz.drawn.1 w hw (by rw [hz.drawn.2, ek]) (openedSums_ok el)
      (by omega) (by unfold Keeper.load at ld; omega)) fun v hv => (spec_ok _).2 ⟨trivial, ?_⟩
    rw [← e1, ← e2, hp.set.2.1] at hv
    exact h.setFree hv (by simp; omega)
  · rw [el]
    simp only [branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
end Refine.Ogive

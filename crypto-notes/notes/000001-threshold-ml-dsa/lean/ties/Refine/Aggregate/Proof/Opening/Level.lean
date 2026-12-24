import Refine.Aggregate.Proof.Opening.Round
import Refine.Aggregate.Proof.Rounds.Climb
open Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math Refine.Aggregate.Math.Rows Refine.Aggregate.Rounds aggregate_verify.outer.opening aggregate_verify.outer.params aggregate_verify.outer.rounds aggregate_verify.subfield

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Rounds (Rep Gives)

theorem level_deref {α : Type} (v : Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem level_rowsOf (w : ℕ) : ∀ (xs : List U64) (l : List Word), rowsOf xs l w = Rows.blocks w (ln xs) l
  | [], _ => rfl
  | x :: xs, l => by
    have := level_rowsOf w xs (l.drop w)
    simp only [rowsOf, ln, List.map_cons, Rows.blocks, List.mapIdx_cons, Nat.zero_mul, List.drop_zero] at this ⊢
    rw [← this]
    simp only [List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem level_fresh {M : Type} {d : Decode M} {x : M} {g t t'} (e : (recv d).on g t = some (x, t')) (h : 1 ≤ d.w) :
    t'.link.fresh := by
  rw [on_recv] at e
  split at e
  · cases e
    exact fresh_took h ‹_›
  · cases e

theorem level_points {g t} (h : t.link.fresh) : Ref.points.on g t = points.on g t := by
  unfold Act.on
  rw [points_eq h]
  rfl

theorem level_distinct_le {t n : ℕ} (x : Fin t → Fin n) : (distinct x).length ≤ t := by
  rw [distinct, ← sorted_ofFn]
  exact (sorted_length_le _).trans (by simp)

theorem level_words_le {cols i before : ℕ} {l : Level} {lv : Lv} (h : LvFits cols i before l lv) :
    l.words.val ≤ 512 := by
  obtain ⟨-, h8, -, -, -, -, -, -, -, -, h64, -⟩ := h.range
  have : 2 ^ lv.k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
  rw [h.words]
  split <;> omega

theorem level_batch {b : Batched} {n : ℕ} {mer : List (E2 × E2 × E2)} {qs : List (E2 × K)} (hn : b.n.val = n)
    (hs : absSamples b.samples.val = (batchOf (K := K) n mer []).samples)
    (hq : absQueries b.queries.val = (batchOf n [] qs).queries) : absBatch b = batchOf n mer qs := by
  rw [absBatch, hn, hs, hq]
  rfl

theorem level_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (J : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : J it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → J i.val s →
      body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ J (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → J n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ J x.1.start.val x.2) _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem level_blocks_snoc {α : Type} (w x : ℕ) (r : List α) (hr : r.length = w) : ∀ (a : List ℕ) (l : List α),
    l.length = a.length * w → Rows.blocks w (a ++ [x]) (l ++ r) = Rows.blocks w a l ++ [(x, r)]
  | [], l, h => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using h)
    simp [Rows.blocks, ← hr]
  | y :: a, l, h => by
    rw [List.length_cons, Nat.succ_mul] at h
    simp only [List.cons_append, Rows.blocks]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      level_blocks_snoc w x r hr a _ (by rw [List.length_drop]; omega)]

theorem level_rowAt (cols : ℕ) (w : List Word) {n j : ℕ} (hw : w.length = 2 * n - 2) (h1 : 1 ≤ j) (hj : j < n) :
    Field.pt (0 :: elems w) j = rowAt cols 1 (0 :: 0 :: w) j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < w.length / 2 := by omega
  simp [Field.pt, elems, rowAt, hi, Nat.mul_add]

theorem level_limbs (z : S2) : wds z.val = [(e2.symm (toE2 z)).1, (e2.symm (toE2 z)).2] := by
  rw [toE2_eq, Equiv.symm_apply_apply]
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show z.val.length = 2 by simp)
  rw [e]
  rfl

theorem level_wds_append (a b : List U64) : wds (a ++ b) = wds a ++ wds b := List.map_append

theorem level_shift (n : Usize) (h : n.val ≤ 30) : (1#usize <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  have hb : n.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr, _⟩
  have : 2 ^ n.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h
  rw [hr, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]

theorem level_fit_length {cols : ℕ} : ∀ {ls : List Level} {lvs : List Lv} {i before : ℕ},
    LevelsFit cols i before ls lvs → ls.length = lvs.length
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, _, h => congrArg (· + 1) (level_fit_length h.2)
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

theorem level_fit_last {cols : ℕ} : ∀ {ls : List Level} {lvs : List Lv} {i before : ℕ},
    LevelsFit cols i before ls lvs → ∀ l, ls.getLast? = some l → l.n.val = lastVars before lvs
  | [], _, _, _, _, _, e => by simp at e
  | [_], [_], _, _, h, _, e => by
    cases e
    exact h.1.n
  | _ :: _ :: _, _ :: _, _, _, h, l, e => level_fit_last h.2 l (by rwa [List.getLast?_cons_cons] at e)
  | [_], _ :: _ :: _, _, _, h, _, _ => h.2.elim
  | _ :: _, [], _, _, h, _, _ => h.elim

variable [X : aggregate_verify.Ext] {g : Compile.Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

theorem level_list (h : Rounds.Rep I bits tr t) (n : Usize) {m : ℕ} (hm : n.val = m) : tr.list n ⦃ r tr' =>
    Meets (Rounds.Rep I bits) (fun a v => a.val.map toE2 = List.ofFn v) r tr' ((recv (list e2 m)).on g t) ⦄ := by
  subst hm
  exact list_spec h n

@[step] theorem inner_level_spec (h : Rounds.Rep I bits tr t) (i : Usize) (l : Level) (root : Array U64 4#usize) (f : Fold)
    (s : State) {cols before mu : ℕ} {lv : Lv} {st : St E2 5} (hl : LvFits cols i.val before l lv)
    (hf : FoldRel lv.k f st.cf) (hs : StRel s st) (ho : OutRel mu s.batched st.out) (hb : before ≤ mu)
    (hn : s.batched.val.length ≤ 3) (hm : st.mer.length ≤ 40) :
    inner_level tr i l root f s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun next x => fn next = x.1 ∧ StRel s' x.2 ∧
      OutRel mu s'.batched x.2.out ∧ x.2.cf = [] ∧ x.2.mer = [] ∧ x.2.ro = st.ro ∧
      s'.batched.val.length = s.batched.val.length + 1) r tr'
      ((inner cols i.val (before - lv.k) lv (fn root) st).on g t) ⦄ := by
  have hw := level_words_le hl
  have bl : s.batched.val.length < Usize.max := by scalar_tac
  obtain ⟨k, rate, gq, tt, A, L⟩ := lv
  obtain rfl : l.k.val = k := hl.k
  obtain rfl : l.t.val = tt := hl.t
  obtain ⟨k1, k8, kb, hdp, t1, t30, -, -, -, -, -, hi3⟩ := hl.range
  have hwd := hl.words
  have hdep := hl.depth
  have hn' := hl.n
  dsimp only at k1 k8 kb hdp t1 t30 hwd hdep hn' hf ⊢
  simp only [inner, recv_pair, mapM_nextRow, bind_assoc, pure_bind, ← hwd]
  generalize e0 : Act.on _ g t = W
  unfold inner_level
  step with digest_spec h as ⟨r, tr1, m1⟩
  rcases r with next | e
  swap
  · rw [on_bind_none (meets_err.1 m1)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v1, t1, e1, R1, h1⟩ := meets_ok.1 m1
  rw [on_bind_some e1] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with read_n_spec h1 as ⟨r, tr2, m2⟩
  rcases r with o | e
  swap
  · rw [on_bind_none (meets_err.1 m2)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v2, t2, e2, R2, h2⟩ := meets_ok.1 m2
  rw [on_bind_some e2] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have fr := level_fresh e2 (by rw [w_reads]; omega)
  step with draw_spec h2 (left_fresh fr |>.mono (by norm_num)) as ⟨r, tr3, m3⟩
  rw [← level_points fr] at m3
  rcases r with p | e
  swap
  · rw [on_bind_none (meets_err.1 m3)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v3, t3, e3, R3, h3⟩ := meets_ok.1 m3
  rw [on_bind_some e3] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with halves_spec h3 as ⟨r, tr4, m4⟩
  rcases r with q | e
  swap
  · rw [on_bind_none (meets_err.1 m4)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v4, t4, e4, R4, h4⟩ := meets_ok.1 m4
  rw [on_bind_some e4] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have ol : o.val.length = l.k.val := by simpa using congrArg List.length R2
  have po : pt (l2 o.val) = pt0 v2 := by rw [l2, R2, pt_ofFn]
  have hs' : StRel { s with ahead := p, sent := q } { st with pt := v3, hv := v4 } :=
    ⟨hs.claim, hs.ro, hs.mer, R3, R4, hs.old, hs.V⟩
  step with queries_spec h4 l l.t (alloc.vec.Vec.deref o) _ hl hs' t30 (by rw [level_deref]; exact ol) hm as ⟨r, tr5, s1, m5⟩
  rcases r with qs | e
  swap
  · rw [on_bind_none (meets_err.1 m5)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨d, t5, e5, R5, h5⟩ := meets_ok.1 m5
  rw [on_bind_some e5] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨qx, qd, qc, qb, qs1, qsm⟩ := R5
  rw [level_deref, po] at qs1
  have dl : qs.distinct.val.length = (distinct d.1).length := by rw [← qd]; simp
  have dle := level_distinct_le d.1
  have dw : qs.distinct.val.length * l.words.val ≤ 36 * 512 := Nat.mul_le_mul (by omega) hw
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = (distinct d.1).length * l.words.val := by rw [← dl]; simpa using hi2
  rw [← hi2'] at e0
  step with hint_spec h5 i2 as ⟨r, tr6, m6⟩
  rcases r with rows | e
  swap
  · rw [on_bind_none (meets_err.1 m6)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨w, t6, e6, R6, h6⟩ := meets_ok.1 m6
  rw [on_bind_some e6] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨rfl, rl⟩ := R6
  have rl' : rows.val.length = qs.distinct.val.length * l.words.val := by rw [dl, ← hi2']; exact rl
  step with climb_spec h6 i l.depth (alloc.vec.Vec.deref qs.distinct) rows l.words root (by omega) (by omega)
    (by simp only [Slice.length, level_deref]; omega) (by simp only [Slice.length, level_deref]; omega) (by omega) as ⟨r, tr7, m7⟩
  rw [level_rowsOf, level_deref, qd, hdep] at m7
  rcases r with u | e
  swap
  · rw [on_bind_none (meets_err.1 m7)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v7, t7, e7, -, h7⟩ := meets_ok.1 m7
  rw [on_bind_some e7] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with query_values_spec (decide (i = 0#usize)) l f (alloc.vec.Vec.deref o) qs rows hl
    (by simp only [decide_eq_true_eq]; constructor <;> intro e <;> scalar_tac) hf (by rw [level_deref]; exact ol)
    (by rw [qd, qx, sorted_ofFn]; rfl)
    (by have a := congrArg List.length qx; have b := congrArg List.length qc; simp at a b; omega) rl'
    as ⟨vals, qq, hv, hq⟩
  step with two_dot_spec as ⟨s5, h5'⟩
  step with S2_add_assign_spec as ⟨s6, h6'⟩
  step with alloc.vec.Vec.push_spec s1.batched _ (by rw [qb]; exact bl) as ⟨v, hv'⟩
  simp only [level_deref, po, qx, qd, qc] at hv hq h5'
  subst e0
  refine meets_ok.2 ⟨_, _, rfl, ⟨R1, ⟨?_, qs1.ro, qs1.mer, qs1.pt, qs1.hv, qs1.old, qs1.V⟩, ?_, rfl, rfl, rfl, ?_⟩, h7⟩
  · show toE2 s6 = _
    rw [h6', h5', qs1.claim]
    rw [show List.map toE2 vals.val = _ from hv, List.map_ofFn, dotL_ofFn]
    rfl
  · show Weighs mu (v.val.map absBatch) _
    have z : (List.ofFn d.2.2).zip ((List.ofFn fun h => (d.1 h).val).map Fields.cm) =
        List.ofFn fun h => (d.2.2 h, Fields.cm (d.1 h).val) := by
      apply List.ext_getElem <;> simp
    rw [z] at hq
    rw [hv', qb, List.map_append, List.map_singleton, level_batch hn' qsm hq]
    have := Weighs.push ho (n := before - l.k.val) (by omega) (st.merge d.2.1).mer
      (List.ofFn fun h => (d.2.2 h, Fields.cm (d.1 h).val))
    rw [outOf_ofFn] at this
    exact this
  · show v.val.length = _
    rw [hv', qb]; simp

@[step] theorem last_rows_spec (h : Rounds.Rep I bits tr t) (l : Level) (f : Fold) (table o : Slice S2) (xs : Slice U64)
    {cols i before : ℕ} {lv : Lv} {cf : List (E2 × E2)} (hl : LvFits cols i before l lv) (hi : i ≠ 0)
    (hf : FoldRel lv.k f cf) (ht : table.val.length = 2 ^ (before - lv.k)) (ho : o.val.length = lv.k)
    (hx : xs.val.length ≤ 36) :
    last_rows tr l f table o xs ⦃ r tr' => Meets (Rounds.Rep I bits) (fun rows y =>
      rows.val.length = xs.val.length * l.words.val ∧ y = Rows.blocks l.words.val (ln xs.val) (wds rows.val)) r tr'
      (((ln xs.val).mapM (Ref.lastRow cols (before - lv.k) lv.k (pt (l2 table.val)) (pt (l2 o.val)) cf)).on g t) ⦄ := by
  have hw := level_words_le hl
  obtain ⟨k1, k8, kb, hdp, -⟩ := hl.range
  have hwd : l.words.val = 2 * 2 ^ lv.k := by rw [hl.words, if_neg hi]
  have p1 : 1 ≤ 2 ^ lv.k := Nat.one_le_two_pow
  have hn' := hl.n
  obtain ⟨fr, fb, rfl⟩ := hf
  have dw : xs.val.length * l.words.val ≤ 36 * 512 := Nat.mul_le_mul hx hw
  unfold last_rows
  step as ⟨c0, hc0⟩
  step as ⟨scale, hsc⟩
  step as ⟨i1, _⟩
  unfold last_rows_loop
  set F := Ref.lastRow cols (before - lv.k) lv.k (pt (l2 table.val)) (pt (l2 o.val))
    (Opening.pairsOf (l2 f.r.val) (l2 f.beta.val)) with hF
  generalize eW : Act.on _ g t = W
  refine level_loop _ xs.val.length (fun j (x : outer.rounds.Rounds × Vec U64) => ∃ t', Rounds.Rep I bits x.1 t' ∧
    x.2.val.length = j * l.words.val ∧ W = (((ln xs.val).drop j).mapM F >>= fun ys =>
      pure (Rows.blocks l.words.val ((ln xs.val).take j) (wds x.2.val) ++ ys)).on g t') _ _ _ (by simp) (by simp)
    ⟨t, h, by simp [alloc.vec.Vec.with_capacity], by simp [← eW, Rows.blocks]⟩ ?_ ?_
  · rintro j it it' ⟨tr0, rows⟩ hj hnext ⟨t0, h0, rl, e0⟩
    dsimp only at h0 rl e0
    have jw : j.val * l.words.val + l.words.val ≤ xs.val.length * l.words.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hj' : j.val < (ln xs.val).length := by simpa using hj
    rw [List.drop_eq_getElem_cons hj', List.mapM_cons, hF, Ref.lastRow, ← hF] at e0
    simp only [bind_assoc, pure_bind] at e0
    simp only [last_rows_loop.body, hnext, bind_tc_ok]
    step as ⟨i2, hi2⟩
    rw [← hwd, ← hi2] at e0
    step with hint_spec h0 i2 as ⟨r, tr1, m1⟩
    rcases r with rest | e
    swap
    · rw [on_bind_none (meets_err.1 m1)] at e0
      simp [core.result.Result.Insts.CoreOpsTry.branch, Meets, e0,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    obtain ⟨w, t1, e1, ⟨rfl, wl⟩, h1⟩ := meets_ok.1 m1
    have wl' : rest.val.length = i2.val := wl
    rw [on_bind_some e1] at e0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨x, hx'⟩
    step with row_factors_spec x l.n (by omega) as ⟨a, ha⟩
    have al : a.val.length = l.n.val + 1 := by simpa using congrArg List.length ha
    have tl : table.val.length ≤ 2 ^ 30 := by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    step with first_term_spec f table o (alloc.vec.Vec.deref a) rest (fr.trans fb.symm) (by omega) tl (by omega)
      (by rw [level_deref]; omega) as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step as ⟨s3, hs3⟩
    have s3l : s3.val = s2.val := by simp [hs3]
    have l2' : s2.val.length = 2 := by simp
    step with Table.extend_spec core.clone.CloneU64 rows s3 (fun _ => rfl) (by rw [s3l]; scalar_tac) as ⟨r1, hr1⟩
    step with Table.extend_spec core.clone.CloneU64 r1 rest (fun _ => rfl)
      (by rw [hr1, s3l, List.length_append]; scalar_tac) as ⟨r2, hr2⟩
    refine .inl ⟨_, rfl, t1, h1, ?_, ?_⟩
    · show r2.val.length = _
      rw [hr2, hr1, s3l, List.length_append, List.length_append, Nat.succ_mul]; omega
    · have xv : (ln xs.val)[j.val] = x.val := by simp [hx']
      have kk : lv.k ≤ 2 ^ (before - lv.k + 1) :=
        k8.trans (show 2 ^ 3 ≤ _ from Nat.pow_le_pow_right (by norm_num) (by omega))
      have val := firstTerm_eq (r := l2 f.r.val) (β := l2 f.beta.val) (table := l2 table.val) (o := l2 o.val)
        (k := lv.k) (n := before - lv.k) (by simpa using fr) (by simpa using fb) (by simpa using ho) kk
        (by simpa using ht) (Fields.cm x.val) 0 (elems (wds rest.val))
      rw [Finset.sum_congr rfl fun j hj => by
        rw [level_rowAt cols (wds rest.val) (n := 2 ^ lv.k) (by rw [wds_length]; omega) (Finset.mem_Ico.1 hj).1
          (Finset.mem_Ico.1 hj).2]] at val
      rw [level_deref, ha, hn'] at hs1
      rw [List.length_map, ← hs1, ← hc0, ← hsc, ← hs2] at val
      rw [e0, xv]
      show _ = Act.on (_ >>= fun ys => pure (Rows.blocks _ _ (wds r2.val) ++ ys)) g t1
      rw [List.take_add_one, List.getElem?_eq_getElem hj', xv, Option.toList_some, hr2, hr1, s3l, List.append_assoc,
        level_wds_append, level_blocks_snoc _ _ _ (by simp; omega) _ _ (by simp; rw [rl, min_eq_left hj.le]),
        level_wds_append, level_limbs s2, val]
      simp only [List.append_assoc, List.singleton_append]
      rfl
  · rintro it ⟨tr0, rows⟩ hnext ⟨t0, h0, rl, e0⟩
    dsimp only at h0 rl e0
    simp only [last_rows_loop.body, hnext, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [uncurry'_pair]
    refine meets_ok.2 ⟨_, t0, ?_, ⟨rl, rfl⟩, h0⟩
    have : (ln xs.val).length = xs.val.length := by simp
    rw [e0, ← this, List.drop_length, List.take_length]
    simp

@[step] theorem last_level_spec (h : Rounds.Rep I bits tr t) (i : Usize) (l : Level) (root : Array U64 4#usize) (f : Fold)
    (s : State) {cols before mu : ℕ} {lv : Lv} {st : St E2 5} (hl : LvFits cols i.val before l lv)
    (hi : i.val ≠ 0) (hf : FoldRel lv.k f st.cf) (hs : StRel s st) (ho : OutRel mu s.batched st.out)
    (hb : before ≤ mu) (hn : s.batched.val.length ≤ 3) (hm : st.mer.length ≤ 40) :
    last_level tr i l root f s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun table x => pt (l2 table.val) = x.1 ∧
      StRel s' x.2 ∧ OutRel mu s'.batched x.2.out ∧ x.2.ro = st.ro) r tr'
      ((last cols i.val (before - lv.k) lv (fn root) st).on g t) ⦄ := by
  have hw := level_words_le hl
  obtain ⟨k, rate, gq, tt, A, L⟩ := lv
  obtain rfl : l.k.val = k := hl.k
  obtain ⟨k1, k8, kb, hdp, t1, t30, -, -, -, -, -, hi3⟩ := hl.range
  have hdep := hl.depth
  have hn' := hl.n
  dsimp only at k1 k8 kb hdp t1 t30 hdep hn' hf ⊢
  simp only [last, recv_pair, recv_map, bind_assoc, pure_bind]
  generalize e0 : Act.on _ g t = W
  unfold last_level
  step with level_shift l.n (by omega) as ⟨i1, hi1⟩
  step with level_list h i1 (hi1.trans (by rw [hn'])) as ⟨r, tr1, m1⟩
  rcases r with table | e
  swap
  · rw [on_bind_none (meets_err.1 m1)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v1, t1, e1, R1, h1⟩ := meets_ok.1 m1
  rw [on_bind_some e1] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with read_n_spec h1 as ⟨r, tr2, m2⟩
  rcases r with o | e
  swap
  · rw [on_bind_none (meets_err.1 m2)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v2, t2, e2, R2, h2⟩ := meets_ok.1 m2
  rw [on_bind_some e2] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have ol : o.val.length = l.k.val := by simpa using congrArg List.length R2
  have po : pt (l2 o.val) = pt0 v2 := by rw [l2, R2, pt_ofFn]
  have tl : table.val.length = 2 ^ (before - l.k.val) := by simpa using congrArg List.length R1
  have pT : pt (l2 table.val) = pt0 v1 := by rw [l2, R1, pt_ofFn]
  step with queries_spec h2 l 0#usize (alloc.vec.Vec.deref o) s hl hs (by simp) (by rw [level_deref]; exact ol) hm as ⟨r, tr3, s1, m3⟩
  change Meets _ _ _ _ ((queries gq tt (before - l.k.val + rate) 0).on g t2) at m3
  rcases r with qs | e
  swap
  · rw [on_bind_none (meets_err.1 m3)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨d, t3, e3, ⟨qx, qd, qc, qb, qs1, qsm⟩, h3⟩ := meets_ok.1 m3
  rw [on_bind_some e3] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [level_deref, po] at qs1
  have dl : qs.distinct.val.length = (distinct d.1).length := by rw [← qd]; simp
  have dle := level_distinct_le d.1
  step with last_rows_spec h3 l f (alloc.vec.Vec.deref table) (alloc.vec.Vec.deref o) (alloc.vec.Vec.deref qs.distinct)
    hl hi hf (by rw [level_deref]; exact tl) (by rw [level_deref]; exact ol) (by rw [level_deref]; omega) as ⟨r, tr4, m4⟩
  simp only [level_deref, qd, po, pT] at m4
  rcases r with rows | e
  swap
  · rw [on_bind_none (meets_err.1 m4)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨y, t4, e4, ⟨rl, rfl⟩, h4⟩ := meets_ok.1 m4
  rw [on_bind_some e4] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with climb_spec h4 i l.depth (alloc.vec.Vec.deref qs.distinct) (alloc.vec.Vec.deref rows) l.words root
    (by omega) (by omega) (by simp only [Slice.length, level_deref]; omega)
    (by simp only [Slice.length, level_deref]; omega) (by omega)
    as ⟨r, tr5, m5⟩
  rw [level_rowsOf, level_deref, level_deref, qd, hdep] at m5
  rcases r with u | e
  swap
  · rw [on_bind_none (meets_err.1 m5)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨v5, t5, e5, -, h5⟩ := meets_ok.1 m5
  rw [on_bind_some e5] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨v, hv'⟩
  subst e0
  refine meets_ok.2 ⟨_, _, rfl, ⟨pT, ⟨qs1.claim, qs1.ro, qs1.mer, qs1.pt, qs1.hv, qs1.old, qs1.V⟩, ?_, rfl⟩, h5⟩
  show Weighs mu (v.val.map absBatch) _
  rw [hv', qb, List.map_append, List.map_singleton, level_batch (qs := []) hn' qsm rfl]
  have := Weighs.push ho (n := before - l.k.val) (by omega) (st.merge d.2.1).mer []
  rw [outOf_nil] at this
  exact this

@[step] theorem levels_in_turn_spec (h : Rounds.Rep I bits tr t) (ls : Slice Level) (root : Array U64 4#usize) (s : State)
    {cols mu : ℕ} {lvs : List Lv} {st : St E2 5} (hl : LevelsFit cols 0 mu ls.val lvs) (h2 : 2 ≤ lvs.length)
    (hmu : mu ≤ 30) (hs : StRel s st) (hb : s.batched.val = []) (h0 : st.cf = [] ∧ st.mer = [] ∧ st.ro = [] ∧ st.out = []) :
    levels_in_turn tr ls root s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun table x => pt (l2 table.val) = x.1 ∧
      StRel s' x.2 ∧ OutRel mu s'.batched x.2.out ∧ x.2.ro.length + lastVars mu lvs = mu) r tr'
      ((levels cols 0 mu lvs (fn root) st).on g t) ⦄ := by
  have ll := level_fit_length hl
  obtain ⟨c0, m0, r0, o0⟩ := h0
  unfold levels_in_turn levels_in_turn_loop
  refine level_loop _ ls.val.length (fun j (x : outer.rounds.Rounds × Array U64 4#usize × State × Vec S2) =>
    (j < ls.val.length ∧ ∃ t' before lvs' st', Rounds.Rep I bits x.1 t' ∧ LevelsFit cols j before (ls.val.drop j) lvs' ∧
      StRel x.2.2.1 st' ∧ OutRel mu x.2.2.1.batched st'.out ∧ st'.cf = [] ∧ st'.mer = [] ∧
      st'.ro.length + before = mu ∧ x.2.2.1.batched.val.length = j ∧ lastVars before lvs' = lastVars mu lvs ∧
      (levels cols 0 mu lvs (fn root) st).on g t = (levels cols j before lvs' (fn x.2.1) st').on g t') ∨
    (j = ls.val.length ∧ Meets (ε := base.Error) (Rounds.Rep I bits) (fun table y => pt (l2 table.val) = y.1 ∧
      StRel x.2.2.1 y.2 ∧ OutRel mu x.2.2.1.batched y.2.out ∧ y.2.ro.length + lastVars mu lvs = mu) (.Ok x.2.2.2) x.1
      ((levels cols 0 mu lvs (fn root) st).on g t))) _ _ _ (by simp) (by simp)
    (.inl ⟨by simp; omega, t, mu, lvs, st, h, hl, hs, by rw [OutRel, hb, o0]; exact weighs_nil _, c0, m0,
      by simp [r0], by simp [hb], rfl, rfl⟩) ?_ ?_
  · rintro j it it' ⟨tr0, root0, s0, table⟩ hj hnext
      (⟨-, t0, before, lvs', st0, h0, hf, hs0, ho0, c1, m1, r1, b1, lv1, e0⟩ | ⟨e, -⟩)
    swap
    · omega
    dsimp only at h0 hs0 ho0 b1 e0
    rw [List.drop_eq_getElem_cons hj] at hf
    obtain _ | ⟨lv, more⟩ := lvs'
    · exact hf.elim
    obtain ⟨hlv, hmore⟩ := hf
    obtain ⟨k1, k8, kb, -, -, -, -, -, -, -, -, hi3⟩ := hlv.range
    simp only [levels_in_turn_loop.body, hnext, bind_tc_ok]
    step as ⟨l, hl1⟩
    rw [← hl1] at hlv
    step with folds_spec h0 l.k s0 hs0 (by rw [hlv.k]; exact k8) (by omega) m1 c1 as ⟨r, tr1, s1, mf⟩
    rw [hlv.k] at mf
    have ml := level_fit_length hmore
    rw [List.length_drop] at ml
    by_cases hlast : j.val + 1 = ls.val.length
    · obtain rfl : more = [] := List.length_eq_zero_iff.1 (by omega)
      rw [levels] at e0
      rcases r with f | e
      swap
      · rw [on_bind_none (meets_err.1 mf)] at e0
        simp [core.result.Result.Insts.CoreOpsTry.branch, Meets, e0,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      obtain ⟨st1, t1, e1, ⟨hs1, b2, o2, hf1, r2, m2⟩, h1⟩ := meets_ok.1 mf
      rw [on_bind_some e1] at e0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨i1, hi1⟩
      rw [if_pos (by scalar_tac)]
      step as ⟨l', hl2⟩
      obtain rfl : l' = l := hl2.trans hl1.symm
      step with last_level_spec h1 j l' root0 f s1 hlv (by omega) hf1 hs1 (mu := mu) (by rw [b2, o2]; exact ho0)
        (by omega) (by rw [b2]; omega) m2 as ⟨r, tr2, s2, ml⟩
      rw [← e0] at ml
      rcases r with a | e
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch, Meets, meets_err.1 ml,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, .inr ⟨hlast, meets_mono ml fun _ y ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, ?_⟩⟩⟩
      rw [a4, r2, ← lv1]
      simp only [lastVars, List.foldl]
      omega
    · obtain _ | ⟨lv', more⟩ := more
      · simp at ml; omega
      rw [levels] at e0
      rcases r with f | e
      swap
      · rw [on_bind_none (meets_err.1 mf)] at e0
        simp [core.result.Result.Insts.CoreOpsTry.branch, Meets, e0,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      obtain ⟨st1, t1, e1, ⟨hs1, b2, o2, hf1, r2, m2⟩, h1⟩ := meets_ok.1 mf
      rw [on_bind_some e1] at e0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨i1, hi1⟩
      rw [if_neg (by scalar_tac)]
      step as ⟨l', hl2⟩
      obtain rfl : l' = l := hl2.trans hl1.symm
      step with inner_level_spec h1 j l' root0 f s1 hlv hf1 hs1 (mu := mu) (by rw [b2, o2]; exact ho0)
        (by omega) (by rw [b2]; omega) m2 as ⟨r, tr2, s2, mi⟩
      rcases r with a | e
      swap
      · rw [on_bind_none (meets_err.1 mi)] at e0
        simp [core.result.Result.Insts.CoreOpsTry.branch, Meets, e0,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      obtain ⟨x, t2, e2, ⟨a1, a2, a3, a4, a5, a6, a7⟩, h2'⟩ := meets_ok.1 mi
      rw [on_bind_some e2, ← a1] at e0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
      exact .inl ⟨_, rfl, .inl ⟨by omega, t2, before - lv.k, lv' :: more, x.2, h2', hmore, a2, a3, a4, a5,
        by rw [a6, r2]; omega, by show s2.batched.val.length = _; rw [a7, b2, b1], lv1, e0⟩⟩
  · rintro it ⟨tr0, root0, s0, table⟩ hnext (⟨e, -⟩ | ⟨-, hm⟩)
    · omega
    simp only [levels_in_turn_loop.body, hnext, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hm⟩

@[step] theorem rounds_spec (h : Rounds.Rep I bits tr t) (ls : Slice Level) (root : Array U64 4#usize) (claim : S2)
    (p hv : Array (Array S2 2#usize) 5#usize) {cols mu : ℕ} {lvs : List Lv} (hl : LevelsFit cols 0 mu ls.val lvs)
    (h2 : 2 ≤ lvs.length) (hmu : mu ≤ 30) :
    outer.opening.rounds tr ls root claim (p, hv) ⦃ r tr' => Meets (Rounds.Rep I bits)
      (fun o x => OpenedRel mu (lastVars mu lvs) o x.1 x.2) r tr' ((rounds cols mu lvs (fn root)
        ⟨toE2 claim, [], [], [], [], pairs5 p, pairs5 hv, pairs5 p, 0⟩).on g t) ⦄ := by
  have ll := level_fit_length hl
  have hV : ∀ i : Fin 5, toE2 (Array.repeat 5#usize S2.ZERO).val[i.val]! = 0 := fun i => by
    rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]
    exact toE2_ZERO
  have hs : StRel ⟨claim, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, p, hv,
      ⟨p, Array.repeat 5#usize S2.ZERO⟩⟩ ⟨toE2 claim, [], [], [], [], pairs5 p, pairs5 hv, pairs5 p, 0⟩ :=
    ⟨rfl, by simp, by simp, rfl, rfl, rfl, hV⟩
  simp only [rounds]
  generalize e0 : Act.on _ g t = W
  unfold outer.opening.rounds
  step with levels_in_turn_spec h ls root _ hl h2 hmu hs (by simp) ⟨rfl, rfl, rfl, rfl⟩ as ⟨r, tr1, s1, m1⟩
  rcases r with table | e
  swap
  · rw [on_bind_none (meets_err.1 m1)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨x, t1, e1, ⟨a1, a2, a3, a4⟩, h1⟩ := meets_ok.1 m1
  rw [on_bind_some e1] at e0
  have ne : ls.val ≠ [] := by intro e; rw [e, List.length_nil] at ll; omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.slice.Slice.is_empty]
  rw [if_neg (by simpa using ne)]
  step as ⟨i1, hi1⟩
  step as ⟨l, hl1⟩
  have hn : l.n.val = lastVars mu lvs := level_fit_last hl l (by
    rw [List.getLast?_eq_getElem?, hl1, List.getElem?_eq_getElem (by scalar_tac)]
    congr 2
    scalar_tac)
  step with final_rounds_spec h1 l.n s1 a2 (by omega) as ⟨r, tr2, s2, m2⟩
  rw [hn] at m2
  rcases r with u | e
  swap
  · rw [on_bind_none (meets_err.1 m2)] at e0
    subst e0
    simp [core.result.Result.Insts.CoreOpsTry.branch, Meets,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨y, t2, e2, ⟨b1, b2, b3, b4⟩, h2'⟩ := meets_ok.1 m2
  rw [on_bind_some e2] at e0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have vv : (⟨core.slice.Slice.reverse s2.drawn.slice⟩ : Vec S2).val = s2.drawn.val.reverse := by
    simp [core.slice.Slice.reverse, alloc.vec.Vec.val]
  have pv : l2 s2.drawn.val.reverse = y.ro := by rw [b1.ro, l2, List.map_reverse]
  have rel : OpenedRel mu (lastVars mu lvs)
      ⟨⟨core.slice.Slice.reverse s2.drawn.slice⟩, s2.claim, s2.batched, table, l.n⟩ x.1 y := by
    refine ⟨by rw [← pv, ← vv], ?_, b1.claim, by rw [b2, b3]; exact a3, a1, hn⟩
    have := congrArg List.length pv
    rw [List.length_map, ← vv] at this
    exact this.trans (by omega)
  exact (spec_ok _).2 ((uncurry'_pair _ _ _).mpr (meets_ok.2 ⟨(x.1, y), t2, e0.symm, rel, h2'⟩))

end Refine.Aggregate.Opening

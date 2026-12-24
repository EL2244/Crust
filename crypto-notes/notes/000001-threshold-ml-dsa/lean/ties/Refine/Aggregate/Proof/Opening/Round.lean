import Refine.Aggregate.Proof.Opening.Ref
import Refine.Aggregate.Proof.Opening.State
import Refine.Aggregate.Proof.Rounds.Rounds
open Aggregate.Reader Refine.Aggregate.Rounds aggregate_verify.outer.opening aggregate_verify.outer.params aggregate_verify.outer.rounds

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Rounds (Rep Gives)

variable {g : Compile.Cell Srt → Val} {t : Tx}

section Cases
variable {α ε σ A : Type} {Rp : σ → Tx → Prop} {R : α → A → Prop}

theorem round_cases {r : core.result.Result α ε} {s : σ} {o : Option (A × Tx)} (h : Meets Rp R r s o) :
    (∃ e, r = .Err e ∧ o = none) ∨ ∃ x y t, r = .Ok x ∧ o = some (y, t) ∧ R x y ∧ Rp s t := by
  rcases r with x | e <;> rcases o with _ | ⟨y, t⟩
  · exact h.elim
  · exact .inr ⟨x, y, t, rfl, rfl, h.1, h.2⟩
  · exact .inl ⟨e, rfl, rfl⟩
  · exact h.elim
theorem round_ok (x : α) : core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok x) = ok (.Continue x) := rfl
theorem round_err (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl
theorem round_residual (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    α (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Cases

theorem round_deref {α : Type} (v : Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem round_samples : SAMPLES = 5#usize := by unfold SAMPLES; rfl

theorem round_points : pull (Decode.points e2 5) =
    Ref.chals 10 >>= fun l => pure fun s : Fin 5 => (pt l (2 * s.val), pt l (2 * s.val + 1)) := by
  rw [chals_eq]
  simp only [pull, via, bind_assoc, pure_bind, w_points, w_reads]
  refine congrArg _ (funext fun w => congrArg _ (funext fun s => ?_))
  have hs := s.2
  rw [rd_points, pt_ofFn, pt0, pt0, dif_pos (by omega), dif_pos (by omega), rd_reads, rd_reads]
  congr 3 <;> congr 1 <;> simp only <;> omega

noncomputable def roundTail (c : ℕ) (st : St E2 5) (m : E2 × E2 × E2 × E2) (r β : E2) (pt : Fin 5 → E2 × E2) :
    Act (St E2 5) :=
  recv (Decode.points e2 5) >>= fun hv => Ref.grind (powG 1) >>= fun _ => Ref.chals 5 >>= fun l =>
    pure (St.merge { st.fold (c + 1) m r β pt with hv := hv } fun i => Aggregate.Reader.pt l i.val)

theorem round_zero (st : St E2 5) : foldRound 0 st = recv (four e2) >>= fun m => Ref.grind (powG 4) >>= fun _ =>
    Ref.chal >>= fun r => Ref.chal >>= fun β => need (r ≠ 1) >>= fun _ => pure (st.fold 0 m r β st.pt) := by
  rw [foldRound, Ref.folds, ground_eq (powG_ne_zero 4) _ (by decide)]
  simp only [pull_pair, pull_elem, bind_assoc, pure_bind]

theorem round_succ (c : ℕ) (st : St E2 5) : foldRound (c + 1) st = recv (four e2) >>= fun m =>
    Ref.grind (powG 4) >>= fun _ => Ref.chal >>= fun r => Ref.chal >>= fun β => pull (Decode.points e2 5) >>= fun pt =>
      need (r ≠ 1 ∧ Distinct pt) >>= fun _ => roundTail c st m r β pt := by
  rw [foldRound, ground_eq (powG_ne_zero 4) _ (by decide), ground_eq (powG_ne_zero 1) _ (by decide)]
  simp only [pull_pair, pull_elem, pull_elems, bind_assoc, pure_bind, roundTail]

theorem round_queries {gq t depth c : ℕ} (hg : gq ≠ 0) (ht : t ≤ 36) (hc : c ≤ 36) : queries gq t depth c =
    Ref.grind gq >>= fun _ => times Ref.word ((t + 1) / 2) >>= fun iw => Ref.chals 5 >>= fun a => Ref.chals c >>= fun b =>
      pure (rd (Decode.rows t depth) (pt iw), fun i : Fin 5 => pt a i.val, fun i : Fin c => pt b i.val) := by
  rw [queries, ground_eq hg _ (by simp only [w_pair, w_rows, w_pi, w_elem]; omega)]
  simp only [pull_pair, pull_rows, pull_elems, bind_assoc, pure_bind]

theorem round_finals (i : ℕ) (st : St E2 5) : finals (i + 1) st = recv (two e2) >>= fun m =>
    Ref.grind (powG 2) >>= fun _ => Ref.chal >>= fun r =>
      finals i { st with claim := m.1 + r * (st.claim + m.2 + r * m.2), ro := r :: st.ro } := by
  rw [finals, round_eq]
  simp only [bind_assoc, pure_bind]

theorem round_left_words {n : ℕ} : ∀ (m : ℕ) {t t' : Tx} {x : List Word},
    (times Ref.word m).on g t = some (x, t') → Left (m + n) t → Left n t'
  | 0, _, _, _, e, h => by cases e; simpa using h
  | m + 1, t, t', x, e, h => by
    rw [times, Act.on_bind] at e
    obtain ⟨⟨l, t1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rw [Act.on_bind] at e
    obtain ⟨⟨w, t2⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact left_word e2 (round_left_words (n := 1 + n) m e1 (by rwa [← Nat.add_assoc]))

noncomputable def roundRest (st : St E2 5) (m : E2 × E2 × E2 × E2) (r β : E2) : ℕ → Act (St E2 5)
  | 0 => need (r ≠ 1) >>= fun _ => pure (st.fold 0 m r β st.pt)
  | c + 1 => pull (Decode.points e2 5) >>= fun pt => need (r ≠ 1 ∧ Distinct pt) >>= fun _ => roundTail c st m r β pt

theorem round_form (c : ℕ) (st : St E2 5) : foldRound c st = recv (four e2) >>= fun m => Ref.grind (powG 4) >>= fun _ =>
    Ref.chal >>= fun r => Ref.chal >>= fun β => roundRest st m r β c := by
  cases c
  · exact round_zero st
  · exact round_succ _ st

theorem round_rest_one (st : St E2 5) (m : E2 × E2 × E2 × E2) (β : E2) (c : ℕ) (hl : Left 20 t) :
    (roundRest st m 1 β c).on g t = none := by
  cases c
  · exact on_bind_none (by simp [on_need]) _
  · obtain ⟨x, t', e, -⟩ := Left.pull (n := 0) (Decode.points e2 5) (by rw [w_points]; exact hl) g
    rw [roundRest, on_bind_some e]
    exact on_bind_none (by simp [on_need]) _

theorem round_rest_ne (st : St E2 5) (m : E2 × E2 × E2 × E2) {r : E2} (β : E2) (c : ℕ) (hr : r ≠ 1) :
    roundRest st m r β (c + 1) = points >>= roundTail c st m r β := by
  simp only [roundRest, points, bind_assoc, pure_bind, hr, ne_eq, not_false_eq_true, true_and]

variable [X : aggregate_verify.Ext] {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds}

@[step] theorem draw_spec (h : Rounds.Rep I bits tr t) (hl : Left 20 t) :
    Points.draw tr ⦃ r tr' => Meets (Rounds.Rep I bits) (fun p pt => pairs5 p = pt) r tr' (points.on g t) ⦄ := by
  unfold Points.draw
  rw [round_samples]
  step as ⟨i, hi⟩
  have hi : i.val = 10 := by simpa using hi
  step with chals_spec h i (by rw [hi]; exact hl) as ⟨v, tr1, hv⟩
  obtain ⟨l, t1, e1, ⟨rfl, hlen⟩, h1⟩ := hv.some
  rw [hi] at e1 hlen
  step with pairs_spec (alloc.vec.Vec.deref v) (by simpa [round_deref] using hlen.ge) as ⟨p, hp⟩
  step as ⟨b, hb⟩
  have e : points.on g t = (need (Distinct (pairs5 p)) >>= fun _ => pure (pairs5 p)).on g t1 := by
    rw [points, round_points, bind_assoc, on_bind_some e1, pure_bind, hp, round_deref]
  rw [check_eq, e, Act.on_bind, on_need]
  cases b
  · have : ¬ Distinct (pairs5 p) := fun d => by simpa using hb.2 d
    simp [round_err, round_residual, this, Meets]
  · simp [round_ok, hb.1 rfl, Meets, h1]

@[step] theorem halves_spec (h : Rounds.Rep I bits tr t) :
    halves tr ⦃ r tr' => Meets (Rounds.Rep I bits) (fun p hv => pairs5 p = hv) r tr' ((recv (Decode.points e2 5)).on g t) ⦄ := by
  unfold halves
  rw [round_samples]
  step as ⟨i, hi⟩
  have hi : i.val = 10 := by simpa using hi
  step with read_n_any (Decode.points e2 5) h i (by rw [hi, w_points]) as ⟨r, tr1, hr⟩
  rcases round_cases hr with ⟨e, rfl, e1⟩ | ⟨v, y, t1, rfl, e1, ⟨f, rfl, hlen, hf⟩, h1⟩
  · simp [round_err, round_residual, e1, Meets]
  · simp only [round_ok, bind_tc_ok]
    rw [hi] at hlen hf
    step with pairs_spec (alloc.vec.Vec.deref v) (by simpa [round_deref] using hlen.ge) as ⟨p, hp⟩
    rw [e1]
    refine ⟨?_, h1⟩
    show pairs5 p = rd (Decode.points e2 5) f
    rw [hp, round_deref]
    funext s
    have hs := s.2
    have key : ∀ j < 10, pt (l2 v.val) j = e2 (f (2 * j), f (2 * j + 1)) := fun j hj => by
      rw [← hf j hj, getElem!_pos v.val j (by omega)]
      simp [pt, List.getD_eq_getElem?_getD, hlen, hj]
    show (pt (l2 v.val) _, pt (l2 v.val) _) = _
    rw [rd_points, key _ (by omega), key _ (by omega)]
    congr 3 <;> congr 1 <;> omega

@[step] theorem fold_round_spec (h : Rounds.Rep I bits tr t) (c : Usize) (s : State) {st : St E2 5} (hs : StRel s st)
    (hr : st.ro.length < 2 ^ 16) (hm : st.mer.length < 2 ^ 16) :
    fold_round tr c s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun x st' => StRel s' st' ∧
      s'.batched = s.batched ∧ st'.out = st.out ∧ st'.cf = (toE2 x.1, toE2 x.2) :: st.cf ∧
      st'.ro.length = st.ro.length + 1 ∧ st'.mer.length ≤ st.mer.length + 5) r tr' ((foldRound c.val st).on g t) ⦄ := by
  unfold fold_round
  rw [round_form, round_samples]
  step with read_four_spec h as ⟨r, tr1, h1⟩
  rcases round_cases h1 with ⟨e, rfl, e1⟩ | ⟨a, m, t1, rfl, e1, rfl, h1⟩
  · simp [round_err, round_residual, on_bind_none e1, Meets]
  simp only [round_ok, bind_tc_ok, on_bind_some e1]
  step with pow_spec h1 4#u32 as ⟨r, tr2, h2⟩
  rcases round_cases h2 with ⟨e, rfl, e2⟩ | ⟨_, _, t2, rfl, e2, -, h2⟩
  · have e2 : (Ref.grind (powG 4)).on g t1 = none := e2
    simp [round_err, round_residual, on_bind_none e2, Meets]
  have e2 : (Ref.grind (powG 4)).on g t1 = some (_, t2) := e2
  have l2 := left_grind (powG_ne_zero 4) e2
  simp only [round_ok, bind_tc_ok, on_bind_some e2]
  step with chal_spec h2 (l2.mono (by omega)) as ⟨r, tr3, h3⟩
  obtain ⟨_, t3, e3, rfl, h3⟩ := h3.some
  have l3 : Left 99 t3 := left_chal e3 l2
  step with chal_spec h3 (l3.mono (by omega)) as ⟨β, tr4, h4⟩
  obtain ⟨_, t4, e4, rfl, h4⟩ := h4.some
  have l4 : Left 97 t4 := left_chal e4 l3
  rw [on_bind_some e3, on_bind_some e4]
  step as ⟨b, hb⟩
  rw [toE2_ONE] at hb
  rw [check_eq]
  cases b
  · have : toE2 r = 1 := by simpa using hb
    simp [round_err, round_residual, this, round_rest_one st _ _ _ (l4.mono (by omega : 20 ≤ 97)), Meets]
  have hne : toE2 r ≠ 1 := hb.1 rfl
  simp only [if_true, round_ok, bind_tc_ok]
  step with State_fold_spec s c a r β hs hr as ⟨s1, hb1, hs1⟩
  split
  · obtain ⟨c', hc⟩ : ∃ c', c.val = c' + 1 := ⟨c.val - 1, by scalar_tac⟩
    rw [hc] at hs1 ⊢
    rw [round_rest_ne _ _ _ _ hne]
    step with draw_spec h4 (l4.mono (by omega)) as ⟨x, tr5, h5⟩
    rcases round_cases h5 with ⟨e, rfl, e5⟩ | ⟨p, _, t5, rfl, e5, rfl, h5⟩
    · simp [round_err, round_residual, on_bind_none e5, Meets]
    simp only [round_ok, bind_tc_ok, on_bind_some e5, roundTail]
    step with halves_spec h5 as ⟨x, tr6, h6⟩
    rcases round_cases h6 with ⟨e, rfl, e6⟩ | ⟨hv, _, t6, rfl, e6, rfl, h6⟩
    · simp [round_err, round_residual, on_bind_none e6, Meets]
    simp only [round_ok, bind_tc_ok, on_bind_some e6]
    step with pow_spec h6 1#u32 as ⟨x, tr7, h7⟩
    rcases round_cases h7 with ⟨e, rfl, e7⟩ | ⟨_, _, t7, rfl, e7, -, h7⟩
    · have e7 : (Ref.grind (powG 1)).on g t6 = none := e7
      simp [round_err, round_residual, on_bind_none e7, Meets]
    have e7 : (Ref.grind (powG 1)).on g t6 = some (_, t7) := e7
    have l7 := left_grind (powG_ne_zero 1) e7
    simp only [round_ok, bind_tc_ok, on_bind_some e7]
    step with chals_spec h7 5#usize (l7.mono (by simp)) as ⟨v, tr8, h8⟩
    obtain ⟨_, t8, e8, ⟨rfl, hlen⟩, h8⟩ := h8.some
    have e8 : (Ref.chals 5).on g t7 = some (_, t8) := e8
    have hs2 : StRel { s1 with ahead := p, sent := hv } { st.fold (c' + 1)
        (toE2 a.val[0]!, toE2 a.val[1]!, toE2 a.val[2]!, toE2 a.val[3]!) (toE2 r) (toE2 β) (pairs5 p) with
        hv := pairs5 hv } := ⟨hs1.claim, hs1.ro, hs1.mer, rfl, rfl, hs1.old, hs1.V⟩
    step with State_merge_spec _ (alloc.vec.Vec.deref v) hs2 (by simpa [round_deref] using hlen)
      (by simpa [St.fold] using hm) as ⟨s2, hb2, hs3⟩
    rw [round_deref] at hs3
    erw [on_bind_some e8]
    exact ⟨⟨hs3, hb2.trans hb1, rfl, rfl, rfl, by simp [St.merge, St.fold]⟩, h8⟩
  · have hc : c.val = 0 := by scalar_tac
    rw [hc] at hs1 ⊢
    rw [roundRest, on_bind_some (t' := t4) (x := ()) (by simp [on_need, hne])]
    exact (spec_ok _).2 ⟨⟨hs1, hb1, rfl, rfl, rfl, by simp [St.fold]⟩, h4⟩

@[step] theorem folds_spec (h : Rounds.Rep I bits tr t) (k : Usize) (s : State) {st : St E2 5} (hs : StRel s st)
    (hk : k.val ≤ 8) (hr : st.ro.length ≤ 2 ^ 15) (hm : st.mer = []) (hc : st.cf = []) :
    outer.opening.folds tr k s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun f st' => StRel s' st' ∧
      s'.batched = s.batched ∧ st'.out = st.out ∧ FoldRel k.val f st'.cf ∧
      st'.ro.length = st.ro.length + k.val ∧ st'.mer.length ≤ 40) r tr' ((folds k.val st).on g t) ⦄ := by
  unfold outer.opening.folds folds_loop
  refine loop.spec_decr_nat (fun x => x.2.2.2.2.val) (fun x => ∃ t' st', Rounds.Rep I bits x.1 t' ∧ StRel x.2.1 st' ∧
    x.2.1.batched = s.batched ∧ st'.out = st.out ∧ x.2.2.2.2.val ≤ k.val ∧
    FoldRel (k.val - x.2.2.2.2.val) ⟨x.2.2.1, x.2.2.2.1⟩ st'.cf ∧ st'.ro.length + x.2.2.2.2.val = st.ro.length + k.val ∧
    st'.mer.length + 5 * x.2.2.2.2.val ≤ 5 * k.val ∧ (folds x.2.2.2.2.val st').on g t' = (folds k.val st).on g t) _ _ _ ?_
    ⟨t, st, h, hs, rfl, rfl, le_rfl, ⟨by simp, by simp, by rw [hc]; rfl⟩, rfl, by simp [hm], rfl⟩
  rintro ⟨tr1, s1, v, v1, c⟩ ⟨t1, st1, h1, hs1, hb, ho, hck, ⟨f1, f2, f3⟩, hro, hme, e⟩
  dsimp only at h1 hs1 hb hck f1 f2 f3 hro hme e
  simp only [folds_loop.body]
  split
  · step as ⟨c1, hc1⟩
    have hcc : c.val = c1.val + 1 := by scalar_tac
    rw [hcc, folds] at e
    step with fold_round_spec h1 c1 s1 hs1 (by omega) (by omega) as ⟨r, tr2, s2, h2⟩
    rcases round_cases h2 with ⟨x, rfl, e2⟩ | ⟨⟨r, β⟩, st2, t2, rfl, e2, ⟨g1, g2, g3, g4, g5, g6⟩, h2⟩
    · rw [on_bind_none e2] at e
      simp [round_err, round_residual, ← e, Meets]
    rw [on_bind_some e2] at e
    simp only [round_ok, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨w1, hw1⟩
    refine ⟨⟨t2, st2, h2, g1, g2.trans hb, g3.trans ho, by omega,
      ⟨by simp only [hw, List.length_append, f1, List.length_singleton]; omega,
        by simp only [hw1, List.length_append, f2, List.length_singleton]; omega, ?_⟩,
      by omega, by omega, e⟩, by omega⟩
    simp only [hw, hw1, List.map_append, List.map_singleton]
    rw [pairsOf_push (by simp [f1, f2]), g4, f3]
  · have hc0 : c.val = 0 := by scalar_tac
    rw [hc0] at e f1 f2 hro hme
    refine (spec_ok _).2 ?_
    simp only [← e, folds, Act.on_pure]
    exact ⟨⟨hs1, hb, ho, ⟨f1, f2, f3⟩, hro, (by omega : st1.mer.length ≤ 40)⟩, h1⟩

@[step] theorem drawn_words_spec (h : Rounds.Rep I bits tr t) (n : Usize) (hl : Left n.val t) :
    drawn_words tr n ⦃ v tr' =>
      Gives I bits (fun a l => wds a.val = l ∧ a.val.length = n.val) v tr' ((times Ref.word n.val).on g t) ⦄ := by
  unfold drawn_words drawn_words_loop
  have key := Field.range_loop (σ := outer.rounds.Rounds × Vec U64)
    (fun (iter1, tr1, out1) => drawn_words_loop.body iter1 tr1 out1) n.val
    (fun k s => ∃ t', (times Ref.word k).on g t = some (wds s.2.val, t') ∧ s.2.val.length = k ∧ Rounds.Rep I bits s.1 t')
    (fun y => ∃ (tr' : outer.rounds.Rounds) (a : Vec U64), y = (tr'.chain, tr'.block, tr'.block_bits, tr'.taken, tr'.rest, a) ∧
      Gives I bits (fun a l => wds a.val = l ∧ a.val.length = n.val) a tr' ((times Ref.word n.val).on g t))
    ⟨0#usize, n⟩ (tr, alloc.vec.Vec.with_capacity U64 n) rfl (by simp) ⟨t, rfl, rfl, h⟩ ?_ ?_
  · obtain ⟨_, e, tr', a, rfl, ha⟩ := spec_imp_exists key
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ha
  · rintro i it it' ⟨tr1, v⟩ hi e ⟨t1, e1, l1, h1⟩
    simp only [drawn_words_loop.body, e, bind_tc_ok]
    have hl1 : Left 1 t1 := round_left_words _ e1 (hl.mono (by omega))
    step with word_spec h1 hl1 as ⟨z, tr2, hz⟩
    obtain ⟨y, t2, e2, rfl, h2⟩ := hz.some
    dsimp only at l1
    step as ⟨v1, hv⟩
    refine ⟨_, rfl, t2, ?_, by simp [hv, l1], h2⟩
    rw [times, on_bind_some e1, on_bind_some e2, hv]
    simp [wds]
  · rintro it ⟨tr1, v⟩ e ⟨t1, e1, l1, h1⟩
    simp only [drawn_words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, tr1, v, rfl, by rw [e1]; exact ⟨⟨rfl, l1⟩, h1⟩⟩

@[step] theorem queries_spec (h : Rounds.Rep I bits tr t) (l : Level) (c : Usize) (o : Slice S2) (s : State)
    {cols i before : ℕ} {lv : Lv} {st : St E2 5} (hl : LvFits cols i before l lv) (hs : StRel s st)
    (hc : c.val ≤ 36) (ho : o.val.length = lv.k) (hm : st.mer.length ≤ 40) :
    outer.opening.queries tr l c o s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun q d =>
      ln q.xs.val = List.ofFn (fun h => (d.1 h).val) ∧ ln q.distinct.val = distinct d.1 ∧
      l2 q.coins.val = List.ofFn d.2.2 ∧ s'.batched = s.batched ∧
      StRel s' ((st.merge d.2.1).close (before - lv.k) lv.k (pt (l2 o.val))) ∧
      absSamples q.samples.val = (batchOf (K := K) (before - lv.k) (st.merge d.2.1).mer []).samples) r tr'
      ((queries lv.gq lv.t (before - lv.k + lv.rate) c.val).on g t) ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := hl.range
  have hg : lv.gq ≠ 0 := by omega
  unfold outer.opening.queries
  rw [round_queries hg r6 hc, round_samples]
  step with nonce_spec h l.gq (by rw [hl.gq]; exact hg) (by rw [hl.gq]; omega) as ⟨r, tr1, h1⟩
  rw [hl.gq] at h1
  rcases round_cases h1 with ⟨e, rfl, e1⟩ | ⟨_, _, t1, rfl, e1, -, h1⟩
  · simp [round_err, round_residual, on_bind_none e1, Meets]
  have l1 := left_grind hg e1
  simp only [round_ok, bind_tc_ok, on_bind_some e1]
  step as ⟨w, hw⟩
  have hw : w.val = (lv.t + 1) / 2 := by rw [hw, hl.t]; rfl
  step with drawn_words_spec h1 w (l1.mono (by omega)) as ⟨index, tr2, h2⟩
  obtain ⟨_, t2, e2, ⟨rfl, hil⟩, h2⟩ := h2.some
  rw [hw] at e2 hil
  have l2' : Left 82 t2 := round_left_words _ e2 (l1.mono (by omega))
  rw [if_neg (by have := hl.k; scalar_tac), on_bind_some e2]
  step with chals_spec h2 5#usize (l2'.mono (by simp)) as ⟨v, tr3, h3⟩
  obtain ⟨_, t3, e3, ⟨rfl, hlen⟩, h3⟩ := h3.some
  have e3 : (Ref.chals 5).on g t2 = some (_, t3) := e3
  have l3 : Left 72 t3 := left_chals e3 l2'
  step with State_merge_spec s (alloc.vec.Vec.deref v) hs (by simpa [round_deref] using hlen)
    (by omega) as ⟨s1, hb1, hs1⟩
  rw [round_deref] at hs1
  step with chals_spec h3 c (l3.mono (by omega)) as ⟨coins, tr4, h4⟩
  obtain ⟨_, t4, e4, ⟨rfl, hcl⟩, h4⟩ := h4.some
  have hpow : lv.k ≤ 2 ^ (before - lv.k) :=
    le_trans (by omega : lv.k ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  step with State_close_spec s1 l.n o hs1 (by rw [hl.n]; omega) (by rw [hl.n, ho]; exact hpow) as ⟨samples, s2, hb2, hs2, hsa⟩
  rw [hl.n, ho] at hs2
  rw [hl.n] at hsa
  step with query_rows_spec (alloc.vec.Vec.deref index) l.t l.depth (by rw [hl.t, round_deref]; exact hil)
    (by rw [hl.depth]; omega) as ⟨xs, hxs⟩
  rw [hl.t, hl.depth, round_deref] at hxs
  have hxs' : ln xs.val = List.ofFn fun q => (rd (Decode.rows lv.t (before - lv.k + lv.rate)) (pt (wds index.val)) q).val := by
    rw [hxs]
    refine queryRows_dec _ _ (by simpa using hil) fun j => ?_
    have hj : j.val < index.val.length := by rw [hil]; exact j.2
    show (ln index.val).getD j.val 0 = (pt (wds index.val) j.val).val
    rw [pt_wds _ _ hj]
    simp [List.getD_eq_getElem?_getD, hj]
  have hlt : ∀ x ∈ (alloc.vec.Vec.deref xs).val, x.val < 2 ^ 64 - 1 := fun x hx => by
    have : x.val ∈ ln xs.val := List.mem_map_of_mem (by rwa [round_deref] at hx)
    rw [hxs] at this
    obtain ⟨q, -, e⟩ := List.mem_map.1 this
    have h1 := queryRow_lt (ln index.val) (before - lv.k + lv.rate) q
    have h2 : 2 ^ (before - lv.k + lv.rate) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) r4
    omega
  step with distinct_rows_spec _ hlt as ⟨d, hd⟩
  rw [on_bind_some e3]
  erw [on_bind_some e4]
  refine ⟨⟨hxs', ?_, (ofFn_pt (by simpa using hcl)).symm, hb2.trans hb1, hs2, hsa⟩, h4⟩
  rw [round_deref] at hd
  show ln d.val = _
  rw [hd, hxs', sorted_ofFn]
  rfl

@[step] theorem final_rounds_spec (h : Rounds.Rep I bits tr t) (n : Usize) (s : State) {st : St E2 5} (hs : StRel s st)
    (hr : st.ro.length + n.val ≤ 2 ^ 16) :
    final_rounds tr n s ⦃ r tr' s' => Meets (Rounds.Rep I bits) (fun _ st' => StRel s' st' ∧
      s'.batched = s.batched ∧ st'.out = st.out ∧ st'.ro.length = st.ro.length + n.val) r tr'
      ((finals n.val st).on g t) ⦄ := by
  unfold final_rounds final_rounds_loop
  refine loop.spec_decr_nat (fun x => n.val - x.1.start.val) (fun x => ∃ t' st', x.1.end = n ∧ x.1.start.val ≤ n.val ∧
    Rounds.Rep I bits x.2.1 t' ∧ StRel x.2.2 st' ∧ x.2.2.batched = s.batched ∧ st'.out = st.out ∧
    st'.ro.length = st.ro.length + x.1.start.val ∧
    (finals (n.val - x.1.start.val) st').on g t' = (finals n.val st).on g t) _ _ _ ?_
    ⟨t, st, rfl, by simp, h, hs, rfl, rfl, rfl, rfl⟩
  rintro ⟨it, tr1, s1⟩ ⟨t1, st1, hn, hle, h1, hs1, hb, ho, hro, e⟩
  dsimp only at hn hle h1 hs1 hb hro e
  simp only [final_rounds_loop.body]
  by_cases hi : it.start.val < n.val
  · obtain ⟨⟨o, it'⟩, e0, rfl, i1, i2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [hn]; exact hi))
    simp only [e0, bind_tc_ok]
    rw [show n.val - it.start.val = n.val - it'.start.val + 1 by omega, round_finals] at e
    step with read_two_spec h1 as ⟨r, tr2, h2⟩
    rcases round_cases h2 with ⟨x, rfl, e2⟩ | ⟨a, m, t2, rfl, e2, rfl, h2⟩
    · rw [on_bind_none e2] at e
      simp [round_err, round_residual, ← e, Meets]
    rw [on_bind_some e2] at e
    simp only [round_ok, bind_tc_ok]
    step as ⟨c0, hc0⟩
    step as ⟨c2, hc2⟩
    step with pow_spec h2 2#u32 as ⟨r, tr3, h3⟩
    rcases round_cases h3 with ⟨x, rfl, e3⟩ | ⟨_, _, t3, rfl, e3, -, h3⟩
    · have e3 : (Ref.grind (powG 2)).on g t2 = none := e3
      rw [on_bind_none e3] at e
      simp [round_err, round_residual, ← e, Meets]
    have e3 : (Ref.grind (powG 2)).on g t2 = some (_, t3) := e3
    rw [on_bind_some e3] at e
    simp only [round_ok, bind_tc_ok]
    step with chal_spec h3 ((left_grind (powG_ne_zero 2) e3).mono (by omega)) as ⟨r, tr4, h4⟩
    obtain ⟨_, t4, e4, rfl, h4⟩ := h4.some
    rw [on_bind_some e4] at e
    step as ⟨z0, hz0⟩
    step as ⟨z1, hz1⟩
    step as ⟨z2, hz2⟩
    step as ⟨z3, hz3⟩
    step as ⟨z4, hz4⟩
    have hdl : s1.drawn.val.length = st1.ro.length := by rw [hs1.ro]; simp
    step as ⟨v, hv⟩
    refine ⟨⟨t4, { st1 with
        claim := toE2 a.val[0]! + toE2 r * (st1.claim + toE2 a.val[1]! + toE2 r * toE2 a.val[1]!)
        ro := toE2 r :: st1.ro }, i2.trans hn, by omega, h4, ⟨?_, ?_, hs1.mer, hs1.pt, hs1.hv, hs1.old, hs1.V⟩, hb, ho,
      ?_, e⟩, by omega⟩
    · have a0 : c0 = a.val[0]! := by rw [hc0]; simp
      have a1 : c2 = a.val[1]! := by rw [hc2]; simp
      show toE2 z4 = _
      rw [hz4, hz3, hz2, hz1, hz0, hs1.claim, a0, a1]
    · show _ :: st1.ro = (l2 v.val).reverse
      rw [hv, hs1.ro]
      simp
    · show st1.ro.length + 1 = _ + it'.start.val
      omega
  · obtain ⟨⟨o, it'⟩, e0, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [hn]; omega))
    simp only [e0, bind_tc_ok]
    rw [show n.val - it'.start.val = 0 by omega] at e
    refine (spec_ok _).2 ?_
    simp only [← e, finals, Act.on_pure]
    exact ⟨⟨hs1, hb, ho, (by omega : st1.ro.length = st.ro.length + n.val)⟩, h1⟩

end Refine.Aggregate.Opening

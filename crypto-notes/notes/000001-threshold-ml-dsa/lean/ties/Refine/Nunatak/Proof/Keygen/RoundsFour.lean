import Refine.Nunatak.Proof.Keygen.RoundsThree
import Refine.Nunatak.Proof.Keygen.RoundsEcho
/-! # Round 4: the tests of proofs 0 and 1, and the finals of proof 2 -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st : State H} {x x' : nunatak.keygen.Keygen} {P : Party → Bytes}
  {parts : Std.Array (alloc.vec.Vec U8) 3#usize} {roles : nunatak.Roles}
attribute [local irreducible] packQ record oracle dealtTwo dOf levelsBytes chainBytes finalBytes str64
variable [nunatak.Ext] (R : Runs H) (C : Checked) (h : Holds H own x st) (s : st.stage = 4) (hp : Parts H st parts P)
  (T : Took H st P x x') (job : x.job = .Generate roles) (hr : IsRoles roles st.roles)
include R C h s hp T job hr
theorem settle_dealer (e : st.role = 0) : nunatak.keygen.Keygen.settle x' roles parts ⦃ r x'' => Post H own x st P r x'' ⦄ := by
  obtain ⟨F, pc, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 4 := by rw [F.step, h.place.2.1, s]
  have l₁ := party_lt hr.2.1
  have l₂ := party_lt hr.2.2
  have me := (role_iff 0).1 e
  have n₂ : (P (st.roles 2)).length = 483 := by rw [hp.length s]; simp [bodyLength, me, roles_iff]
  have p₂ : (parts.val[roles.second.val]!).val.length = 483 := by rw [← n₂, ← hp.read hr.2.2, bytes_length, deref_val]
  have M : st.step noExt expandA (inbox H own st P) = st.round₄ (inbox H own st P) := by simp only [PState.step, s]
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 2] fun j n => by
    induction j using each_role st <;> simp_all [bodyLength, roles_iff]
  have tk := take_ok (P := P) h s (by omega) (Agree.refl 3 st) (me ▸ roles_ne (show (2 : Role) ≠ 0 by decide))
    (by simp [bodyLength, me, roles_iff]) fun _ => .inl (by simp [heldFrom, e])
  rw [show bodyAt H st P (st.roles 2) = ((readFinal ((P (st.roles 2)).drop 384)).map
    (.digestsFinal (readChain (P (st.roles 2))))).getD (.rho 0) by
      simp only [bodyAt, s, readBody, me, ne_eq, not_true_eq_false, if_false, if_true]; rfl] at tk
  obtain ⟨⟨f, hf, cf⟩, -⟩ := h.finals 1 (by rw [e]; decide) (by simp [s])
  have fa (b) : run H own (st.keep 3 (st.roles 2) b).dealerFinal₁ = some f := by
    have := (congrArg (run H own) (((Agree.refl 3 st).keep le_rfl (st.roles 2) b).finalAt (p := 1) (by simp))).trans hf
    simpa only [finalAt, keep_role, e] using this
  have rf : refusal H own st (early H x st) P = (disagree H own st 1 ((P (st.roles 2)).drop 384)).getD .Malformed := by
    simp only [refusal, s, e, if_true]
  rw [disagree_eq hf] at rf
  unfold nunatak.keygen.Keygen.settle
  step as ⟨out, ho⟩
  simp only [party_role K hr.1, e, if_true, roles_abc, bind_tc_ok, zero_new, zero_get, read3 _ l₁, read3 _ l₂, assert3 l₁,
    borrow3 _ l₁, write3 _ l₁, uncurry_apply_pair, chain_len]
  step as ⟨t, ht, _⟩
  refine spec_bind (agree_spec C (p := 1) rfl (w ▸ cf) t) fun r g => ?_
  rw [ht, bytes_drop, ← deref_val, hp.read hr.2.2] at g
  cases u : readFinal ((P (st.roles 2)).drop 384) with
  | none =>
    simp only [u, Option.map_none, Option.getD_none] at g rf tk
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    refine post_err ?_ rf.symm
    simp only [M, PState.round₄, e, if_true, run_bind, ex, tk, run_pure, Option.bind_some, run_failure]
  | some f' =>
    simp only [u, Option.map_some, Option.getD_some] at g rf tk
    by_cases ps : Passes f f'
    swap
    · rw [if_neg ps] at g rf
      simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
      refine post_err ?_ rf.symm
      simp only [M, PState.round₄, e, if_true, if_false, run_bind, ex, tk, run_pure, Option.bind_some, fa, run_need, ps,
        Option.bind_none]
    rw [if_pos ps] at g
    simp only [g, branch_ok, bind_tc_ok]
    have A := (Agree.refl 3 st).keep le_rfl (st.roles 2) (.digestsFinal (readChain (P (st.roles 2))) f')
    refine spec_bind (dealt_factors_spec _ (below_deref (w ▸ (h.dealer e (by omega) (by omega)).2.eq run_dealtTwoAtD)))
      fun u hu => ?_
    refine spec_bind (negated_piece _ (piece_deref (by
      rw [pc, hr.2.1]
      exact (h.pieces _ (me ▸ roles_ne (by decide)) (by simp [e, s])).eq (run_piece_seed (r := 1) (by decide))))) fun l hl => ?_
    step as ⟨c, hc, _⟩
    replace hc : bytes c.val = (P (st.roles 2)).take 384 := by
      rw [hc, ← hp.read hr.2.2, deref_val, ← bytes_take]; simp [List.slice]
    refine spec_bind (verify_first_spec (own := own) R C K hr (F.job.trans job) (p := 2) rfl e u.deref l.deref c
      (table_sum (by decide) (table_deref hu)) (table_length (by decide) (table_deref hl))
      (by rw [← bytes_length, hc, List.length_take, n₂]; rfl)) ?_
    rintro ⟨_, y⟩ ⟨rfl, V, ⟨f₂, a, c₂⟩, g⟩
    rw [hc, ← chainBytes_readChain (by omega), readChain_chainBytes'] at a g
    have m {st₃ : State H} (B : Agree 0 st st₃) (k : st₃.got 3 (st.roles 2) = some (.digestsFinal (readChain (P (st.roles 2))) f')) :
        run H own st₃.dealerFinal₂ = some f₂ := by
      simp only [PState.dealerFinal₂, run_bind, run_body, B.roles, k, Option.bind_some, B.dealtTwoAtD, B.seedPiece, B.final₁,
        run_dealtTwoAtD, run_seedPiece, lacker_eq]
      exact a
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine send_final R C (p := 2) rfl hr.2.1 (h.verified T s (by omega) le_rfl (A.stage 5) rfl rfl rfl V (.inl e) rfl
      (by rw [e]; decide) ⟨⟨f₂, ?_, c₂⟩, _, ?_, g⟩) (F.trans V.fields.1) s (V.fields.1.step ▸ step) (by omega) (by omega) rfl
      (me ▸ roles_ne (by decide)) c₂ ho fun box b => ?_
    · simp only [finalAt, (A.stage 5).role, e]; exact m ((A.stage 5).mono (by omega)) (keep_got (st := st) 3 _ _)
    · exact myDigests_sent (p := 2) ((A.stage 5).role.trans e) (.inr ⟨_, keep_got (st := st) 3 _ _⟩)
    · simp only [M, PState.round₄, e, if_true, run_bind, ex, tk, Option.bind_some, m (A.mono (by omega)) (keep_got ..), b, run_pure,
        fa, run_need, ps]
theorem settle_first (e : st.role = 1) : nunatak.keygen.Keygen.settle x' roles parts ⦃ r x'' => Post H own x st P r x'' ⦄ := by
  obtain ⟨F, pc, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 4 := by rw [F.step, h.place.2.1, s]
  have l₀ := party_lt hr.1
  have l₂ := party_lt hr.2.2
  have me := (role_iff 1).1 e
  have z₂ : st.roles 2 ≠ st.me := me ▸ roles_ne (by decide)
  have n₂ : (P (st.roles 2)).length = 9942 := by rw [hp.length s]; simp [bodyLength, me, roles_iff]
  have p₂ : (parts.val[roles.second.val]!).val.length = 9942 := by rw [← n₂, ← hp.read hr.2.2, bytes_length, deref_val]
  have M : st.step noExt expandA (inbox H own st P) = st.round₄ (inbox H own st P) := by simp only [PState.step, s]
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 2] fun j n => by
    induction j using each_role st <;> simp_all [bodyLength, roles_iff]
  have len : bodyLength st.roles 3 (st.roles 2) st.me ≠ 0 := by simp [bodyLength, me, roles_iff]
  have hd : run H own ((st.keep 3 (st.roles 2) (bodyAt H st P (st.roles 2))).delta (st.roles.symm (st.roles 2))) =
      (bodyAt H st P (st.roles 2)).head := by
    rw [Equiv.symm_apply_apply]
    exact delta_head (by rw [keep_role, e]; decide) (by rw [keep_role, e]; decide) rfl (keep_got ..)
  have b₂ : bodyAt H st P (st.roles 2) = ((unpackQ 2816 (P (st.roles 2)) 64).bind fun d =>
      (readLevels 1 ((P (st.roles 2)).drop 8160)).bind fun lv => (readFinal ((P (st.roles 2)).drop 9843)).map
        (.signerFinal (read64 (P (st.roles 2))) (valsPair d) lv)).getD (.rho 0) := by
    simp +decide only [bodyAt, s, readBody, me, ne_eq, not_true_eq_false, if_false, roles_iff, Option.map_eq_bind,
      levelsLength_one]
    rfl
  have junk (y : bodyAt H st P (st.roles 2) = .rho 0) : run H own (st.step noExt expandA (inbox H own st P)) = none := by
    have tk := take_fail (own := own) (P := P) s (by omega) (Agree.refl 3 st) z₂ len (by simp) (hd.trans (by rw [y]; rfl))
    simp +decide only [M, PState.round₄, e, if_true, if_false, run_bind, ex, tk, Option.bind_some, Option.bind_none]
  obtain ⟨⟨f, hf, cf⟩, -⟩ := h.finals 0 (by rw [e]; decide) (by simp [s])
  have fa (b) : run H own (st.keep 3 (st.roles 2) b).firstFinal₀ = some f := by
    have := (congrArg (run H own) (((Agree.refl 3 st).keep le_rfl (st.roles 2) b).finalAt (p := 0) (by simp))).trans hf
    simpa only [finalAt, keep_role, e] using this
  have rf : refusal H own st (early H x st) P = (disagree H own st 0 ((P (st.roles 2)).drop 9843)).getD .Malformed := by
    simp +decide only [refusal, s, e, if_true, if_false, levelsLength_one]
  rw [disagree_eq hf] at rf
  obtain ⟨-, ⟨_, e₁, hd₁⟩, dg⟩ := h.first e (by omega) (by omega)
  cases e₁.symm.trans run_dOneAtE₁
  have xc : Below 3 (x'.work.digits.val[roles.dealer.val]!).val (recOf H st 0).digit := by
    rw [w, hr.1]; exact (dg 2 (by decide)).eq (run_digits 2)
  unfold nunatak.keygen.Keygen.settle
  step as ⟨out, ho⟩
  simp +decide only [party_role K hr.1, party_role K hr.2.1, e, if_true, if_false, roles_abc, bind_tc_ok, zero_new, zero_get,
    read3 _ l₀, read3 _ l₂, assert3 l₀, borrow3 _ l₀, write3 _ l₀, uncurry_apply_pair, held_len, coeffs_len, packed_pair,
    levels_len_second]
  step as ⟨body, hb, _⟩
  replace hb : bytes body.val = (P (st.roles 2)).drop 64 := by rw [hb, bytes_drop, ← deref_val, hp.read hr.2.2]
  have lb : body.val.length = 9878 := by rw [← bytes_length, hb, List.length_drop, n₂]
  step as ⟨n, hn⟩
  replace hn : n.val = 9779 := hn
  step as ⟨t, ht, _⟩
  refine spec_bind (agree_spec C (p := 0) rfl (w ▸ cf) t) fun r g => ?_
  rw [ht, bytes_drop, hb, hn, List.drop_drop] at g
  cases u : readFinal ((P (st.roles 2)).drop 9843) with
  | none =>
    simp only [u, Option.getD_some] at g rf
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (junk (by simp [b₂, u])) rf.symm
  | some f' =>
    simp only [u, Option.map_some] at g rf b₂
    by_cases ps : Passes f f'
    swap
    · rw [if_neg ps] at g rf
      simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
      refine post_err ?_ rf.symm
      cases u₁ : unpackQ 2816 (P (st.roles 2)) 64
      · exact junk (by simp [b₂, u₁])
      cases u₂ : readLevels 1 ((P (st.roles 2)).drop 8160)
      · exact junk (by simp [b₂, u₂])
      simp only [u₁, u₂, Option.bind_some, Option.getD_some] at b₂
      have tk := take_ok (P := P) h s (by omega) (Agree.refl 3 st) z₂ len fun _ => .inr (by rw [hd, b₂]; rfl)
      simp +decide only [M, PState.round₄, e, if_true, if_false, run_bind, ex, tk, b₂, run_pure, Option.bind_some, fa, run_need, ps,
        Option.bind_none]
    rw [if_pos ps] at g rf
    simp only [g, branch_ok, bind_tc_ok]
    step as ⟨s₁, e₁, _⟩
    replace e₁ : bytes s₁.val = ((P (st.roles 2)).drop 64).take 8096 := by rw [e₁, ← hb, ← bytes_take]; simp [List.slice]
    refine spec_bind (unpack_spec 2816 s₁ _ rfl (by decide) (by decide)) fun r g' => ?_
    rw [if_pos (by rw [← bytes_length, e₁, List.length_take, List.length_drop, n₂]; rfl), e₁, unpackQ_take _ (by decide),
      unpackQ_drop] at g'
    cases u₁ : unpackQ 2816 (P (st.roles 2)) 64 <;> rw [u₁] at g' b₂ <;> cases r <;> try exact g'.elim
    · cases (g' : _ = Abort.Malformed)
      simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
      exact post_err (junk b₂) rf.symm
    rename_i d d2
    replace g' : IsPiece d2.val (valsPair d) := by rw [IsPiece, pairVals_valsPair]; exact g'
    simp only [branch_ok, bind_tc_ok, Option.bind_some] at b₂ ⊢
    have y₂ : bytes (x'.held.val[(st.roles 2).val]!).val = str64 (read64 (P (st.roles 2))) := by
      rw [T.2, if_pos ⟨z₂, roles_ne (by decide), by rw [e]; decide, by simp [s]⟩, str64_read64 (by omega)]
    refine spec_bind (digit_factors_spec _ (below_deref xc)) fun v hv => ?_
    refine spec_bind (negated_piece d2.deref (piece_deref g')) fun l hl => ?_
    step as ⟨s₆, e₆, _⟩
    refine spec_bind (verify_second_spec (own := own) R C K hr (F.job.trans job) (p := 2) rfl e v.deref l.deref s₆ _
      (δ := read64 (P (st.roles 2))) (stmt := .inr (valsPair d)) (rest := ((P (st.roles 2)).drop 8160).take 1683)
      (table_sum (by decide) (table_deref hv)) (table_length (by decide) (table_deref hl))
      (by
        rw [stmt_inr, pairVals_valsPair, packQ_unpackQ u₁ (by decide) (by omega), show 8160 = 64 + 8096 from rfl,
          ← List.drop_drop, ← List.take_add, e₆, ← hb, ← bytes_take, hn]
        simp [List.slice])
      (by rw [stmt_inr, packPair_length]; rfl) (by rw [List.length_take, List.length_drop, n₂]; simp) fun _ => y₂) ?_
    rintro ⟨r, y⟩ v₂
    have cut : readLevels 2 (((P (st.roles 2)).drop 8160).take 1683) = readLevels 1 ((P (st.roles 2)).drop 8160) := by
      rw [readLevels_two]
      cases k : readLevels 1 ((P (st.roles 2)).drop 8160) with
      | some lv =>
        rw [← levelsLength_one, ← levelsBytes_readLevels k, ← List.append_nil (levelsBytes 1 lv)]
        exact readLevels_levelsBytes (readLevels_trimmed k) []
      | none =>
        cases k' : readLevels 1 (((P (st.roles 2)).drop 8160).take 1683) with
        | none => rfl
        | some lv =>
          have := readLevels_levelsBytes (readLevels_trimmed k') (((P (st.roles 2)).drop 8160).drop 1683)
          rw [levelsBytes_readLevels k', levelsLength_one, take_take_self, List.take_append_drop, k] at this
          cases this
    simp only [uncurry_apply_pair, uncurry'_pair, cut] at v₂ ⊢
    cases k : readLevels 1 ((P (st.roles 2)).drop 8160) <;> simp only [k, Option.bind_none, Option.bind_some, Option.getD_none,
      Option.getD_some] at v₂ b₂
    · simp only [v₂, branch_err, residual_err, bind_tc_ok, spec_ok]
      exact post_err (junk b₂) rf.symm
    rename_i lv
    obtain ⟨rfl, V, ⟨f₂, a₂, c₂⟩, g₂, d₂, h₂⟩ := v₂
    obtain ⟨F₁, hd', pc', w₁, w₂, w₃, w₄⟩ := V.fields
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (third_piece_spec _ d2.deref _ (piece_deref (by rw [w₃, w]; exact hd₁)) (piece_deref g')
      (below_deref (by rw [w₄]; exact xc))) fun sc pcc => ?_
    have tk := take_ok (P := P) h s (by omega) (Agree.refl 3 st) z₂ len fun _ => .inr (by rw [hd, b₂]; rfl)
    rw [b₂] at tk
    have A := (Agree.refl 3 st).keep le_rfl (st.roles 2) (.signerFinal (read64 (P (st.roles 2))) (valsPair d) lv f')
    have m {st₃ : State H} (B : Agree 0 st st₃)
        (k : st₃.got 3 (st.roles 2) = some (.signerFinal (read64 (P (st.roles 2))) (valsPair d) lv f')) :
        run H own st₃.firstFinal₂ = some f₂ := by
      simp only [PState.firstFinal₂, run_bind, run_body, B.roles, k, Option.bind_some, B.digits, B.final₂, run_digits, lacker_eq]
      exact a₂
    have aft {st₅ : State H} (B : Agree 3 st st₅) (s₅ : st₅.stage = 5) (kf : st₅.kept = st.kept ∧ st₅.fresh = st.fresh)
        (got : st₅.got 3 (st.roles 2) = some (.signerFinal (read64 (P (st.roles 2))) (valsPair d) lv f')) : After H own
        { y with pieces := (y.pieces.set roles.dealer y.pieces.val[roles.dealer.val]!).set roles.dealer sc } st₅ := by
      refine h.later s (by omega) (by omega) B s₅ kf.1 kf.2 (F.trans (F₁.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (fun r z => ⟨fun k => hd' ▸ T.known (s ▸ k) z, fun k => ?_⟩) (fun p z => ⟨fun k => ?_, fun k => ?_⟩)
        (fun _ _ => by simp only [w₁, w₂, w₃, w₄, w, and_self])
        (fun p z => ⟨fun k => w ▸ V.2 p (by rintro rfl; simp [finalFrom] at k), fun k => ?_⟩)
        (fun _ _ => by omega) (fun _ _ => by omega) fun y => by split at y <;> omega
      · obtain rfl : r = 2 := by by_contra n; simp [heldFrom, e, n] at k
        exact ⟨_, delta_head (a := 2) (by rw [B.role, e]; decide) (by rw [B.role, e]; decide) rfl
          (by rw [B.roles]; exact got), hd' ▸ y₂⟩
      · have n : p ≠ st.roles 0 := by rintro rfl; simp [pieceFrom, e] at k
        simp only [get3 _ l₀, hr.1, Fin.val_inj, n, if_false, pc', pc]
      · obtain rfl : p = st.roles 0 := by by_contra n; simp [pieceFrom, e, n] at k
        simp only [get3 _ l₀, hr.1, if_true]
        refine ⟨_, ?_, pcc⟩
        rw [← B.roles, piece_third]
        simp only [Option.mem_def, PState.pieceCAt, B.role, e, if_true, run_bind, B.dOneAtE₁, run_dOneAtE₁, PState.dTwoAtE₁,
          run_body, B.roles, got, B.digits, run_digits, Option.bind_some, run_pure, lacker_eq]
      · obtain rfl : p = 2 := by by_contra n; simp [finalFrom, n] at k
        refine ⟨⟨_, by simp only [finalAt, B.role, e]; exact m (B.mono (by omega)) got, c₂⟩, g₂, ?_, h₂⟩
        simp +decide only [Option.mem_def, PState.myDigests, B.role, e, if_false, run_bind, run_body, B.roles, got,
          Option.bind_some, B.digestsOf]
        exact d₂
    refine send_final R C (p := 2) rfl hr.1 (aft (A.stage 5) rfl ⟨rfl, rfl⟩ (keep_got (st := st) 3 _ _))
      (F.trans (F₁.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) s (F₁.step ▸ step) (by omega) (by omega) rfl
      (me ▸ roles_ne (by decide)) c₂ ho fun box b => ?_
    simp +decide only [M, PState.round₄, e, if_true, if_false, run_bind, ex, tk, Option.bind_some,
      m (A.mono (by omega)) (keep_got ..), b, run_pure, fa, run_need, ps]
omit R in
theorem settle_second (e : st.role = 2) : nunatak.keygen.Keygen.settle x' roles parts ⦃ r x'' => Post H own x st P r x'' ⦄ := by
  obtain ⟨F, pc, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have me := (role_iff 2).1 e
  have z₀ : st.roles 0 ≠ st.me := me ▸ roles_ne (by decide)
  have z₁ : st.roles 1 ≠ st.me := me ▸ roles_ne (by decide)
  have M : st.step noExt expandA (inbox H own st P) = st.round₄ (inbox H own st P) := by simp only [PState.step, s]
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 0, st.roles 1] fun j n => by
    induction j using each_role st <;> simp_all [bodyLength, roles_iff]
  have A₀ := (Agree.refl 3 st).keep le_rfl (st.roles 0) (bodyAt H st P (st.roles 0))
  have A := A₀.keep le_rfl (st.roles 1) (bodyAt H st P (st.roles 1))
  have t₀ := take_ok (P := P) h s (by omega) (Agree.refl 3 st) z₀ (by simp [bodyLength, me, roles_iff]) fun n => absurd (by simp) n
  have t₁ := take_ok (P := P) h s (by omega) A₀ z₁ (by simp [bodyLength, me, roles_iff]) fun _ => .inl (by simp [heldFrom, e])
  have kf : ∀ a b, ((st.keep 3 (st.roles 0) a).keep 3 (st.roles 1) b).kept = st.kept ∧
    ((st.keep 3 (st.roles 0) a).keep 3 (st.roles 1) b).fresh = st.fresh := fun _ _ => ⟨rfl, rfl⟩
  replace kf := kf (bodyAt H st P (st.roles 0)) (bodyAt H st P (st.roles 1))
  generalize (st.keep 3 (st.roles 0) _).keep 3 (st.roles 1) _ = st₂ at A t₁ kf
  generalize st.keep 3 (st.roles 0) _ = st₁ at t₀ t₁
  rw [body_final (.inl ⟨s, me ▸ z₀⟩)] at t₀
  rw [body_final (.inl ⟨s, me ▸ z₁⟩)] at t₁
  obtain ⟨⟨f₀, hf₀, c₀⟩, -⟩ := h.finals 0 (by rw [e]; decide) (by simp [s])
  obtain ⟨⟨f₁, hf₁, c₁⟩, -⟩ := h.finals 1 (by rw [e]; decide) (by simp [s])
  have a₀ : run H own st₂.secondFinal₀ = some f₀ := by
    simpa only [finalAt, A.role, e] using (congrArg (run H own) (A.finalAt (p := 0) (by simp))).trans hf₀
  have a₁ : run H own st₂.secondFinal₁ = some f₁ := by
    simpa only [finalAt, A.role, e] using (congrArg (run H own) (A.finalAt (p := 1) (by simp))).trans hf₁
  have rf : refusal H own st (early H x st) P =
      (disagree H own st 0 (P (st.roles 1)) <|> disagree H own st 1 (P (st.roles 0))).getD .Malformed := by
    simp +decide only [refusal, s, e, if_false]
  rw [disagree_eq hf₀, disagree_eq hf₁] at rf
  have model : run H own (st.step noExt expandA (inbox H own st P)) = (readFinal (P (st.roles 0))).bind fun fD =>
      (readFinal (P (st.roles 1))).bind fun fE => if Passes f₀ fE ∧ Passes f₁ fD then
        some (fun _ => none, { st₂ with stage := 5 }) else none := by
    cases u₀ : readFinal (P (st.roles 0)) <;> cases u₁ : readFinal (P (st.roles 1)) <;> rw [u₀] at t₀ <;> rw [u₁] at t₁ <;>
      simp +decide only [M, PState.round₄, e, if_false, run_bind, ex, t₀, t₁, Option.bind_some, run_pure, Option.map_none,
        Option.map_some, Option.getD_none, Option.getD_some, run_failure, Option.bind_none, a₀, a₁, run_need, passes_comm _ f₀,
        passes_comm _ f₁]
    split_ifs <;> simp_all
  unfold nunatak.keygen.Keygen.settle
  step as ⟨out, ho⟩
  simp +decide only [party_role K hr.1, party_role K hr.2.1, e, if_false, bind_tc_ok, read3 _ (party_lt hr.1),
    read3 _ (party_lt hr.2.1), read3 _ (party_lt hr.2.2)]
  refine spec_bind (agree_spec C (p := 0) rfl (w ▸ c₀) _) fun r g => ?_
  rw [hp.read hr.2.1] at g
  cases u₁ : readFinal (P (st.roles 1)) <;> simp only [u₁] at g rf model
  · simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (by simp [model]) rf.symm
  rename_i fE
  by_cases p₀ : Passes f₀ fE
  swap
  · rw [if_neg p₀] at g rf
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (by simp [model, p₀]) rf.symm
  rw [if_pos p₀] at g rf
  simp only [g, branch_ok, bind_tc_ok]
  refine spec_bind (agree_spec C (p := 1) rfl (w ▸ c₁) _) fun r g => ?_
  rw [hp.read hr.1] at g
  cases u₀ : readFinal (P (st.roles 0)) <;> simp only [u₀] at g rf model
  · simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err model rf.symm
  rename_i fD
  by_cases p₁ : Passes f₁ fD
  swap
  · rw [if_neg p₁] at g rf
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (by simp [model, p₁]) rf.symm
  rw [if_pos p₁] at g
  simp only [g, branch_ok, bind_tc_ok, spec_ok]
  refine post_ok (h.later s (by omega) (by omega) (A.stage 5) rfl kf.1 kf.2 F
    (fun r z => ⟨fun k => T.known (s ▸ k) z, fun k => by simp [heldFrom, e] at k⟩)
    (fun p _ => ⟨fun _ => by rw [pc], fun k => by simp [pieceFrom, e] at k⟩) (fun _ n => absurd e n)
    (fun p z => ⟨fun _ => by rw [w]; exact ⟨rfl, rfl⟩, fun k => by simp [finalFrom, e ▸ z] at k⟩) (fun _ _ => by omega)
    (fun _ _ => by omega) fun y => by split at y <;> simp at y) ?_ F (by rw [s]) A.me (sends_none (by omega) ho)
  rw [model, Option.bind_some, Option.bind_some, if_pos ⟨p₀, p₁⟩]
omit h s hp T job hr in
theorem acts_four : Acts H 4 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  have F := T.fields.1
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [show x'.step.val = 4 by rw [F.step, h.place.2.1, s], F.job.trans job]
  rcases role_cases st with e | e | e
  exacts [settle_dealer R C h s hp T job hr e, settle_first R C h s hp T job hr e, settle_second C h s hp T job hr e]

omit h s hp T job hr in
/-- act at each stage from 2 to 8. -/
theorem acts_late {k : ℕ} (a : 2 ≤ k) (b : k ≤ 8) : Acts H k := by
  interval_cases k
  exacts [acts_two R C, acts_three R C, acts_four R C, acts_five R C, acts_six R, acts_seven R, acts_eight R]

end Refine.Nunatak.Keygen

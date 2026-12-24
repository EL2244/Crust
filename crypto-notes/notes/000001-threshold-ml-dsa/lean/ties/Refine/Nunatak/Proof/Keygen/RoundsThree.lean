import Refine.Nunatak.Proof.Keygen.RoundsEarly
/-! # Round 3: the first finals, and E₂'s proof -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {x x' x₁ : nunatak.keygen.Keygen} {P : Party → Bytes}
  {parts : Std.Array (alloc.vec.Vec U8) 3#usize} {roles : nunatak.Roles}
attribute [local irreducible] packQ record oracle dealtTwo dOf levelsBytes chainBytes finalBytes str64
theorem Agree.trans {n m : ℕ} {st'' : State H} (h : Agree n st st') (h' : Agree m st' st'') (l : n ≤ m) : Agree n st st'' :=
  ⟨h'.me.trans h.me, h'.roles.trans h.roles, h'.sid.trans h.sid, h'.keys.trans h.keys,
    fun r k => (h'.got r (by omega)).trans (h.got r k)⟩
theorem Verified.fields {p} (V : Verified p x x') : Fixed x x' ∧ x'.held = x.held ∧ x'.pieces = x.pieces ∧
    x'.work.dealt1 = x.work.dealt1 ∧ x'.work.dealt2 = x.work.dealt2 ∧ x'.work.d1 = x.work.d1 ∧ x'.work.digits = x.work.digits := by
  have := V.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← this]
theorem myDigests_sent {p : Fin 3} {g} (role : st.role = if p = 0 then 1 else 0)
    (got : st.got (if p = 2 then 3 else 2) (st.roles p) = some (.digests g) ∨
      ∃ f, st.got (if p = 2 then 3 else 2) (st.roles p) = some (.digestsFinal g f)) : run H own (st.myDigests p) = some g := by
  rcases (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p with rfl | rfl | rfl <;> rcases got with got | ⟨_, got⟩ <;>
    simp +decide only [if_true, if_false] at role got <;>
    simp only [PState.myDigests, role, if_true, run_bind, run_body, got, Option.bind_some, run_pure]
/-- A first verifier learns one final, and nothing else. -/
theorem Holds.verified {n : ℕ} {p : Fin 3} (h : Holds H own x st) (T : Took H st P x x') (s : st.stage = n + 1) (two : 2 ≤ n)
    (l : n ≤ 3) (A : Agree n st st') (s' : st'.stage = n + 2) (kept : st'.kept = st.kept) (fresh : st'.fresh = st.fresh)
    (V : Verified p x' x₁) (first : st.role = 0 ∨ st.role = 1 ∧ n = 2) (at_ : finalFrom p = n + 2)
    (sole : ∀ p' ≠ st.role, finalFrom p' = n + 2 → p' = p)
    (new : Is H own (finalAt st' p) (IsFinal x₁.work.finals.val[p.val]!) ∧
      Is H own (st'.myDigests p) fun g => bytes (x₁.work.chains.val[p.val]!).val = chainBytes g) : After H own x₁ st' := by
  obtain ⟨F, pc, w, -⟩ := T.fields
  obtain ⟨F', hd, pc', a, b, c, d⟩ := V.fields
  refine h.later s two (by omega) A s' kept fresh (F.trans F') (fun r z => ⟨fun k => hd ▸ T.known (s ▸ k) z, fun k => ?_⟩)
    (fun p' _ => ⟨fun _ => by rw [pc', pc], fun k => ?_⟩) (fun _ _ => by rw [a, b, c, d, w]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun p' z => ⟨fun k => w ▸ V.2 p' (by rintro rfl; omega), fun k => sole p' z k ▸ new⟩) (fun _ _ => by omega)
    (fun _ _ => by omega) fun y => by split at y <;> omega
  · rcases first with e | ⟨e, rfl⟩ <;> simp only [heldFrom, e] at k <;> split_ifs at k <;> simp_all <;> omega
  · rcases first with e | ⟨e, rfl⟩ <;> simp only [pieceFrom, e] at k <;> split_ifs at k <;> simp_all <;> omega

variable [nunatak.Ext] (R : Runs H) (C : Checked)
include R C
/-- The end of a first verifier's step: its final goes to the party in role b. -/
theorem send_final {p : Fin 3} {pu : Usize} (hp : pu.val = p) {s : ℕ} {st₁ : State H} {b : Role} {a : Usize}
    (ha : a.val = st.roles b) (aft : After H own x₁ { st₁ with stage := s + 1 }) (F : Fixed x x₁) (hs : st.stage = s)
    (step : x₁.step.val = s) (three : 3 ≤ s) (l : s ≤ 8) (me : st₁.me = st.me) (z : st.roles b ≠ st.me) {f}
    (hf : IsFinal x₁.work.finals.val[p.val]! f) {out : Std.Array (alloc.vec.Vec U8) 3#usize} (ho : ∀ j : ℕ, (out.val[j]!).val = [])
    (e : ∀ box, run H own (st₁.sendWith s [(st.roles b, .final f)]) = some box →
      run H own (st.step noExt expandA (inbox H own st P)) = some (box, { st₁ with stage := s + 1 })) : (do
      let v ← nunatak.keygen.Keygen.final_bytes x₁ pu
      ok (core.result.Result.Ok ((out.set a out.val[a.val]!).set a v), x₁)) ⦃ r x'' => Post H own x st P r x'' ⦄ := by
  refine spec_bind (final_bytes_spec C hp hf) fun v hv => (spec_ok _).2 ?_
  obtain ⟨box, b₁, b₂⟩ := sends_ok (st₁ := st₁) aft step rfl (by omega) l (fun _ => three) ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    [(st.roles b, .final f)] (by simpa [me] using z) (out := (out.set a out.val[a.val]!).set a v) fun j => by
      rw [find_one]
      simp only [get3 _ (party_lt ha), ha, Fin.val_inj]
      split_ifs
      · rw [hv, bodyBytes]
      · rw [ho]; rfl
  exact post_ok aft (e box b₁) F (by rw [hs]) me (hs ▸ b₂)
theorem second_signer_spec (h : Holds H own x st) (s : st.stage = 3) (hp : Parts H st parts P) (T : Took H st P x x')
    (job : x.job = .Generate roles) (hr : IsRoles roles st.roles) (e : st.role = 2) :
    nunatak.keygen.Keygen.second_signer x' roles parts ⦃ r x'' => Post H own x st P r x'' ⦄ := by
  obtain ⟨F, pc, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 3 := by rw [F.step, h.place.2.1, s]
  have l₀ := party_lt hr.1
  have l₁ := party_lt hr.2.1
  have lm := party_lt K.party
  have me := (role_iff 2).1 e
  have big := usize_big
  have z₀ : st.roles 0 ≠ st.me := me ▸ roles_ne (by decide)
  have z₁ : st.roles 1 ≠ st.me := me ▸ roles_ne (by decide)
  have n₀ : (P (st.roles 0)).length = 34529 := by rw [hp.length s]; simp [bodyLength, me, roles_iff]
  have n₁ : (P (st.roles 1)).length = 9843 := by rw [hp.length s]; simp [bodyLength, me, roles_iff]
  have M : st.step noExt expandA (inbox H own st P) = st.round₃ (inbox H own st P) := by simp only [PState.step, s]
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 0, st.roles 1] fun j n => by
    induction j using each_role st <;> simp_all [bodyLength, roles_iff]
  have t₀ := take_ok (P := P) h s le_rfl (Agree.refl 2 st) z₀ (by simp [bodyLength, me, roles_iff]) fun n => absurd (by simp) n
  have A₀ := (Agree.refl 2 st).keep le_rfl (st.roles 0) (bodyAt H st P (st.roles 0))
  have hd : run H own ((st.keep 2 (st.roles 1) (bodyAt H st P (st.roles 1))).delta (st.roles.symm (st.roles 1))) =
      (bodyAt H st P (st.roles 1)).head := by
    rw [Equiv.symm_apply_apply]
    exact delta_head (by rw [keep_role, e]; decide) (by rw [keep_role, e]; decide) rfl (keep_got ..)
  have len₁ : bodyLength st.roles 2 (st.roles 1) st.me ≠ 0 := by simp [bodyLength, me, roles_iff]
  have b₀ : bodyAt H st P (st.roles 0) = ((unpackQ 11264 (P (st.roles 0)) 0).bind fun o =>
      (readLevels 0 ((P (st.roles 0)).drop 32384)).map (.dealt o)).getD (.rho 0) := by
    simp only [bodyAt, s, readBody, me, ne_eq, not_true_eq_false, if_false, if_true, Option.map_eq_bind]; rfl
  have b₁ : bodyAt H st P (st.roles 1) = ((unpackQ 2816 (P (st.roles 1)) 64).bind fun d =>
      (readLevels 1 ((P (st.roles 1)).drop 8160)).map (.signer (read64 (P (st.roles 1))) (valsPair d))).getD (.rho 0) := by
    simp +decide only [bodyAt, s, readBody, me, ne_eq, not_true_eq_false, if_false, roles_iff, Option.map_eq_bind]; rfl
  have bad (y : bodyAt H st P (st.roles 0) = .rho 0 ∨ bodyAt H st P (st.roles 1) = .rho 0) (x'') :
      Post H own x st P (.Err .Malformed) x'' := by
    refine post_err ?_ (by simp only [refusal, s])
    by_cases c : (bodyAt H st P (st.roles 1)).head.isSome
    · have t₁ := take_ok (P := P) h s le_rfl A₀ z₁ len₁ fun _ => .inr (hd ▸ c)
      have y := y.resolve_right fun y => by rw [y] at c; cases c
      rw [y] at t₀ t₁
      simp +decide only [M, PState.round₃, e, if_false, run_bind, ex, t₀, t₁, Option.bind_some, PState.secondFinal₀, run_body,
        keep_roles, keep_got_ne _ (.inr (roles_ne (st := st) (show (0 : Role) ≠ 1 by decide))), keep_got, run_failure,
        Option.bind_none]
    · have t₁ := take_fail (own := own) (P := P) s le_rfl A₀ z₁ len₁ (by simp) (hd.trans (by simpa using c))
      simp +decide only [M, PState.round₃, e, if_false, run_bind, ex, t₀, t₁, Option.bind_some, Option.bind_none]
  have p₀ : (parts.val[roles.dealer.val]!).val.length = 34529 := by rw [← n₀, ← hp.read hr.1, bytes_length, deref_val]
  have p₁ : (parts.val[roles.first.val]!).val.length = 9843 := by rw [← n₁, ← hp.read hr.2.1, bytes_length, deref_val]
  unfold nunatak.keygen.Keygen.second_signer
  simp only [roles_abc, bind_tc_ok, zero_new, zero_get, Std.lift, dealt_len, coeffs_len, packed_dealt, packed_pair, read3 _ l₀,
    read3 _ l₁, write3 _ lm, held_len]
  step as ⟨fe, hfe, _⟩
  replace hfe : bytes fe.val = (P (st.roles 1)).drop 64 := by rw [hfe, bytes_drop, ← deref_val, hp.read hr.2.1]
  have lfe : fe.val.length = 9779 := by rw [← bytes_length, hfe, List.length_drop, n₁]
  step as ⟨s₀, e₀, _⟩
  replace e₀ : bytes s₀.val = (P (st.roles 0)).take 32384 := by
    rw [e₀, ← hp.read hr.1, deref_val, ← bytes_take]; simp [List.slice]
  refine spec_bind (unpack_spec 11264 s₀ _ rfl (by decide) (by decide)) fun r g => ?_
  rw [if_pos (by rw [← bytes_length, e₀, List.length_take, n₀]; rfl), e₀, unpackQ_take _ (by decide)] at g
  cases u₀ : unpackQ 11264 (P (st.roles 0)) 0 <;> rw [u₀] at g b₀ <;> cases r <;> try exact g.elim
  · cases (g : _ = Abort.Malformed)
    simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
    exact bad (.inl b₀) _
  rename_i o₂ dealt2
  replace g : Below q dealt2.val o₂ := g
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s₁, e₁, _⟩
  replace e₁ : bytes s₁.val = ((P (st.roles 1)).drop 64).take 8096 := by rw [e₁, ← hfe, ← bytes_take]; simp [List.slice]
  refine spec_bind (unpack_spec 2816 s₁ _ rfl (by decide) (by decide)) fun r g' => ?_
  rw [if_pos (by rw [← bytes_length, e₁, List.length_take, List.length_drop, n₁]; rfl), e₁, unpackQ_take _ (by decide),
    unpackQ_drop] at g'
  cases u₁ : unpackQ 2816 (P (st.roles 1)) 64 <;> rw [u₁] at g' b₁ <;> cases r <;> try exact g'.elim
  · cases (g' : _ = Abort.Malformed)
    simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
    exact bad (.inr b₁) _
  rename_i d d1
  replace g' : IsPiece d1.val (valsPair d) := by rw [IsPiece, pairVals_valsPair]; exact g'
  simp only [branch_ok, bind_tc_ok, Option.bind_some] at b₀ b₁ ⊢
  refine spec_bind (held_digest_spec R K _ hr.2.1 dealt2.deref (below_deref g)) fun δ₂ g₂ => ?_
  generalize ey : ({ x' with held := x'.held.set x'.party δ₂ } : nunatak.keygen.Keygen) = y
  have Fy : Fixed x' y := ey ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have Ky := K.fixed Fy
  have jy : y.job = .Generate roles := Fy.job.trans (F.job.trans job)
  have y₁ : bytes (y.held.val[(st.roles 1).val]!).val = str64 (read64 (P (st.roles 1))) := by
    rw [← ey, get3 _ lm, K.party, if_neg (Fin.val_ne_of_ne z₁), T.2,
      if_pos ⟨z₁, roles_ne (by decide), by rw [e]; decide, by simp [s]⟩, str64_read64 (by omega)]
  have y₂ : bytes (y.held.val[st.me.val]!).val = str64 (oracle H (.digest (recOf H st 1).held (.held o₂))) := by
    rw [← ey, get3 _ lm, K.party, if_pos rfl, g₂]
  refine spec_bind (digits_spec R Ky _ hr.1) fun xc hc => ?_
  refine spec_bind (digits_spec R Ky _ hr.2.1) fun xb hb => ?_
  refine spec_bind (bits_second_spec xb.deref (below_deref hb)) fun bits hbits => ?_
  refine spec_bind (negated_dealt dealt2.deref (below_deref g)) fun l2 hl2 => ?_
  refine spec_bind (verify_second_spec (own := own) R C Ky hr jy (p := 0) rfl e bits.deref l2.deref _ _ (δ := 0)
    (stmt := .inl o₂) (rest := (P (st.roles 0)).drop 32384) (table_sum₀ (table_deref hbits)) (table_length₀ (table_deref hl2))
    (by rw [hp.read hr.1, stmt_inl, packQ_unpackQ u₀ (by decide) (by omega), List.drop_zero, List.take_append_drop])
    (by rw [stmt_inl, packDealt_length]; rfl) (by rw [List.length_drop, n₀]; simp) fun n => absurd rfl n) ?_
  rintro ⟨r, y₀⟩ v₀
  simp only [uncurry_apply_pair, uncurry'_pair] at v₀ ⊢
  cases k₀ : readLevels 0 ((P (st.roles 0)).drop 32384) <;> simp only [k₀, Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some] at v₀ b₀
  · simp only [v₀, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact bad (.inl b₀) _
  rename_i lv₀
  obtain ⟨rfl, V₀, ⟨f₀, a₀, c₀⟩, g₀, d₀, h₀⟩ := v₀
  obtain ⟨F₀, hd₀, pc₀, -⟩ := V₀.fields
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (digit_factors_spec xc.deref (below_deref hc)) fun v hv => ?_
  refine spec_bind (negated_piece d1.deref (piece_deref g')) fun l21 hl21 => ?_
  refine spec_bind (verify_second_spec (own := own) R C (Ky.fixed F₀) hr (F₀.job.trans jy) (p := 1) rfl e v.deref l21.deref _ _
    (δ := read64 (P (st.roles 1))) (stmt := .inr (valsPair d)) (rest := (P (st.roles 1)).drop 8160)
    (table_sum (by decide) (table_deref hv)) (table_length (by decide) (table_deref hl21))
    (by rw [hfe, stmt_inr, pairVals_valsPair, packQ_unpackQ u₁ (by decide) (by omega), show 8160 = 64 + 8096 from rfl,
      ← List.drop_drop, List.take_append_drop])
    (by rw [stmt_inr, packPair_length]; rfl) (by rw [List.length_drop, n₁]; simp) fun _ => hd₀ ▸ y₁) ?_
  rintro ⟨r, y₃⟩ v₁
  simp only [uncurry_apply_pair, uncurry'_pair] at v₁ ⊢
  cases k₁ : readLevels 1 ((P (st.roles 1)).drop 8160) <;> simp only [k₁, Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some] at v₁ b₁
  · simp only [v₁, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact bad (.inr b₁) _
  rename_i lv₁
  obtain ⟨rfl, V₁, ⟨f₁, a₁, c₁⟩, g₁, d₁, h₁⟩ := v₁
  obtain ⟨F₁, hd₁, pc₁, -⟩ := V₁.fields
  have F₃ := (Fy.trans F₀).trans F₁
  have K₃ := K.fixed F₃
  have lm₃ := party_lt K₃.party
  obtain ⟨c₀', h₀'⟩ := V₁.2 0 (by decide)
  rw [← c₀'] at c₀
  rw [← h₀'] at h₀
  rw [← hd₀, ← hd₁] at y₁ y₂
  simp only [branch_ok, bind_tc_ok, assert3 l₀, assert3 l₁, borrow3 _ l₀, borrow3 _ l₁, write3 _ l₀, write3 _ l₁, read3 _ l₁,
    read3 _ lm₃, get3 _ l₁, get3 _ l₀, if_true, uncurry_apply_pair, to_vec_eq]
  refine spec_bind (uniform_piece R K₃ _ hr.2.1 _ _ label_piece rfl) fun sb pb => ?_
  refine spec_bind (dealt_factors_spec dealt2.deref (below_deref g)) fun u hu => ?_
  refine spec_bind (signer_values_spec u.deref v.deref sb.deref (table_deref hu) (table_deref hv) (piece_deref pb))
    fun d2 hd2 => ?_
  refine spec_bind (third_piece_spec d1.deref d2.deref xc.deref (piece_deref g') (piece_deref hd2) (below_deref hc))
    fun sc pcc => ?_
  refine spec_bind ((F₁.job.trans (F₀.job.trans jy)) ▸ (lengths_generate R.sizes hr).spec _ _ _) fun n _ => ?_
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun w₀ hw₀ => ?_
  have w₀l : w₀.val.length = 64 := by simp [hw₀]
  refine spec_bind (pack_spec d2.deref w₀ (piece_deref hd2) (by decide) (by omega)) fun w₁ hw₁ => ?_
  rw [hw₀, with_capacity_val, List.nil_append, to_slice_val, K₃.party, y₂] at hw₁
  have bl := congrArg List.length hw₁
  rw [bytes_length, List.length_append, packPair_length, str64_length] at bl
  step as ⟨stmt, hs, _⟩
  generalize ez : Std.Array.set (Std.Array.set _ roles.dealer _) roles.dealer sc = pieces
  refine spec_bind (prove_spec (own := own) R C (st := st) (by exact ⟨K₃.party, K₃.sid, K₃.keys⟩) hr
    (by exact F₁.job.trans (F₀.job.trans jy)) (p := 2) rfl e u.deref v.deref stmt (negPiece (recOf H st 1).piece)
    (negPiece (dOf o₂ (recOf H st 0).digit (recOf H st 1).piece)) (stmt := .inr (dOf o₂ (recOf H st 0).digit (recOf H st 1).piece))
    (table_sum (by decide) (table_deref hu)) (table_sum (by decide) (table_deref hv))
    (by rw [hs, bytes_drop, hw₁, List.drop_left' (str64_length _), stmt_inr]) fun _ => by exact y₂) ?_
  rintro _ ⟨m, lv, g₃, rfl, pr, md, ml⟩
  have ll := congrArg List.length ml
  have lg := congrArg List.length md
  rw [bytes_length, levelsBytes_length, levelsLength_two] at ll
  rw [bytes_length, chainBytes_length] at lg
  refine spec_bind (extend_spec w₁ m.levels.deref (by rw [deref_val]; omega)) fun w₂ hw₂ => ?_
  refine spec_bind (final_bytes_spec C (p := 0) rfl (by exact c₀)) fun q₀ hq₀ => ?_
  have lq₀ : q₀.val.length = 99 := by rw [← bytes_length, hq₀, finalBytes_length]
  refine spec_bind (extend_spec w₂ q₀.deref (by rw [hw₂]; simp; omega)) fun w₃ hw₃ => ?_
  step as ⟨out, ho⟩
  refine spec_bind (final_bytes_spec C (p := 1) rfl (by exact c₁)) fun q₁ hq₁ => ?_
  have lq₁ : q₁.val.length = 99 := by rw [← bytes_length, hq₁, finalBytes_length]
  refine spec_bind (joined_spec _ q₁.deref (by simp; omega)) fun w₄ hw₄ => (spec_ok _).2 ?_
  have t₁ := take_ok (P := P) h s le_rfl A₀ z₁ len₁ fun _ => .inr (by rw [hd, b₁]; rfl)
  rw [b₀] at t₀ A₀
  rw [b₀, b₁] at t₁
  have A := A₀.keep le_rfl (st.roles 1) (.signer (read64 (P (st.roles 1))) (valsPair d) lv₁)
  have got₁ := keep_got (st := st.keep 2 (st.roles 0) (.dealt o₂ lv₀)) 2 (st.roles 1)
    (.signer (read64 (P (st.roles 1))) (valsPair d) lv₁)
  have got₀ := (keep_got_ne (st := st.keep 2 (st.roles 0) (.dealt o₂ lv₀)) (r := 2) (j := st.roles 1)
    (.signer (read64 (P (st.roles 1))) (valsPair d) lv₁) (.inr (roles_ne (show (0 : Role) ≠ 1 by decide)))).trans (keep_got ..)
  have kf : ∀ a b, ((st.keep 2 (st.roles 0) a).keep 2 (st.roles 1) b).kept = st.kept ∧
    ((st.keep 2 (st.roles 0) a).keep 2 (st.roles 1) b).fresh = st.fresh := fun _ _ => ⟨rfl, rfl⟩
  replace kf := kf (.dealt o₂ lv₀) (.signer (read64 (P (st.roles 1))) (valsPair d) lv₁)
  generalize (st.keep 2 (st.roles 0) _).keep 2 (st.roles 1) _ = st₂ at A got₀ got₁ t₁ kf
  have facts {st₃ : State H} (B : Agree 3 st₂ st₃) : run H own st₃.dealtTwoAtE₂ = some o₂ ∧ run H own st₃.secondFinal₀ = some f₀ ∧
      run H own st₃.secondFinal₁ = some f₁ := by
    have A' := A.trans B (by omega)
    simp only [PState.dealtTwoAtE₂, PState.secondFinal₀, PState.secondFinal₁, run_bind, run_body, A'.roles, B.got 2 (by omega),
      got₀, got₁, Option.bind_some, run_pure, A'.digits, run_digits, A'.final₂, lacker_eq]
    exact ⟨trivial, a₀, a₁⟩
  have aft {st₄ : State H} (B : Agree 3 st₂ st₄) (s₄ : st₄.stage = 4) (kf : st₄.kept = st.kept ∧ st₄.fresh = st.fresh) :
      After H own { y₃ with pieces := pieces } st₄ := by
    have A₄ := A.trans B (by omega)
    obtain ⟨m₁, m₂, m₃⟩ := facts B
    rw [← B.got 2 (by omega)] at got₀ got₁
    refine h.later s le_rfl (by omega) A₄ s₄ kf.1 kf.2 (F.trans (F₃.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (fun r z => ⟨fun k => by simp [heldFrom, e] at k, fun _ => ?_⟩) (fun p z => ⟨fun k => by simp [pieceFrom, e] at k, fun _ => ?_⟩)
      (fun _ n => absurd e n) (fun p z => ⟨fun k => by unfold finalFrom at k; split at k <;> omega, fun _ => ?_⟩)
      (fun _ _ => by omega) (fun _ _ => by omega) fun y => by split at y <;> omega
    · rcases (by decide : ∀ r : Role, r ≠ 0 → r = 1 ∨ r = 2) r z with rfl | rfl
      · exact ⟨_, delta_head (a := 1) (by rw [A₄.role, e]; decide) (by rw [A₄.role, e]; decide) rfl
          (by rw [A₄.roles]; exact got₁), y₁⟩
      · refine ⟨_, ?_, me ▸ y₂⟩
        simp +decide only [Option.mem_def, PState.delta, A₄.role, e, if_true, if_false, run_bind, m₁, Option.bind_some, A₄.held,
          run_held₁]
    · rw [me] at z
      induction p using each_role st <;>
        simp only [← ez, get3 _ l₀, get3 _ l₁, hr.1, hr.2.1, Fin.val_inj, roles_iff, if_true, if_false, one_ne_zero]
      · refine ⟨_, ?_, pcc⟩
        rw [← A₄.roles, piece_third]
        simp +decide only [Option.mem_def, PState.pieceCAt, A₄.role, e, if_false, run_bind, PState.dOneAtE₂, PState.dTwoAtE₂,
          run_body, A₄.roles, got₁, m₁, A₄.digits, A₄.seedPiece, run_digits, run_seedPiece, Option.bind_some, run_pure, lacker_eq]
      · refine ⟨_, ?_, pb⟩
        rw [← A₄.roles, Option.mem_def, run_piece_seed (by decide), recOf, A₄.roles, A₄.keys, A₄.sid]
      · exact absurd rfl z
    · rw [e] at z
      rcases (by decide : ∀ p : Fin 3, p ≠ 2 → p = 0 ∨ p = 1) p z with rfl | rfl
      · refine ⟨⟨_, by simp only [finalAt, A₄.role, e]; exact m₂, c₀⟩, g₀, ?_, h₀⟩
        simp +decide only [Option.mem_def, PState.myDigests, A₄.role, e, if_false, run_bind, run_body, A₄.roles, got₀,
          Option.bind_some, A₄.digestsOf]
        exact d₀
      · refine ⟨⟨_, by simp only [finalAt, A₄.role, e]; exact m₃, c₁⟩, g₁, ?_, h₁⟩
        simp +decide only [Option.mem_def, PState.myDigests, A₄.role, e, if_false, run_bind, run_body, A₄.roles, got₁,
          Option.bind_some, A₄.digestsOf]
        exact d₁
  replace aft := aft ((Agree.refl 3 st₂).stage 4) rfl kf
  generalize eo : Std.Array.set (Std.Array.set _ roles.first _) roles.first w₃ = outs
  obtain ⟨box, b₂, b₃⟩ := sends_ok (st₁ := st₂) aft (F₃.step ▸ step) rfl (by omega) (by omega) (fun _ => le_rfl)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ [(st.roles 0, .digestsFinal g₃ f₁), (st.roles 1, .signerFinal
      (oracle H (.digest (recOf H st 1).held (.held o₂))) (dOf o₂ (recOf H st 0).digit (recOf H st 1).piece) lv f₀)]
    (by simp [A.me, z₀, z₁]) (out := outs) fun j => by
      rw [find_two (roles_ne (by decide))]
      simp only [← eo, get3 _ l₀, get3 _ l₁, hr.1, hr.2.1, Fin.val_inj]
      split_ifs
      · rw [hw₃, hw₂, bytes_append, bytes_append, hw₁, deref_val, deref_val, ml, hq₀, levelsBytes_two, bodyBytes]
      · rw [hw₄, bytes_append, deref_val, deref_val, md, hq₁, bodyBytes]
      · rw [ho]; rfl
  refine post_ok aft ?_ (F.trans (F₃.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by rw [s]) A.me (s ▸ b₃)
  obtain ⟨m₁, m₂, m₃⟩ := facts (Agree.refl 3 st₂)
  simp +decide only [M, PState.round₃, e, if_false, run_bind, ex, t₀, t₁, Option.bind_some, m₁, m₂, m₃, A.digits, A.seedPiece,
    A.held, A.prove]
  simp only [run_digits, run_seedPiece, run_held₁, lacker_eq, pr, b₂, run_pure, Option.bind_some]
theorem acts_three : Acts H 3 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, pc, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 3 := by rw [F.step, h.place.2.1, s]
  have M : st.step noExt expandA (inbox H own st P) = st.round₃ (inbox H own st P) := by simp only [PState.step, s]
  have l₀ := party_lt hr.1
  have l₁ := party_lt hr.2.1
  have l₂ := party_lt hr.2.2
  have body (j) (n : st.role ≠ 2) : bodyAt H st P j = .digests (readChain (P j)) := by
    simp only [bodyAt, s, readBody, if_pos (show st.me ≠ st.roles 2 from mt (role_iff 2).2 n)]; rfl
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  unfold nunatak.keygen.Keygen.answer
  step as ⟨out, ho⟩
  simp only [party_role K hr.1, party_role K hr.2.1, roles_abc, bind_tc_ok, zero_new, zero_get, read3 _ l₀, read3 _ l₁, read3 _ l₂,
    assert3 l₂, borrow3 _ l₂, write3 _ l₂, uncurry_apply_pair]
  rcases role_cases st with e | e | e <;> simp +decide only [e, if_true, if_false] <;> have me := (role_iff _).1 e
  · have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 1] fun j n => by
      induction j using each_role st <;> simp_all [bodyLength, roles_iff]
    have tk := take_ok (P := P) h s le_rfl (Agree.refl 2 st) (me ▸ roles_ne (show (1 : Role) ≠ 0 by decide))
      (by simp [bodyLength, me, roles_iff]) fun _ => .inl (by simp [heldFrom, e])
    rw [body _ (by rw [e]; decide)] at tk
    have A := (Agree.refl 2 st).keep le_rfl (st.roles 1) (.digests (readChain (P (st.roles 1))))
    refine spec_bind (dealt_factors_spec _ (below_deref (w ▸ (h.dealer e s.ge (by omega)).1.eq run_dealtOne))) fun u hu => ?_
    refine spec_bind (negated_piece _ (piece_deref (by
      rw [pc, hr.2.2]
      exact (h.pieces _ (me ▸ roles_ne (by decide)) (by simp [e, s])).eq (run_piece_seed (r := 2) (by decide))))) fun l hl => ?_
    refine spec_bind (verify_first_spec (own := own) R C K hr (F.job.trans job) (p := 1) rfl e u.deref l.deref _
      (table_sum (by decide) (table_deref hu)) (table_length (by decide) (table_deref hl))
      (by rw [← bytes_length, hp.read hr.2.1, hp.length s]; simp [bodyLength, me, roles_iff])) ?_
    rintro ⟨_, y⟩ ⟨rfl, V, ⟨f, a, c⟩, g⟩
    rw [hp.read hr.2.1] at a g
    have m {st₃ : State H} (B : Agree 0 st st₃) (k : st₃.got 2 (st.roles 1) = some (.digests (readChain (P (st.roles 1))))) :
        run H own st₃.dealerFinal₁ = some f := by
      simp only [PState.dealerFinal₁, run_bind, run_body, B.roles, k, Option.bind_some, B.dealtOne, B.seedPiece, B.final₁,
        run_dealtOne, run_seedPiece, lacker_eq]
      exact a
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine send_final R C (p := 1) rfl hr.2.2 (h.verified T s le_rfl (by omega) (A.stage 4) rfl rfl rfl V (.inl e) rfl
      (by rw [e]; decide) ⟨⟨f, ?_, c⟩, _, ?_, g⟩) (F.trans V.fields.1) s (V.fields.1.step ▸ step) le_rfl (by omega) rfl
      (me ▸ roles_ne (by decide)) c ho fun box b => ?_
    · simp only [finalAt, (A.stage 4).role, e]; exact m ((A.stage 4).mono (by omega)) (keep_got (st := st) 2 _ _)
    · exact myDigests_sent (p := 1) ((A.stage 4).role.trans e) (.inl (keep_got (st := st) 2 _ _))
    · simp only [M, PState.round₃, e, if_true, run_bind, ex, tk, Option.bind_some, m (A.mono (by omega)) (keep_got ..), b, run_pure]
  · have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 0] fun j n => by
      induction j using each_role st <;> simp_all [bodyLength, roles_iff]
    have tk := take_ok (P := P) h s le_rfl (Agree.refl 2 st) (me ▸ roles_ne (show (0 : Role) ≠ 1 by decide))
      (by simp [bodyLength, me, roles_iff]) fun n => absurd (by simp) n
    rw [body _ (by rw [e]; decide)] at tk
    have A := (Agree.refl 2 st).keep le_rfl (st.roles 0) (.digests (readChain (P (st.roles 0))))
    obtain ⟨o, -, dg⟩ := h.first e s.ge (by omega)
    refine spec_bind (bits_first_spec _ (below_deref (by
      rw [w, hr.2.2]; exact (dg 0 (by decide)).eq (run_digits 0)))) fun u hu => ?_
    refine spec_bind (negated_dealt _ (below_deref (w ▸ o.eq run_dealtOne))) fun l hl => ?_
    refine spec_bind (verify_first_spec (own := own) R C K hr (F.job.trans job) (p := 0) rfl e u.deref l.deref _
      (table_sum₀ (table_deref hu)) (table_length₀ (table_deref hl))
      (by rw [← bytes_length, hp.read hr.1, hp.length s]; simp [bodyLength, me, roles_iff])) ?_
    rintro ⟨_, y⟩ ⟨rfl, V, ⟨f, a, c⟩, g⟩
    rw [hp.read hr.1] at a g
    have m {st₃ : State H} (B : Agree 0 st st₃) (k : st₃.got 2 (st.roles 0) = some (.digests (readChain (P (st.roles 0))))) :
        run H own st₃.firstFinal₀ = some f := by
      simp only [PState.firstFinal₀, run_bind, run_body, B.roles, k, Option.bind_some, B.dealtOne, B.digits, B.final₁,
        run_dealtOne, run_digits]
      exact a
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine send_final R C (p := 0) rfl hr.2.2 (h.verified T s le_rfl (by omega) (A.stage 4) rfl rfl rfl V (.inr ⟨e, rfl⟩) rfl
      (by rw [e]; decide) ⟨⟨f, ?_, c⟩, _, ?_, g⟩) (F.trans V.fields.1) s (V.fields.1.step ▸ step) le_rfl (by omega) rfl
      (me ▸ roles_ne (by decide)) c ho fun box b => ?_
    · simp only [finalAt, (A.stage 4).role, e]; exact m ((A.stage 4).mono (by omega)) (keep_got (st := st) 2 _ _)
    · exact myDigests_sent (p := 0) ((A.stage 4).role.trans e) (.inl (keep_got (st := st) 2 _ _))
    · simp +decide only [M, PState.round₃, e, if_true, if_false, run_bind, ex, tk, Option.bind_some,
        m (A.mono (by omega)) (keep_got ..), b, run_pure]
  · refine spec_bind (second_signer_spec R C h s hp T job hr e) ?_
    rintro ⟨r, y⟩ g
    cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok, spec_ok] <;> exact g

end Refine.Nunatak.Keygen

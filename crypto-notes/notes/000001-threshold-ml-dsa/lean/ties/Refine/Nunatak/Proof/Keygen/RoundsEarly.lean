import Refine.Nunatak.Proof.Keygen.RoundsOpen
import Refine.Nunatak.Proof.Keygen.Kem
/-! # Round 2: the dealing and E₁'s proof -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {x x' : nunatak.keygen.Keygen} {P : Party → Bytes}
  {roles : nunatak.Roles}
attribute [local irreducible] packQ record oracle dealtTwo dOf levelsBytes chainBytes finalBytes str64
theorem lacker_eq (st : State H) : st.lacker 0 = st.roles 2 ∧ st.lacker 1 = st.roles 1 ∧ st.lacker 2 = st.roles 0 :=
  ⟨rfl, rfl, rfl⟩
theorem roles_abc (r : nunatak.Roles) : r.a = ok r.second ∧ r.b = ok r.first ∧ r.c = ok r.dealer := ⟨rfl, rfl, rfl⟩
variable (H) in
/-- The record of the pair key that the party in role r lacks. -/
abbrev recOf (st : State H) (r : Role) : KRec field := record H (st.keys (st.roles r)) st.sid
theorem run_digits (K : Piece) : run H own (st.digits K) = some (record H (st.keys (st.lacker K)) st.sid).digit := rfl
theorem run_dealtOne : run H own st.dealtOne = some (recOf H st 2).dealt := rfl
theorem run_seedPiece (K : Piece) : run H own (st.seedPiece K) = some (record H (st.keys (st.lacker K)) st.sid).piece := rfl
theorem run_held₀ (o) : run H own (st.held 0 o) = some (oracle H (.digest (recOf H st 2).held (.held o))) := rfl
theorem run_held₁ (o) : run H own (st.held 1 o) = some (oracle H (.digest (recOf H st 1).held (.held o))) := rfl
theorem run_dealtTwoAtD : run H own st.dealtTwoAtD =
    some (dealtTwo (recOf H st 2).digit (recOf H st 1).digit (recOf H st 2).dealt) := rfl
theorem run_dOneAtE₁ : run H own st.dOneAtE₁ = some (dOf (recOf H st 2).dealt (recOf H st 0).digit (recOf H st 2).piece) := rfl
theorem run_piece_seed {r : Role} (n : r ≠ 0) : run H own (st.piece (st.roles r)) = some (recOf H st r).piece := by
  unfold PState.piece PState.letter
  rw [Equiv.symm_apply_apply, if_neg (by revert r; decide), run_seedPiece]
  fin_cases r <;> first | rfl | exact absurd rfl n
theorem piece_third : st.piece (st.roles 0) = st.pieceCAt := by
  unfold PState.piece PState.letter
  rw [Equiv.symm_apply_apply]; rfl
theorem table_sum₀ {l f} (h : Table l 33792 f) : Table l (16 * (shape 0).sum) f := by rwa [shape_sum, if_pos rfl]
theorem table_sum {l f} {p : Fin 3} (n : p ≠ 0) (h : Table l 11264 f) : Table l (16 * (shape p).sum) f := by
  rwa [shape_sum, if_neg n]
theorem table_length₀ {l f} (h : Table l 11264 f) : Table l (16 * (shape 0).length) f := by rwa [shape_length, if_pos rfl]
theorem table_length {l f} {p : Fin 3} (n : p ≠ 0) (h : Table l 2816 f) : Table l (16 * (shape p).length) f := by
  rwa [shape_length, if_neg n]
theorem label_dealt : bytes (Array.make 20#usize [110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8, 101#u8,
    121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 100#u8, 101#u8, 97#u8, 108#u8, 116#u8]).to_slice.val = label "dealt" := by decide
theorem label_piece : bytes (Array.make 20#usize [110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8, 101#u8,
    121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 105#u8, 101#u8, 99#u8, 101#u8]).to_slice.val = label "piece" := by decide
theorem below_deref {m n} {v : alloc.vec.Vec U32} {y : Fin n → ZMod m} (h : Below m v.val y) : Below m v.deref.val y := by
  rwa [deref_val]
theorem piece_deref {v : alloc.vec.Vec U32} {y} (h : IsPiece v.val y) : IsPiece v.deref.val y := by rwa [deref_val]
theorem table_deref {v : alloc.vec.Vec U32} {n f} (h : Table v.val n f) : Table v.deref.val n f := by rwa [deref_val]
theorem stmt_inl (o) : stmtBytes (.inl o) = packQ o := rfl
theorem stmt_inr (d) : stmtBytes (.inr d) = packQ (pairVals d) := rfl
/-- The messages to two parties. -/
theorem find_two {a b : Party} (ne : a ≠ b) (u v : Body field) (j : Party) :
    ([(a, u), (b, v)].find? (·.1 = j)).elim [] (fun m : Party × Body field => bodyBytes m.2) =
      if j = b then bodyBytes v else if j = a then bodyBytes u else [] := by
  by_cases x : a = j <;> by_cases y : b = j <;> simp_all [List.find?_cons, eq_comm]
theorem find_one (a : Party) (u : Body field) (j : Party) :
    ([(a, u)].find? (·.1 = j)).elim [] (fun m : Party × Body field => bodyBytes m.2) = if j = a then bodyBytes u else [] := by
  by_cases x : a = j <;> simp_all [List.find?_cons, eq_comm]
/-- The relation after round 2. -/
theorem after_two (K : Keyed H x st) (job : x.job = .Generate roles) (hr : IsRoles roles st.roles) (step : x.step.val = 2)
    (s : st.stage = 3) (kept : st.kept = none) (seeds : bytes x.own.val = own ∧ bytes x.nonce.val = str32 st.fresh)
    (zero : st.keys st.me = 0)
    (held : ∀ r ≠ 0, heldFrom st r ≤ 3 → Is H own (st.delta r) fun δ => bytes (x.held.val[(st.roles r).val]!).val = str64 δ)
    (pieces : ∀ p ≠ st.me, pieceFrom st p ≤ 3 → Is H own (st.piece p) (IsPiece (x.pieces.val[p.val]!).val))
    (dealer : st.role = 0 → Is H own st.dealtOne (Below q x.work.dealt1.val) ∧ Is H own st.dealtTwoAtD (Below q x.work.dealt2.val))
    (first : st.role = 1 → Is H own st.dealtOne (Below q x.work.dealt1.val) ∧ Is H own st.dOneAtE₁ (IsPiece x.work.d1.val) ∧
      ∀ K : Piece, K ≠ 1 → Is H own (st.digits K) (Below 3 (x.work.digits.val[(st.lacker K).val]!).val)) : After H own x st :=
  fun k hk => ⟨⟨roles, job, hr⟩, ⟨K.party, by simp only; omega, by omega, kept⟩, seeds, fun _ y => by omega, fun y => by omega,
    fun y => by omega, by rw [← str32_zero, ← zero]; exact K.keys _, fun _ => ⟨K.sid, K.keys⟩, fun r z t => held r z (s ▸ t),
    fun p z t => pieces p z (s ▸ t), fun a _ _ => dealer a, fun a _ _ => first a, fun p _ t => by split at t <;> omega,
    fun _ y => by omega, fun _ y => by omega, fun y => by split at y <;> omega⟩
variable (H) in
/-- What start gives. -/
def Started (own : Bytes) (x : nunatak.keygen.Keygen) (st : State H)
    (r : core.result.Result (Std.Array (alloc.vec.Vec U8) 3#usize) Abort) (x' : nunatak.keygen.Keygen) : Prop :=
  ∃ out box, r = .Ok out ∧ run H own (dealing st) = some (box, st) ∧ x'.step = x.step ∧ After H own x' st ∧ Outs H st 2 out box ∧
    Heading H x' st 2 box

variable [nunatak.Ext] (R : Runs H) (C : Checked) (K : Keyed H x st) (job : x.job = .Generate roles) (hr : IsRoles roles st.roles)
  (step : x.step.val = 2) (s : st.stage = 3) (kept : st.kept = none)
  (seeds : bytes x.own.val = own ∧ bytes x.nonce.val = str32 st.fresh) (zero : st.keys st.me = 0)
include R C K job hr step s kept seeds zero
theorem deal_spec (e : st.role = 0) : nunatak.keygen.Keygen.deal x roles ⦃ r x' => Started H own x st r x' ⦄ := by
  have l₁ := party_lt hr.2.1
  have l₂ := party_lt hr.2.2
  have n₁₂ : (st.roles 1).val ≠ (st.roles 2).val := Fin.val_ne_of_ne (roles_ne (by decide))
  have big := usize_big
  unfold nunatak.keygen.Keygen.deal
  simp only [roles_abc, bind_tc_ok, zero_new, zero_get, Std.lift, dealt_len, coeffs_len, write3 _ l₁, write3 _ l₂, assert3 l₁,
    assert3 l₂, borrow3 _ l₁, borrow3 _ l₂, uncurry_apply_pair, to_vec_eq]
  refine spec_bind (digits_spec R K _ hr.2.2) fun xa ha => ?_
  refine spec_bind (digits_spec R K _ hr.2.1) fun xb hb => ?_
  refine spec_bind (uniform_dealt R K _ hr.2.2 _ _ label_dealt rfl) fun o₁ h₁ => ?_
  refine spec_bind (dealt_spec xa.deref xb.deref o₁.deref (below_deref ha) (below_deref hb) (below_deref h₁)) fun o₂ h₂ => ?_
  refine spec_bind (held_digest_spec R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.2 o₁.deref (below_deref h₁)) fun δ₁ g₁ => ?_
  refine spec_bind (held_digest_spec R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.1 o₂.deref (below_deref h₂)) fun δ₂ g₂ => ?_
  refine spec_bind (uniform_piece R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.2 _ _ label_piece rfl) fun sa pa => ?_
  refine spec_bind (uniform_piece R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.1 _ _ label_piece rfl) fun sb pb => ?_
  refine spec_bind (bits_first_spec xa.deref (below_deref ha)) fun u hu => ?_
  refine spec_bind (bits_second_spec xb.deref (below_deref hb)) fun v hv => ?_
  refine spec_bind (job ▸ (lengths_generate R.sizes hr).spec _ _ _) fun n _ => ?_
  refine spec_bind (pack_spec o₂.deref _ (below_deref h₂) (by decide) (by simp; omega)) fun b hb' => ?_
  replace hb' : bytes b.val = packQ _ := hb'.trans (List.nil_append _)
  refine spec_bind (prove_spec (own := own) R C (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) hr (by exact job)
    (p := 0) rfl e u.deref v.deref b.deref
    (negDealt (recOf H st 2).dealt) (negDealt (dealtTwo (recOf H st 2).digit (recOf H st 1).digit (recOf H st 2).dealt))
    (δ := 0) (stmt := .inl (dealtTwo (recOf H st 2).digit (recOf H st 1).digit (recOf H st 2).dealt))
    (table_sum₀ (table_deref hu)) (table_sum₀ (table_deref hv)) (by rw [deref_val, hb', stmt_inl])
    fun n => absurd rfl n) ?_
  rintro _ ⟨m, lv, g, rfl, pr, md, ml⟩
  have bl := congrArg List.length hb'
  have ll := congrArg List.length ml
  rw [bytes_length, packDealt_length] at bl
  rw [bytes_length, levelsBytes_length, levelsLength_zero] at ll
  refine spec_bind (extend_spec b m.levels.deref (by rw [deref_val]; omega)) fun b₂ hb₂ => ?_
  step as ⟨out, ho⟩
  have aft : After H own { x with
      held := (x.held.set roles.first δ₁).set roles.second δ₂,
      pieces := (((x.pieces.set roles.second x.pieces.val[roles.second.val]!).set roles.second sa).set roles.first
        ((x.pieces.set roles.second x.pieces.val[roles.second.val]!).set roles.second sa).val[roles.first.val]!).set roles.first sb,
      work := { x.work with dealt1 := o₁, dealt2 := o₂ } } st := by
    refine after_two ⟨K.party, K.sid, K.keys⟩ job hr step s kept seeds zero (fun r z _ => ?_) (fun p z _ => ?_)
      (fun _ => ⟨⟨_, run_dealtOne, h₁⟩, _, run_dealtTwoAtD, h₂⟩) fun y => absurd (e.symm.trans y) (by decide)
    · simp only [get3 _ l₁, get3 _ l₂, hr.2.1, hr.2.2, PState.delta, e, true_or, if_true]
      rcases (by decide : ∀ r : Role, r ≠ 0 → r = 1 ∨ r = 2) r z with rfl | rfl
      · simp only [n₁₂, if_true, if_false]; exact ⟨_, rfl, g₁⟩
      · simp +decide only [if_true, if_false]; exact ⟨_, rfl, g₂⟩
    · rw [(role_iff 0).1 e] at z
      induction p using each_role st <;> simp only [get3 _ l₁, get3 _ l₂, hr.2.1, hr.2.2, n₁₂.symm, if_true, if_false]
      exacts [absurd rfl z, ⟨_, run_piece_seed (by decide), pb⟩, ⟨_, run_piece_seed (by decide), pa⟩]
  obtain ⟨box, b₁, b₃⟩ := sends_ok (st₁ := st) aft step s le_rfl (by omega) (fun y => absurd (e.symm.trans y) (by decide))
    (Agree.refl _ _) [(st.roles 1, .digests g), (st.roles 2, .dealt _ lv)] (by simp [(role_iff 0).1 e, roles_iff])
    (out := (((out.set roles.first out.val[roles.first.val]!).set roles.first ⟨m.digests.deref⟩).set roles.second
      ((out.set roles.first out.val[roles.first.val]!).set roles.first ⟨m.digests.deref⟩).val[roles.second.val]!).set roles.second b₂)
    fun j => by
      rw [find_two (roles_ne (by decide))]
      simp only [get3 _ l₁, get3 _ l₂, hr.2.1, hr.2.2, Fin.val_inj]
      split_ifs
      · rw [hb₂, bytes_append, hb', deref_val, ml, bodyBytes]
      · rw [vec_mk_val, deref_val, md, bodyBytes]
      · rw [ho]; rfl
  refine ⟨_, box, rfl, ?_, rfl, aft, b₃⟩
  simp only [dealing, e, if_true, run_bind, run_digits, run_dealtOne, Option.bind_some, lacker_eq, pr, b₁, run_pure]
theorem first_signer_spec (e : st.role = 1) : nunatak.keygen.Keygen.first_signer x roles ⦃ r x' => Started H own x st r x' ⦄ := by
  have l₀ := party_lt hr.1
  have l₂ := party_lt hr.2.2
  have lm := party_lt K.party
  have me := (role_iff 1).1 e
  have n₀₂ : (st.roles 2).val ≠ (st.roles 0).val := Fin.val_ne_of_ne (roles_ne (by decide))
  have big := usize_big
  unfold nunatak.keygen.Keygen.first_signer
  simp only [roles_abc, bind_tc_ok, zero_new, zero_get, Std.lift, dealt_len, coeffs_len, write3 _ l₀, write3 _ l₂, assert3 l₀,
    assert3 l₂, borrow3 _ l₀, borrow3 _ l₂, uncurry_apply_pair, to_vec_eq, write3 _ lm, read3 _ lm, read3 _ l₀, read3 _ l₂,
    get3 _ l₀, get3 _ l₂, get3 _ lm, if_true, held_len]
  refine spec_bind (digits_spec R K _ hr.2.2) fun xa ha => ?_
  refine spec_bind (digits_spec R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.1) fun xc hc => ?_
  refine spec_bind (uniform_dealt R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.2 _ _ label_dealt rfl) fun o₁ h₁ => ?_
  refine spec_bind (held_digest_spec R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.2 o₁.deref (below_deref h₁)) fun δ₁ g₁ => ?_
  refine spec_bind (uniform_piece R (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) _ hr.2.2 _ _ label_piece rfl) fun sa pa => ?_
  refine spec_bind (dealt_factors_spec o₁.deref (below_deref h₁)) fun u hu => ?_
  refine spec_bind (digit_factors_spec xc.deref (below_deref hc)) fun v hv => ?_
  refine spec_bind (signer_values_spec u.deref v.deref sa.deref (table_deref hu) (table_deref hv) (piece_deref pa))
    fun d hd => ?_
  refine spec_bind (job ▸ (lengths_generate R.sizes hr).spec _ _ _) fun n _ => ?_
  refine spec_bind (extend_spec _ δ₁.to_slice (by simp; omega)) fun b₀ hb₀ => ?_
  have b₀l : b₀.val.length = 64 := by simp [hb₀]
  refine spec_bind (pack_spec d.deref b₀ (piece_deref hd) (by decide) (by omega)) fun b hb => ?_
  rw [hb₀, with_capacity_val, List.nil_append, to_slice_val, g₁] at hb
  have bl := congrArg List.length hb
  rw [bytes_length, List.length_append, packPair_length, str64_length] at bl
  step as ⟨stmt, hs, _⟩
  refine spec_bind (prove_spec (own := own) R C (st := st) (by exact ⟨K.party, K.sid, K.keys⟩) hr (by exact job)
    (p := 1) rfl e u.deref v.deref stmt
    (negPiece (recOf H st 2).piece) (negPiece (dOf (recOf H st 2).dealt (recOf H st 0).digit (recOf H st 2).piece))
    (stmt := .inr (dOf (recOf H st 2).dealt (recOf H st 0).digit (recOf H st 2).piece))
    (table_sum (by decide) (table_deref hu)) (table_sum (by decide) (table_deref hv))
    (by rw [hs, bytes_drop, hb, List.drop_left' (str64_length _), stmt_inr])
    fun _ => by simp only [get3 _ lm, K.party, if_true]; exact g₁) ?_
  rintro _ ⟨m, lv, g, rfl, pr, md, ml⟩
  have ll := congrArg List.length ml
  rw [bytes_length, levelsBytes_length, levelsLength_one] at ll
  refine spec_bind (extend_spec b m.levels.deref (by rw [deref_val]; omega)) fun b₂ hb₂ => ?_
  step as ⟨out, ho⟩
  have aft : After H own { x with
      held := x.held.set x.party δ₁,
      pieces := (x.pieces.set roles.second x.pieces.val[roles.second.val]!).set roles.second sa,
      work := { x.work with
        digits := (((x.work.digits.set roles.second x.work.digits.val[roles.second.val]!).set roles.second xa).set roles.dealer
          (if roles.dealer.val = roles.second.val then xa else if roles.dealer.val = roles.second.val then
            x.work.digits.val[roles.second.val]! else x.work.digits.val[roles.dealer.val]!)).set roles.dealer xc,
        dealt1 := o₁, d1 := d } } st := by
    refine after_two ⟨K.party, K.sid, K.keys⟩ job hr step s kept seeds zero (fun r z t => ?_) (fun p z t => ?_)
      (fun y => absurd (e.symm.trans y) (by decide)) fun _ => ⟨⟨_, run_dealtOne, h₁⟩, ⟨_, run_dOneAtE₁, hd⟩, fun k z => ?_⟩
    · rcases (by decide : ∀ r : Role, r ≠ 0 → r = 1 ∨ r = 2) r z with rfl | rfl
      · simp only [get3 _ lm, K.party, me, PState.delta, e, or_true, if_true]; exact ⟨_, rfl, g₁⟩
      · simp [heldFrom, e] at t
    · rw [me] at z
      induction p using each_role st
      · simp [pieceFrom, e] at t
      · exact absurd rfl z
      · simp only [get3 _ l₂, hr.2.2, if_true]; exact ⟨_, run_piece_seed (by decide), pa⟩
    · rcases (by decide : ∀ r : Piece, r ≠ 1 → r = 0 ∨ r = 2) k z with rfl | rfl <;>
        simp only [lacker_eq, get3 _ l₀, get3 _ l₂, hr.1, hr.2.2, n₀₂, if_true, if_false]
      exacts [⟨_, rfl, ha⟩, ⟨_, rfl, hc⟩]
  obtain ⟨box, b₁, b₃⟩ := sends_ok (st₁ := st) aft step s le_rfl (by omega) (fun y => absurd (e.symm.trans y) (by decide))
    (Agree.refl _ _) [(st.roles 0, .digests g), (st.roles 2, .signer _ _ lv)] (by simp [me, roles_iff])
    (out := (((out.set roles.dealer out.val[roles.dealer.val]!).set roles.dealer ⟨m.digests.deref⟩).set roles.second
      (if roles.second.val = roles.dealer.val then ⟨m.digests.deref⟩ else if roles.second.val = roles.dealer.val then
        out.val[roles.dealer.val]! else out.val[roles.second.val]!)).set roles.second b₂)
    fun j => by
      rw [find_two (roles_ne (by decide))]
      simp only [get3 _ l₀, get3 _ l₂, hr.1, hr.2.2, Fin.val_inj]
      split_ifs
      · rw [hb₂, bytes_append, hb, deref_val, ml, bodyBytes]
      · rw [vec_mk_val, deref_val, md, bodyBytes]
      · rw [ho]; rfl
  refine ⟨_, box, rfl, ?_, rfl, aft, b₃⟩
  simp +decide only [dealing, e, if_true, if_false, run_bind, run_digits, run_dealtOne, run_seedPiece, run_held₀, Option.bind_some,
    lacker_eq, pr, b₁, run_pure]
omit K job hr step s kept seeds zero in
theorem acts_two : Acts H 2 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, -⟩ := T.fields
  have step : x'.step.val = 2 := by rw [F.step, h.place.2.1, s]
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  refine spec_bind (decapsulate_keyed R h s hp T) ?_
  rintro ⟨_, x₁⟩ ⟨rfl, e, K⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have j₁ : x₁.job = .Generate roles := by rw [e]; exact F.job.trans job
  have s₁ : x₁.step = x'.step := by rw [e]
  have seeds : bytes x₁.own.val = own ∧ bytes x₁.nonce.val = str32 (keyedState own st P).fresh := by
    rw [e]; exact F.own ▸ F.nonce ▸ h.seeds
  have zero : (keyedState own st P).keys (keyedState own st P).me = 0 := if_pos rfl
  refine spec_mono (P₀ := fun y => Started H own x₁ (keyedState own st P) y.1 y.2) ?_ ?_
  · unfold nunatak.keygen.Keygen.start
    simp only [party_role K hr.1, party_role K hr.2.1]
    split_ifs with a b
    · exact deal_spec R C K j₁ hr (s₁ ▸ step) rfl h.place.2.2.2 seeds zero a
    · exact first_signer_spec R C K j₁ hr (s₁ ▸ step) rfl h.place.2.2.2 seeds zero b
    · have two := ((role_cases _).resolve_left a).resolve_left b
      step as ⟨out, ho⟩
      exact ⟨out, _, rfl, by simp only [dealing, a, b, if_false, run_pure], rfl, after_two K j₁ hr (s₁ ▸ step) rfl h.place.2.2.2
        seeds zero (fun r _ t => by simp [heldFrom, two] at t) (fun p _ t => by simp [pieceFrom, two] at t)
        (fun y => absurd y a) fun y => absurd y b, sends_none le_rfl ho⟩
  · rintro ⟨_, x₂⟩ ⟨out, box, rfl, m, s₂, aft, o⟩
    have M : run H own (st.step noExt expandA (inbox H own st P)) = some (box, keyedState own st P) := by
      simp only [PState.step, s]; rw [run_round₂ h.early s, m]
    show Post H own x st P _ _
    unfold Post; rw [M]
    exact ⟨out, rfl, s₂.trans (s₁.trans F.step), by rw [s]; rfl, rfl, aft, s ▸ o⟩

end Refine.Nunatak.Keygen

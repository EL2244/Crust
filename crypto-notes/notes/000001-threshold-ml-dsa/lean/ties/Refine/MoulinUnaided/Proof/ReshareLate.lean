import Refine.MoulinUnaided.Proof.ReshareRun
/-! # src/reshare.rs: the late seed, the conversion and the handover -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : reshare.Reshare E} {ch : Chan} {st : Making ε ω}
  {old : Com} {G : Group} {sh : Auth} {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}
variable (w : Wide) (a : On σ pl s ch st old G sh) (seed : bytes s.prep.next_seed.val = st.prep.seed)
omit X in
theorem echoes : reshare.SEED_CHECK.val = [.SeedCommit, .SeedOpen] ∧ reshare.SUMS_CHECK.val = [.ConvertCommit, .ConvertOpen] := by
  simp [reshare.SEED_CHECK, reshare.SUMS_CHECK]
include w a
theorem move_reveal {o n} {x : Fin n → Fp} (ho : s.claim = some o) (hx : mac.Opening.shares o ⦃ v => Below P v.val x ⦄) (few : n ≤ 2 ^ 20)
    {v : alloc.vec.Vec wire.Field} {more ph} (hv : FieldsAre v.val ch.parties (toAll n :: more)) (quiet : ∀ f ∈ more, Sized ch f []) :
    reshare.Reshare.reveal I s ph v ⦃ r => ∃ Rd, r = (.Ok Rd, { s with phase := ph }) ∧
      RoundIs Rd ch (Making.reveal calls ch (toAll n :: more) (List.ofFn x)) ⦄ := by
  unfold reshare.Reshare.reveal
  simp only [ho]
  refine spec_bind hx fun u hu => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair, secret_deref]
  refine spec_bind (pad_reveal_spec w a.chan (Holding.of hu) (by rw [List.length_ofFn]; omega)) fun z hz =>
    spec_bind (write_padded w hz (by rwa [List.length_ofFn])).1 fun t ht => spec_bind (first_round w (x := [bytes t.val]) hv rfl (by simp)
      fun _ => ?_) fun Rd hR => (spec_ok _).2 ⟨Rd, by rw [← ho], by rw [Making.reveal, ← ht]; exact hR⟩
  rw [withFirst_data (k := more.length) (by simp; omega), ht]
  refine .cons (by simpa using sized_all a.seated.old.1 calls "reveal" [ch.dg] (List.ofFn x)) ?_
  rw [List.append_eq, List.nil_append, ← List.map_const', List.forall₂_map_right_iff, List.forall₂_same]; exact quiet
theorem all_values {n more} (hl : Heard ch (toAll n :: more) L l) (hn : n ≤ 2 ^ 24) :
    channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar L 0#usize ⦃ v =>
      Holding v.val (l.values P 0) ∧ v.val.length = n ⦄ :=
  spec_mono (values_of w hl (i := 0#usize) rfl (fun _ => .inl a.seated.old.1) hn) fun _ h => ⟨h.1, h.1.length.trans h.2⟩
include seed
theorem move_seed {x} {v : alloc.vec.Vec U64} {f : alloc.vec.Vec wire.Field} (rows : ∃ c ∈ s.conversion, ConversionIs c (roleOf ch).2 x.1)
    (claim : ∃ o ∈ s.claim, SeedOpens (roleOf ch).2 x o) (kept : ∃ y ∈ s.loaded, KeptIs y (roleOf ch).2 x.1.1 x.1.2.1)
    (hv : Holding v.val (l.values P 0) ∧ v.val.length = 7196) (hf : FieldsAre f.val ch.parties [toAll 12]) (ph : st.phase = .convert x) :
    reshare.Reshare.reveal I { s with sums := v } .Seed f ⦃ y => Moved B R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨o, e, ho⟩ := claim
  unfold Making.next
  simp only [ph, a.gen]
  refine spec_mono (move_reveal w (s := { s with sums := v }) { a with } e (n := 12)
    (shown _ _ _ o _ _ _ _ _ ho (by have := usize_big; omega)).1 (by norm_num) hf (by simp)) ?_
  rintro _ ⟨Rd, rfl, hR⟩
  refine ⟨?_, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, seed, rfl, rows, sums_of hv.1 hv.2, ⟨o, e, ho⟩, kept, rfl⟩⟩, rfl⟩
  simpa [KeyingShare.seed, Field.of] using hR
theorem move_check_seed {x u} (rows : ∃ c ∈ s.conversion, ConversionIs c (roleOf ch).2 x.1) (sums : SumsAre s.sums.val u)
    (claim : ∃ o ∈ s.claim, SeedOpens (roleOf ch).2 x o) (kept : ∃ y ∈ s.loaded, KeptIs y (roleOf ch).2 x.1.1 x.1.2.1)
    (ph : st.phase = .seed x u) (hl : Heard ch [toAll 12] L l) : reshare.Reshare.check_seed I s L ⦃ o => Ends (fun Rd z => ∃ y, z.1 = .round y ∧
      ChannelIs o.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧ RoundIs Rd z.2.1 y ∧ ReshareIs pl B R o.2 z.2.1 z.2.2 y.fields) o.1
      (st.step calls expand K En R ch l) ⦄ := by
  have big := usize_big
  obtain ⟨o, e, ho⟩ := claim
  obtain ⟨y, e', hy⟩ := kept
  unfold reshare.Reshare.check_seed Making.step
  simp only [ph, a.gen, Making.mine]
  refine spec_bind (all_values w a hl (by norm_num)) fun v ⟨hv, lv⟩ => ?_
  have sd := below_chunk hv lv
  simp only [show s.loaded = some y from e', show s.claim = some o from e, asks, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (loads.2.2 _ _ _ _ _ u.D hy (by rw [deref_val]; exact (sums_parts sums).2.1)) fun key hkey => ?_
  refine spec_bind (weighs _ _ _ (show Below P v.deref.val _ by rw [deref_val]; exact sd)) fun g hg => ?_
  rw [a.chan.sid] at hg
  refine spec_bind (bind_weights_spec w a.chan hg) fun c hc => ?_
  unfold reshare.Reshare.commit
  refine spec_bind (check_commit w (a := "seed-commit") (b := "seed-open") echoes.1 rfl rfl (fun _ => ⟨nofun, nofun⟩) hc a.coins
    (first := (roleOf ch).2) (δ := [_, _]) fun _ => .cons ((shown _ _ _ o _ _ _ _ _ ho (by omega)).2.1 v _ sd)
      (.cons (shown _ _ _ key _ _ _ _ _ hkey (by omega)).2.2 .nil)) fun r hr => ?_
  generalize hδ : List.sum (_ : List F) = δ at hr
  obtain rfl : δ = x.1.seedCheck false (chunk 12 (l.values P 0) 0) u.D := hδ.symm.trans (by simp [KeyingShare.seedCheck, bare])
  rcases hr.split with ⟨z, rfl, e1⟩ | ⟨⟨m, Rd⟩, ⟨k, R'⟩, rfl, e1, h1, h2, -, h4⟩ <;>
    simp only [e1, asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨_, rfl, hc, rfl, h2, old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, seed, rfl, rows, sums, hg, h1, h4⟩⟩
theorem move_reveal_sums {x u sd c l₀} (rows : ∃ c ∈ s.conversion, ConversionIs c (roleOf ch).2 x.1) (sums : SumsAre s.sums.val u)
    (hw : WeightsAre s.weights (weightsOf calls ch.sid sd)) (hc : CheckIs ch s.check c (some l₀)) (ph : st.phase = .seedOpen x u sd c l₀)
    (hl : Heard ch [echo c.title [.bytes 64] .signers .signers] L l) :
    reshare.Reshare.reveal_sums I s L ⦃ y => Moved B R s ch y (st.next calls expand K En ch l) ⦄ := by
  have big := usize_big
  obtain ⟨y, e, hy⟩ := rows
  obtain ⟨len, -, base, wide⟩ := sums_parts sums
  have hB : convert.BASE.val = 1280 := by simp [convert.BASE]
  unfold reshare.Reshare.reveal_sums Making.next
  simp only [ph, Making.gen, show st.old.isNone = false from a.gen, Bool.false_eq_true, if_false]
  refine spec_bind (check_settle w a.chan (fun _ => a.seated.old.2.1) hc hl) fun ⟨o, m⟩ ho => ?_
  rcases ho.split with ⟨z, e1, e2⟩ | ⟨_, _, e1, e2, -⟩ <;> obtain rfl : o = _ := e1 <;>
    simp only [e2, show s.conversion = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  refine spec_bind key_macs fun i hi => ?_
  step as ⟨t, ht, _⟩
  step as ⟨t1, ht1, _⟩
  refine spec_bind ((converts.2.2.1 t t1 u.D u.a u.db (by rw [ht, hi]; exact wide) (by rw [ht1, hB]; exact base)).2 _ _ _ _ _ hy hw) fun o ho => ?_
  refine spec_bind (fixed_fields w a.chan.fine).2.2.2.1 fun v hv => ?_
  refine spec_mono (move_reveal w (s := { s with conversion := none, claim := some o, check := m }) { a with } rfl (n := 21)
    (shown _ _ _ o _ _ _ _ _ ho (by omega)).1 (by norm_num) hv (by simp [Sized, echo, Field.entryOf, Wire.len])) ?_
  rintro _ ⟨Rd, rfl, hR⟩
  refine ⟨?_, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, seed, rfl, sums, hw, ⟨o, rfl, ho⟩, rfl⟩⟩, rfl⟩
  simpa [KeyingShare.opened, Field.of, roleOf] using hR
theorem move_check_sums {x u sd} (sums : SumsAre s.sums.val u) (hw : WeightsAre s.weights (weightsOf calls ch.sid sd))
    (claim : ∃ o ∈ s.claim, SumsOpen (roleOf ch).2 x (weightsOf calls ch.sid sd) u o) (ph : st.phase = .claims x u sd)
    (hl : Heard ch [toAll 21, echo "weights" [] .signers .new] L l) :
    reshare.Reshare.check_sums I s L ⦃ y => Moved B R s ch y (st.next calls expand K En ch l) ⦄ := by
  have big := usize_big
  obtain ⟨o, e, ho⟩ := claim
  unfold reshare.Reshare.check_sums Making.next
  simp only [ph, a.gen, Bool.false_eq_true, if_false, Making.opened, Making.mine]
  refine spec_bind (all_values w a hl (by norm_num)) fun v ⟨hv, lv⟩ => ?_
  have xi := below_chunk hv lv
  simp only [show s.claim = some o from e, asks, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun v1 hv1 => ?_
  unfold reshare.Reshare.commit
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (check_commit w (a := "convert-commit") (b := "convert-open") echoes.2 rfl rfl (fun _ => ⟨nofun, nofun⟩) a.chan a.coins
    (first := (roleOf ch).2) (δ := [_]) fun _ => .cons ((shown _ _ _ o _ _ _ _ _ ho (by omega)).2.1 v1 (chunk 21 (l.values P 0) 0)
      (by rw [hv1, deref_val]; exact xi)) .nil) fun r hr => ?_
  simp only [List.sum_cons, List.sum_nil, Equiv.refl_apply, Code.group_shift] at hr
  rcases hr.split with ⟨z, rfl, e1⟩ | ⟨⟨m, Rd⟩, ⟨k, R'⟩, rfl, e1, h1, h2, -, h4⟩ <;>
    replace e1 : Checking.start calls ch "convert-commit" "convert-open" (if ch.party then some (st.coins, x.1.openedCheck false
      (weightsOf calls ch.sid sd) (expand sd.rho) (chunk 21 (l.values P 0) 0 - shift (weightsOf calls ch.sid sd) u.D u.db) 0 0) else none) = _ := e1 <;>
    simp only [e1, asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind] <;>
    refine spec_bind (erase_spec a.coins _) fun c hc => (spec_ok _).2 ?_
  · rfl
  · exact ⟨h2, ⟨old, G, sh, a.was, a.pre a.layout hc ⟨a.group, a.task, seed, rfl, sums, hw, xi, h1, h4⟩⟩, rfl⟩
theorem move_hand_over {x u sd y c l₀} (sums : SumsAre s.sums.val u) (hw : WeightsAre s.weights (weightsOf calls ch.sid sd))
    (xi : Below P s.tested.val (chunk 21 (y.values P 0) 0)) (hc : CheckIs ch s.check c (some l₀))
    (hl : Heard ch [echo c.title [.bytes 64] .signers .signers, listedQ .new] L l) :
    reshare.Reshare.hand_over I s L ⦃ o => Ends (fun N z => ∃ Rd, N = (if ch.party then .Last Rd else .Round Rd) ∧
      z = (if ch.party then .last ⟨[handed], [st.prep.seed]⟩ else .round ⟨[handed], [st.prep.seed]⟩, ch, { st with phase := .handed }) ∧
      RoundIs Rd ch ⟨[handed], [st.prep.seed]⟩ ∧ o.2.channel = s.channel ∧
      (¬ ch.party → ReshareIs pl B R o.2 ch { st with phase := .handed } [handed])) o.1 (st.close calls expand ch l x u sd y c l₀) ⦄ := by
  unfold reshare.Reshare.hand_over Making.close
  simp only [a.gen, Bool.false_eq_true, if_false, Making.opened, a.chan.party]
  refine spec_bind (check_settle w a.chan (fun _ => a.seated.old.2.1) hc hl) fun ⟨o, m⟩ ho => ?_
  rcases ho.split with ⟨z, e1, e2⟩ | ⟨_, _, e1, e2, -⟩ <;> obtain rfl : o = _ := e1 <;>
    simp only [e2, asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  refine spec_bind (com_numbers w a.newIs).1 fun t ht => spec_bind (test_mod_q_spec w (x := s.sums.deref) (y := s.tested.deref)
    (by rw [deref_val]; exact sums) hw (by rw [deref_val]; exact xi) hl rfl a.newIs.2 (by rw [a.parties]) ht) fun r hr => ?_
  rcases hr.split with ⟨z, rfl, e3⟩ | ⟨_, _, rfl, e3, -⟩ <;> simp only [e3, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  refine spec_bind (fixed_fields w a.chan.fine).2.2.1 fun f hf => ?_
  simp only [Std.lift, bind_tc_ok, channel.Round.new]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun v hv => ?_
  have hR : RoundIs ⟨alloc.slice.Slice.into_vec (Array.make 1#usize [f]).to_slice, alloc.slice.Slice.into_vec (Array.make 1#usize [v]).to_slice⟩
      ch ⟨[handed], [st.prep.seed]⟩ := ⟨hf, by rw [vec1, ← seed]; simp [owned, hv], .cons (fun _ _ => by
        rw [← seed]; simp [handed, echo, Field.entryOf, Wire.len, Form.len, Form.bytes]) .nil⟩
  split <;> rename_i p <;> refine (spec_ok _).2 ⟨_, by simp only [p, if_true, Bool.false_eq_true, if_false], rfl, hR, rfl, fun no =>
    ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, seed, rfl, no, rfl⟩⟩⟩
end Refine.MoulinUnaided.Wire

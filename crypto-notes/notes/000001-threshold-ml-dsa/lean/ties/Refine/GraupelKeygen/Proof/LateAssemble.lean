import Refine.GraupelKeygen.Proof.LateBase
import Refine.GraupelKeygen.Proof.AssembleLengths
import Refine.MoulinUnaided.Proof.Honest
/-! # src/late.rs: the replies to rounds 24 and 26 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}
/-- After the call the number moves on, and the coin share can leave. -/
def Took (U : Outside) (r : core.result.Result Unit Stop × late.Late) (z : Except Stop Late) : Prop :=
  Gives (fun _ st' => r.2.round.val = st'.round ∧ (∃ y ∈ r.2.rows, Keeps st'.least y st'.rows) ∧ ∀ n : Usize, n.val = st'.round + 1 →
    Leaving U { r.2 with round := n } { st' with round := st'.round + 1 }) r.1 z
namespace Assemble
omit X in theorem gives_ok {α β : Type} {R : α → β → Prop} {r b} (h : Gives R r (.ok b)) : ∃ a, r = .Ok a ∧ R a b := by
  cases r
  exacts [⟨_, rfl, h⟩, h.elim]
omit X in theorem gives_err {α β : Type} {R : α → β → Prop} {r e} (h : Gives R r (.error e)) : r = .Err e := by
  cases r
  exacts [h.elim, congrArg _ h]
omit X in theorem test_eq (a : Stop) (p : Prop) : (p → test a p = .ok ()) ∧ (¬ p → test a p = .error a) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩
omit X in theorem residual_engine {T : Type} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err e) = ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
end Assemble
open Assemble

theorem assemble_spec (hU : Lawful U) (h : LateIs U s st) (hr : st.round = 24) (y : Slice U8) :
    late.Late.assemble s y ⦃ r => Took U r (st.assemble calls U (bytes y.val)) ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := id hU
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨hc, hp, hN, htask⟩ := h.channel
  obtain ⟨hcoins, hcom, hv, hlast, htrial⟩ := h.held
  have me := place_lt hc hp hN
  have opened := h.opened
  rw [if_neg (by omega)] at opened
  unfold late.Late.assemble
  refine spec_bind (coming_spec s _ hcom ⟨hv.2.1, hv.2.2.1⟩ hc.place me) fun c ec => ?_
  have c128 : c.val ≤ 128 := ec ▸ (Finset.card_filter_le _ _).trans (by have := hv.2.1; have := hv.2.2.1; simp; omega)
  refine spec_bind GraupelFhe.Ring.new_spec fun ring hring => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have got := receive_uploads_spec hU h (.inl hr) y i1 (by rw [hi1, hi]; omega)
  simp only [hr, uploads_summed, show ¬ (24 = 26) by decide, if_false, List.append_nil] at got
  refine spec_bind got fun ⟨r, s1⟩ h1 => ?_
  rw [hi1, hi] at h1
  unfold Late.assemble
  simp only [← ec, pointBytes]
  unfold Late.takeSums at h1 ⊢
  by_cases c3 : (bytes y.val).length = len (ofUploaders 24) + 323820 * c.val ∧
    Fits (ofUploaders 24) ((bytes y.val).take (len (ofUploaders 24)))
  swap
  · rw [(test_eq _ _).2 c3, err_bind] at h1 ⊢
    obtain rfl : r = _ := gives_err h1
    simp only [branch_err, residual_err, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rw [(test_eq _ _).1 c3, ok_bind] at h1 ⊢
  obtain ⟨fs, rfl, hfs, hch, e1⟩ := gives_ok h1
  dsimp only at hch e1
  have ly : y.val.length = len (ofUploaders 24) + 323820 * c.val := by rw [← bytes_length, c3.1]
  simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair, pure_bind]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨x, hx, _⟩
  have e5 : i5.val = len (ofUploaders 24) := by rw [hi5, hi4, hi3]; simp; omega
  refine spec_bind (assemble_loop_spec w hring s1 c x st.points c128 (by rw [hx]; simp [pointBytes]; omega) (by rw [e1]; exact h.points))
    fun ⟨s2, d⟩ ⟨z, e2, hz⟩ => ?_
  dsimp only at e2 hz
  rw [hx, e5, bytes_drop, pointBytes] at hz
  split at hz
  swap
  · rename_i bad
    rw [(test_eq _ _).2 bad, err_bind, hz]
    simp only [branch_err, residual_engine, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rename_i good
  rw [(test_eq _ _).1 good, ok_bind, hz.1]
  simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (add_rows_spec hU s2 st.pub _ y (by rw [deref_val, hfs]) (by omega) (by rw [e2, e1]; exact h.table.1 hr)
    (by rw [e2, e1]; exact opened.1) (by rw [e2, e1]; exact opened.2.2)) fun s3 ⟨tb, t, e3, htb, ht⟩ => ?_
  have fine := limbs_fine (U := U) st.pub (bytes y.val)
  have fits : Fits (.bytes 32 :: limbForms) (bytes tb.val) := by
    have l32 : st.pub.seed.length = 32 := by simp [Public.seed, Wire.le, Wire.pack]
    rw [htb]
    refine fits_join (a := [.bytes 32]) (fits_bytes l32) (fits_write (forall₂_of_getD ⟨0, 0, 0⟩ [] fine.length_eq fun j hj => ?_)).1
    have h := forall₂_getD fine ⟨0, 0, 0⟩ [] hj
    exact ⟨h.1, fun x hx => ⟨(h.2 x hx).trans_le (Limb.bits (upload_form _ (List.mem_append_left _ (formAt_mem hj)))).2.2,
      .inr (h.2 x hx)⟩⟩
  have e4 : s3 = { s with channel := s1.channel, points := z, «public» := { s.public with table := tb, t := t } } := by
    rw [e3, e2, e1]
  have tr : s3.trial = some upload.TRIAL_BOUND := by rw [e4]; exact htrial
  simp only [tr]
  refine spec_bind (trial_block_spec hF _ (by rw [deref_val, e4]; exact fits)) fun r1 hr1 => ?_
  have et : bytes (alloc.vec.Vec.deref s3.public.table).val = st.pub.seed ++ write limbForms (sumsOf U st.pub (bytes y.val)).dropLast := by
    rw [deref_val, e4]; exact htb
  rw [et] at hr1
  change _ ⦃ r => Took U r (Except.mapError _ (U.load (st.pub.seed ++ write limbForms (sumsOf U st.pub (bytes y.val)).dropLast)) >>= _) ⦄
  rcases hl : U.load (st.pub.seed ++ write limbForms (sumsOf U st.pub (bytes y.val)).dropLast) with a | ⟨dg, b⟩ <;> rw [hl] at hr1
  · obtain rfl : r1 = _ := hr1
    exact (spec_ok _).2 rfl
  dsimp only at hr1
  simp only [Except.mapError, ok_bind]
  split at hr1
  swap
  · rename_i bad
    rw [(test_eq _ _).2 bad, err_bind, hr1]
    exact (spec_ok _).2 rfl
  rename_i pass
  obtain ⟨hash, rfl, hh⟩ := hr1
  rw [(test_eq _ _).1 pass, ok_bind]
  refine (spec_ok _).2 ?_
  rw [e4]
  refine ⟨h.round.1, h.rows (by omega), fun n hn => ⟨hch, hp, hN, hv, hn, fun c' r hc' ha hf => ?_⟩⟩
  dsimp only at hn hf
  have own := h.own; have coins := h.coins; have forms := h.forms; have shown := h.shown
  rw [hr] at own coins forms shown
  exact {
    channel := ⟨hc', hp, hN, htask⟩
    held := ⟨hcoins, hcom, hv, hlast, rfl⟩
    round := ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    waits := fun _ _ => ⟨ha, hf⟩
    rows := fun _ => h.rows (by omega)
    own := by simpa [hr] using own
    uploads := up_keep h.uploads (by dsimp only; omega)
    coins := by simpa [hr, Chan.sent] using coins
    forms := by simpa [hr] using forms
    points := hz.2
    opened := by dsimp only; rw [if_neg (by omega)]; exact opened
    table := ⟨fun c => by dsimp only at c; omega, fun _ => ⟨htb, fine, ht, hh⟩⟩
    matrix := fun c => by dsimp only at c; omega
    shown := by simpa [hr] using shown
    totals := ⟨fun _ => h.totals.1 (by omega), fun c => by dsimp only at c; omega⟩
    check := ⟨fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega⟩ }

theorem test_lengths_spec (hU : Lawful U) (h : LateIs U s st) (hr : st.round = 26) (y : Slice U8) :
    late.Late.test_lengths s y ⦃ r => Took U r (st.testLengths calls U (bytes y.val)) ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := id hU
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨hc, hp, hN, htask⟩ := h.channel
  obtain ⟨hcoins, hcom, hv, hlast, htrial⟩ := h.held
  have opened := h.opened; have shown := h.shown; have forms := h.forms
  rw [if_neg (by omega)] at opened
  rw [if_pos (by omega)] at shown
  have lforms : st.forms.length = 2 := by simpa [hr] using forms.2
  have lo : s.opened.val.length = 222784 := by rw [← ints_length, opened.1, upTo_length]
  obtain ⟨m, em, hm⟩ := h.matrix (by omega) (by omega)
  have T128 : st.com.T ≤ 128 := hv.2.1.trans hv.2.2.1
  unfold late.Late.test_lengths
  have got := receive_uploads_spec hU h (.inr hr) y 0#usize (by simp)
  simp only [hr, if_true, show (0#usize).val = 0 from rfl] at got
  refine spec_bind got fun ⟨r, s1⟩ h1 => ?_
  unfold Late.testLengths
  unfold Late.takeSums at h1 ⊢
  dsimp only at h1 ⊢
  generalize efs : (ofUploaders 26).map (·.summed st.com.T) = fs at h1 ⊢
  by_cases c3 : (bytes y.val).length = len (fs ++ [.mod Moulin.P 1024]) + 0 ∧
    Fits (fs ++ [.mod Moulin.P 1024]) ((bytes y.val).take (len (fs ++ [.mod Moulin.P 1024])))
  swap
  · rw [(test_eq _ _).2 c3, err_bind] at h1 ⊢
    obtain rfl : r = _ := gives_err h1
    simp only [branch_err, residual_err, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rw [(test_eq _ _).1 c3, ok_bind] at h1 ⊢
  obtain ⟨v, rfl, hfs, hch, e1⟩ := gives_ok h1
  dsimp only at hch e1
  have ly : y.val.length = len fs + 5632 := by
    rw [← bytes_length, c3.1, len_append]; simp [Form.mod, Form.len, clog_p]
  have sf : len fs < 2 ^ 30 := efs ▸ summed_len T128
  simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair, pure_bind]
  refine spec_bind (sizes_spec s1 (C := st.com) (by rw [e1]; exact hcom)) fun ⟨t, _⟩ ⟨ht, _⟩ => ?_
  dsimp only at ht
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn⟩
  refine spec_bind (sums_loop w s1 y v t n (by omega) hn (by rw [hfs, ht, efs]) (by rw [hfs]; omega) (by rw [e1]; exact shown))
    fun ⟨s2, a⟩ ⟨ha, u, e2, hu⟩ => ?_
  dsimp only at ha e2
  rw [hfs] at ha
  have o2 : s2.opened = s.opened := by rw [e2, e1]
  simp only [Std.uncurry_apply_pair, o2]
  step as ⟨r1, r1a, r1b⟩
  step as ⟨x, hx, _⟩
  have ex : ints x.val = upTo 128 fun k => st.pub.opened (At.a + k) := by rw [hx, ints_slice opened.1 (by rw [r1b]), r1a, r1b]
  refine spec_bind (gamma_opened_spec x st.pub ex) fun g hg => ?_
  step as ⟨r2, r2a, r2b⟩
  step as ⟨x2, hx2, _⟩
  refine spec_bind (tie_spec _ x2 st.pub.gamma (fun k => st.pub.opened (At.a + k)) (by rw [deref_val, hg])
    (by rw [hx2, ints_slice opened.1 (by rw [r2b]), r2a, r2b])) fun τ hτ => ?_
  have mx : late.Late.matrix s2 = ok (.Ok m) := by
    have : s2.projection = some m := by rw [e2, e1]; exact em
    simp [late.Late.matrix, this, core.option.Option.as_ref, due_some]
  simp only [mx, branch_ok, bind_tc_ok]
  refine spec_bind (of_integers_spec hm _ 128 (by omega) (tieAt st.pub) (by rw [deref_val, hτ]; exact tieAt_eq _)
    fun i _ => (tieAt_size _ i).trans_lt (by norm_num)) fun τ1 hτ1 => ?_
  refine spec_bind (tie_loop s2.public τ1 (lowered t.val (bytes y.val)) _ (by rw [e2]; exact hu) hτ1 (fun n hn => lowered_size (by omega) _ hn)
    fun k => more_size _ _ k) fun p ⟨u1, ep, hu1⟩ => ?_
  step as ⟨x4, hx4, _⟩
  have f2 : s2.forms = s.forms := by rw [e2, e1]
  have lsf : s.forms.val.length = 2 := by rw [← nats_length, forms.1, List.length_map, lforms]
  have l4 : x4.val.length = 5632 := by rw [hx4]; simp; omega
  refine spec_bind (read_into_p x4 (v := st.forms) (by rw [f2]; exact forms.1) (by omega) (by rw [f2]; omega)) fun v1 hv1 => ?_
  rw [hx4, bytes_drop, ha] at hv1
  generalize eF : st.forms ++ readMod Moulin.P ((bytes y.val).drop (len fs)) = F at hv1 ⊢
  have lF : F.length = 1026 := by
    rw [← eF, List.length_append, lforms, readMod, List.length_map, Wire.unpack, List.length_ofFn, clog_p, List.length_drop, bytes_length, ly,
      Nat.add_sub_cancel_left]
  have l1 : v1.val.length = 1026 := by rw [← nats_length, hv1, List.length_map, lF]
  have sh := shown_eq (U := U) st.pub T128 (bytes y.val)
  rw [efs] at sh
  rw [ht] at hu1
  obtain ⟨pub, epub⟩ : ∃ pub : Public, pub = { st.pub with shown := shownOf U st.pub st.com.T fs (bytes y.val) } := ⟨_, rfl⟩
  have es : shownOf U st.pub st.com.T fs (bytes y.val) = pub.shown := by rw [epub]
  rw [es] at sh
  have is : IntsAre p.projected.val (flat pub.shown) := by rw [ep, IntsAre, ← sh.1]; exact hu1
  refine spec_bind (groups_short_spec _ t pub (by rw [deref_val]; exact is) sh.2 (by omega)) fun b hb => ?_
  rw [ht] at hb
  step as ⟨r4, hr4⟩
  subst epub
  change _ ⦃ r => Took U r (test _ (Public.K1 { st.pub with shown := shownOf U st.pub st.com.T fs (bytes y.val) } st.com.T) >>= _) ⦄
  by_cases k1 : Public.K1 { st.pub with shown := shownOf U st.pub st.com.T fs (bytes y.val) } st.com.T
  swap
  · rw [(test_eq _ _).2 k1, err_bind, hr4, if_neg (mt hb.1 k1)]
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rw [(test_eq _ _).1 k1, ok_bind, hr4, if_pos (hb.2 k1)]
  simp only [branch_ok, bind_tc_ok]
  have c512 : draws.places.PROJECTION.val = 512 := by unfold draws.places.PROJECTION; rfl
  step as ⟨i1, hi1⟩
  step as ⟨x6, hx6, _⟩
  refine spec_bind (short_spec x6 t F 2 (by
    rw [Holding, hx6, List.map_take, List.map_drop, ← hv1, hi1, c512]; simp [nats, List.slice, List.map_take, List.map_drop])
    (by omega) (by omega)).1 fun b1 hb1 => ?_
  rw [ht] at hb1
  step as ⟨r5, hr5⟩
  by_cases k2 : Public.Short st.com.T F 2 (2 ^ 63)
  swap
  · rw [(test_eq _ _).2 k2, err_bind, hr5, if_neg (mt hb1.1 k2)]
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rw [(test_eq _ _).1 k2, ok_bind, hr5, if_pos (hb1.2 k2)]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨i2, hi2⟩
  step as ⟨x7, hx7, _⟩
  refine spec_bind (short_spec x7 t F 514 (by
    rw [Holding, hx7, List.take_of_length_le (by rw [List.length_drop]; omega), List.map_drop, ← hv1, hi2, c512]; simp [nats, List.map_drop])
    (by omega) (by omega)).2 fun b2 hb2 => ?_
  rw [ht] at hb2
  step as ⟨r6, hr6⟩
  by_cases k3 : Public.Short st.com.T F 514 (2 ^ 69)
  swap
  · rw [(test_eq _ _).2 k3, err_bind, hr6, if_neg (mt hb2.1 k3)]
    exact rfl
  rw [(test_eq _ _).1 k3, ok_bind, hr6, if_pos (hb2.2 k3)]
  subst ep
  rw [e2, e1] at is ⊢
  refine ⟨h.round.1, h.rows (by omega), fun n hn => ⟨hch, hp, hN, hv, hn, fun c' r hc' ha hf => ?_⟩⟩
  dsimp only at hn hf
  have own := h.own; have coins := h.coins
  rw [hr] at own coins
  exact {
    channel := ⟨hc', hp, hN, htask⟩
    held := ⟨hcoins, hcom, hv, hlast, htrial⟩
    round := ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    waits := fun _ _ => ⟨ha, hf⟩
    rows := fun _ => h.rows (by omega)
    own := by simpa [hr] using own
    uploads := up_keep h.uploads (by dsimp only; omega)
    coins := by simpa [hr, Chan.sent] using coins
    forms := ⟨hv1, by simp [hr, lF]⟩
    points := h.points
    opened := by dsimp only; rw [if_neg (by omega)]; exact opened
    table := ⟨fun c => by dsimp only at c; omega, fun _ => h.table.2 (by omega)⟩
    matrix := fun _ _ => ⟨m, em, hm⟩
    shown := by dsimp only; rw [if_neg (by omega)]; exact ⟨is, sh.2⟩
    totals := ⟨fun _ => h.totals.1 (by omega), fun c => by dsimp only at c; omega⟩
    check := ⟨fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega⟩ }
end Refine.GraupelKeygen

import Refine.GraupelKeygen.Proof.LateCommitLists
/-! # src/late.rs: round 30 leaves -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset
open _root_.MoulinUnaided (el group)
variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}

theorem combine_one {R first} {S : RowsOf 1 256974} (h : Stores R first S) {f c} {A : ℕ → F} {C} (hf : Ent (alloc.vec.Vec.val f) At.long A)
    (hc : Elt c C) : moulin_mpc.mac.Rows.combine R f (Array.make 1#usize [c]).to_slice ⦃ o => Opens o first S (fun _ i => A i) fun _ => C ⦄ :=
  combine_spec (c := (Array.make 1#usize [c]).to_slice) (y₀ := fun _ => C) h (by simpa [Elts] using hc)
    (hf.elts.congr (funext fun i => congrArg A (Nat.mod_eq_of_lt i.2).symm))

theorem commit_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 29) :
    late.Late.commit s L ⦃ r => Stepped U r (Late.commit calls U { st with ch, round := 30 } l) ⦄ := by
  obtain ⟨s₀, h0, es, rd, hc, ech, hl⟩ := h
  have big := usize_big
  have w := hU.1
  rw [hr] at hl rd
  obtain ⟨-, party, hN, task⟩ := h0.channel
  obtain ⟨hcoins, hcom, valid, last, trial⟩ := h0.held
  obtain ⟨sid, sid', omega, lω⟩ := h0.coins
  obtain ⟨forms, lf⟩ := h0.forms
  have opened := h0.opened
  have shown := h0.shown
  obtain ⟨⟨long, small⟩, er, hlong, hsmall⟩ := h0.rows (by omega)
  obtain ⟨m, em, hm⟩ := h0.matrix (by omega) (by omega)
  obtain ⟨tb, limbs, ht, th⟩ := h0.table.2 (by omega)
  rw [hr] at lω lf opened shown
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at lf
  rw [if_neg (by omega)] at opened shown
  replace lω : st.pub.omega.length = 36 := lω
  have party' : ch.party := by rw [ech]; exact party
  have hN' : ch.parties = first st.com.N ∧ ch.place < st.com.N := by
    have e : ch.parties = first st.com.N := by rw [ech]; exact hN
    exact ⟨e, by simpa [e, first, Parties.places] using (hc.keys party').1⟩
  have place : ch.place = st.ch.place := by rw [ech]
  generalize s.channel = c at es hc
  generalize s.round = n at es rd
  subst es
  have hd : draws.places.DIGITS.val = 4364 := by unfold draws.places.DIGITS; rfl
  have lo : s₀.opened.val.length = 222784 := by simpa using congrArg List.length opened.1
  have lfs : s₀.forms.val.length = 5390 := forms.length.trans lf
  have keys : s₀.committee.keys.val.length = st.com.N := by rw [Committee.N, ← hcom.2.2, owned, List.length_map]
  unfold late.Late.commit late.Late.sizes
  simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind forms_count_spec fun i hi => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (GraupelFhe.vec_from_read _ i1 (by omega)) fun sums hs => ?_
  refine spec_bind (coin_spec _ st.pub 2#usize omega (by simp [lω])) fun c2 ⟨hc2, lc2⟩ => spec_bind ok_spec fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  dsimp only at ha hb
  refine spec_bind (GraupelFhe.vec_part_read _ a b (by omega) (by omega)) fun o ho => ?_
  refine spec_bind (lists_spec w hl hN' _ (by simpa using keys) valid.2.2.1) fun v hv => ?_
  refine spec_bind (fit_spec hU h0 hr hl hN' c2 sums o v hc2 (by rw [hs, show i1.val = 1026 by omega]) (by rw [ho, ha, hb]) hv) fun fit k5 => ?_
  refine spec_bind (check_spec _ _) fun r1 e1 => ?_
  subst e1
  unfold Late.commit Stepped
  cases fit
  · simp only [test, if_neg (mt k5.2 nofun), err_bind, asks, if_false, bind_tc_ok]
    exact (spec_ok _).2 rfl
  simp only [test, if_pos (k5.1 rfl), ok_bind, asks, if_true, bind_tc_ok]
  obtain ⟨l66, l12⟩ := values_twelve hl hN'
  refine spec_bind (values_p w hl.1 (i := 0#usize) (by rw [hl.2.2]; decide) (by show (l.common.getD 0 []).length < _; omega)) fun v1 hv1 => ?_
  have lv1 : v1.val.length = 12 := hv1.length.trans l12
  have lo' : s₀.public.omega.val.length = 36 := omega.length.trans lω
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ v1.deref (by simp; omega)) fun v2 hv2 => ?_
  generalize epub : ({ st.pub with omega := st.pub.omega ++ l.values Moulin.P 0 } : Public) = pub
  have same {k} (hk : k < 3) : pub.coin k = st.pub.coin k := epub ▸ omega_same _ _ lω.ge hk
  have om : Holding v2.val pub.omega := by rw [hv2, deref_val, ← epub]; exact omega.append hv1
  have l48 : pub.omega.length = 48 := by rw [← epub]; simp [lω, l12]
  have sh : pub.shift = st.pub.shift := by rw [← epub]; rfl
  have op : pub.opened = st.pub.opened := by rw [← epub]; rfl
  have sd : pub.sid = st.pub.sid := by rw [← epub]
  have hp : PublicIs { s₀.public with omega := v2 } pub := by
    refine ⟨epub ▸ sid, om, by omega, ?_, ?_, epub ▸ limbs, epub ▸ ht, epub ▸ shown.1, epub ▸ shown.2⟩
    · rw [Public.rho, same (by omega)]; exact opened.2.2
    · rw [Public.table, Public.seed, same (by omega)]; exact epub ▸ tb
  refine spec_bind (coin_spec _ pub 3#usize om (by simp [l48])) fun c3 ⟨hc3, lc3⟩ => spec_bind forms_count_spec fun i2 h2 => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (hU.2.2.1.forms _ c3 _ i3 hc3 lc3 (by omega)) fun z hz => ?_
  simp only [GraupelFhe.zz_ref, bind_tc_ok]
  rw [show i3.val = 3 * 5390 by omega, hp.sid] at hz
  refine spec_bind (late_elements_spec z.val.deref _ (by rw [deref_val]; exact hz)) fun ws hws => ?_
  obtain ⟨wt, ewt, hws⟩ : ∃ wt, group (fun i : Fin (3 * 5390) => U.forms pub.sid (pub.coin 3) i) = wt ∧ Ent ws.val 5390 wt := ⟨_, rfl, hws⟩
  have hm' : MatrixIs m (U.projection pub.sid (pub.coin 1)) := by rw [same (by omega), sd]; exact hm
  have hs' : Holding s₀.shift.val (upTo (At.long - At.m) fun k => pub.shift (At.m + k)) := by rw [sh]; exact opened.2.1
  have hfs := late_factors_spec hU (s := { s₀ with channel := c, round := n, «public» := { s₀.public with omega := v2 } }) (m := m) hp em hm' hs'
    ws.deref wt (by rw [deref_val]; exact hws)
  refine spec_bind hfs ?_
  rintro _ ⟨fa, cst, rfl, hfa, hcst⟩
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind forms_count_spec fun i4 h4 => spec_bind (value_loop i4 h4 hws forms lf) fun val hval => ?_
  rw [show s₀.rows = some (long, small) from er]
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  generalize ea : (fun i => ∑ f ∈ range 5390, wt f * el (pub.factor U f i)) = A at hfa
  generalize ec : ∑ f ∈ range 5390, wt f * el (pub.form U pub.shift 1 f) = C at hcst
  generalize ey : ∑ f ∈ range 5390, wt f * el (st.forms.getD f 0) = Y at hval
  refine spec_bind (combine_one hlong hfa hcst) fun o2 ho2 => ?_
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun v4 hv4 => ?_
  refine spec_bind (elements_spec hsmall (KeyEnd.zero_elts 16#usize) le_rfl) fun o3 ho3 => ?_
  obtain ⟨s5, e5, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := moulin_core.field.Fp.Insts.CoreCloneClone.clone) (s := v2.slice) fun _ _ => rfl)
  simp only [alloc.vec.CloneVec.clone, e5, bind_tc_ok]
  have sets := sets_check (x := v4) (x' := ⟨v2.slice⟩) ho2 ho3 (y := Y) (by rw [hv4, to_slice_val]; exact hval) om l48
  refine spec_bind (check_commit w (e := rounds.CHECK_ECHOES) (a := "key-commit") (b := "key-open") (x := .KeyCommit) (y := .KeyOpen)
    (by unfold rounds.CHECK_ECHOES; rfl) rfl rfl (fun _ => ⟨nofun, nofun⟩) hc hcoins fun _ => by rw [listed_val]; exact sets) fun r4 h4' => ?_
  rw [if_pos party'] at h4'
  have sum : List.sum [(st.rows.1.held st.least 0).check ⟨fun i => A i, Y - C⟩,
      ∑ r : Fin 16, (st.rows.2.held st.least r).check ⟨basis, group (chunk 48 pub.omega 0) r⟩] =
      Late.checkShare U (Late.takeCoin { st with ch, round := 30 } l) := by
    simp -implicitDefEqProofs only [Late.checkShare, Late.takeCoin, epub, ewt, Late.least, place, List.sum_cons, List.sum_nil, add_zero, el_sub, mul_sub,
      sum_sub_distrib, ← ea, ec, ey]
  rw [sum] at h4'
  simp only [Late.takeCoin, epub] at h4' ⊢
  generalize Checking.start calls ch "key-commit" "key-open" _ = q at h4' ⊢
  match r4, q, h4' with
  | .Err _, .error _, e =>
    obtain rfl := e
    simp only [asks, engine, Except.mapError, err_bind, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      error.Abort.Insts.CoreConvertFromAbort.from]
    exact (spec_ok _).2 rfl
  | .Ok (mc, R), .ok (k, r), ⟨hk, hR, title, fields⟩ =>
    simp only [asks, engine, Except.mapError, ok_bind, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (erase_spec hcoins .Check) fun c' hc' => ?_
    refine send_spec' (st := { st with ch, round := 30, pub, coins := st.coins.erase .check, check := k }) w
      ⟨hc, party', hN'.1, valid, rd, fun c'' r' hc'' wait fs => ?_⟩ hR fields
    exact {
      channel := ⟨hc'', party', hN'.1, by rw [ech]; exact task⟩
      held := ⟨hc', hcom, valid, last, trial⟩
      round := ⟨rd, by simp, by simp⟩
      waits := fun _ _ => ⟨wait, fs⟩
      rows := fun h => absurd h (by simp)
      own := by
        have := h0.own
        rw [hr] at this
        simpa using this
      uploads := up_keep h0.uploads (by dsimp only; omega) (by rw [ech]; rfl)
      coins := ⟨hp.sid, by rw [sd, ech]; exact sid', om, by dsimp only; omega⟩
      forms := ⟨forms, lf⟩
      points := h0.points
      opened := by rw [if_neg (by simp)]; exact ⟨by rw [op]; exact opened.1, by rw [sh]; exact opened.2.1, hp.rho⟩
      table := ⟨fun h => absurd h (by simp), fun _ => ⟨hp.table, hp.limbs, hp.t, th⟩⟩
      matrix := fun _ h => absurd h (by simp)
      shown := by rw [if_neg (by simp)]; exact ⟨hp.shown, hp.short⟩
      totals := ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
      check := ⟨fun _ => hk, fun _ => title, fun h => absurd h (by simp)⟩ }
end Refine.GraupelKeygen

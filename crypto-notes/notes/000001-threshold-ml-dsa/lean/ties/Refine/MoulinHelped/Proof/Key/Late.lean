import Refine.MoulinHelped.Proof.Key.KernelsImage
import Refine.MoulinHelped.Proof.Key.LateShare
import Refine.MoulinHelped.Proof.Wire.Back
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The rounds 24 to 28 of key generation

In each lemma but the first, s waits in H, the reply has the pieces x, and c is the channel that has taken it. -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Pts
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {ρ : ℕ} {y : Bytes} {sid : Dig} {keep : OutputShares} {s : keygen.KeyGen} {H : Here G} {k : Rest G}

/-- Round 24, in the state H past the commit point. -/
theorem move_key_spec (h : Lately role ρ y sid keep s H) (hn : H.l.n = 23) (lg : H.l.fast = false) (hw : s.weights.val = []) (seed : Array U8 64#usize)
    (hl : role = .live → H.Named X ∧ keep .pad = padOver H.l.party H.l.task.parties H.own.streams .online ∧ keep .wideMask = wideOf fun j : Fin 4 =>
      X.gOf "draw" [(X.gOf "source" [bytes seed.val, [], le 8 3]).read 0 64, text "wide", le 2 j])
    (hm : role = .live → MoreIs s keep) :
    keygen.KeyGen.move_key (X := X.ext) s seed ⦃ m => LateGoes X role ρ y sid keep s H
      (.send { body := fun o => { sum := moving H.l.task H.l.party o } } (after24 H.l.task H.l.party sid)) (.Ok m, s) ⦄ := by
  have mx := h.ch.group.sound.max
  let S : Outgoing G OutputShares := { body := fun o => { sum := moving H.l.task H.l.party o } }
  let b := S.body keep
  have h' := h.sending b S.echo S.lists S.spread s.sums s.matrix s.weights s.own
  have hf := (fields_at h'.task h'.attempts).1 hn
  unfold keygen.KeyGen.move_key
  refine spec_bind h.ch.group.olds_spec fun olds ho => spec_bind h.ch.is_party fun p hp => ?_
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec U8 => role ≠ .follower → bytes e.val = MoulinHelped.pack [(false, 4269), (true, 2629)] b.sum) ?_ fun e he => ?_
  · split
    · obtain rfl := h.live (by simpa [hp] using ‹p = true›)
      exact spec_mono (terms_spec h seed (hl rfl).1 (hl rfl).2.1 (hl rfl).2.2 (hm rfl)) fun _ u _ => u
    · exact (spec_ok _).2 fun u => absurd (by simpa [hp] using u) ‹¬ p = true›
  simp only [committee.Committee.impl.form, bind_tc_ok, Std.lift]
  have own := h.committee.2.2.2.1
  refine spec_bind (extra_sums own 0#usize (by simp)) fun a ha => spec_bind ha fun u u0 =>
    spec_bind (extra_sums own 1#usize (by simp)) fun a1 ha1 => spec_bind ha1 fun v v0 => ?_
  replace u0 : u.val = 2968 := u0
  replace v0 : v.val = 1328 := v0
  refine spec_bind wide1301 fun i hi => ?_
  step as ⟨i1, e1⟩; step as ⟨f1, g1⟩
  refine spec_bind wide1301 fun i2 hi2 => ?_
  step as ⟨i3, e3⟩; step as ⟨f3, g3⟩
  rw [show i1.val = 4269 by omega] at g1; rw [show i3.val = 2629 by omega] at g3
  refine spec_bind (plain_spec (l := (H.sending b S.echo S.lists S.spread .other).l) (f := .sum H.l.task.partyList [(false, 4269), (true, 2629)]) h'.ch.group rfl rfl
    (by rw [deref_val]; exact ho) fun j _ => .cons g1 (.cons g3 .nil)) fun c hc =>
    spec_mono (message_one X (b := b) hf hc fun r _ => (he r).trans (if_pos h'.plain.2.1).symm) fun m hm => ?_
  exact goes_send (S := S) rfl rfl hm (h'.staged hf rfl (.inl ⟨rfl, fun _ => lg⟩) (fun u => by cases u) (fun _ _ _ u => by cases u) fun _ => back_of_quiet X rfl)
    ⟨h', .inl ⟨hn, rfl, hw, rfl⟩⟩

variable (h : LateAt X role ρ y sid keep s H k) {d : wire.Landed} {x : Cut G} {common : Bytes} (hd : LandedIs role H.l d x common)
  {o : Host} {c : channel.Channel} (hc : ChannelIs role false 0 c (H.afterAt X o x common))
include h hd in
/-- Round 25 keeps the two sums. -/
theorem sums_spec (hn : H.l.n = 23) :
    (wire.Landed.values field.Fp.Insts.Moulin_coreFieldScalar d 0#usize 0#usize ⦃ v => HoldsP v.val 4269 (H.landingAt X x common).r.sum ⦄) ∧
    wire.Landed.values field.Fq.Insts.Moulin_coreFieldScalar d 0#usize 1#usize ⦃ v => HoldsQ v.val 2629 (H.landingAt X x common).r.sum ⦄ := by
  have hf := (fields_at h.task h.attempts).1 hn
  refine ⟨spec_mono (hd.values_sum (b := false) side_p (n := 0#usize) (v := 0#usize) (by rw [hf]; rfl) rfl (H.linkAt X x common)
      { pk := fun _ => [] } (H.auditAt X x) common) fun v e => ?_,
    spec_mono (hd.values_sum (b := true) side_q (n := 0#usize) (v := 1#usize) (by rw [hf]; rfl) rfl (H.linkAt X x common)
      { pk := fun _ => [] } (H.auditAt X x) common) fun v e => ?_⟩
  · exact holdsIn_p.1 (e.congr fun k _ => by rw [half_skip]; exact congrArg _ (congrArg _ (Nat.zero_add k)))
  · exact holdsIn_q.1 (e.congr fun k _ => by rw [half_skip]; exact congrArg _ (congrArg _ (Nat.zero_add k)))
include h in
/-- Its points follow the first 21 masks. -/
theorem seeds_spec {i : Usize} (hi : i.val = min s.masks.val.length 21) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) s.masks { start := i } ⦃ p =>
      PointsP role p.val 12 (keep .seedCoin) ⦄ := by
  refine spec_mono (vec_from s.masks i (by omega)) fun p e => ?_
  have := h.kept.masks
  unfold PointsP at this ⊢
  split_ifs at this ⊢
  · rw [e, this, List.drop_nil]
  · have r := row_p.1 this
    rw [e, hi, r.1]
    exact row_p.2 ((r.drop 21).congr fun k _ => by simp)
include h hc in
theorem list_seeds_spec (hn : H.l.n = 23) {nm : Slice U8} (hnm : nm.val = [111#u8, 109#u8, 101#u8, 103#u8, 97#u8]) {p : Slice U64}
    (hp : PointsP role p.val 12 (keep .seedCoin)) {v : alloc.vec.Vec U64} {v1 : alloc.vec.Vec U32}
    (hv : HoldsP v.val 4269 (H.landingAt X x common).r.sum) (hv1 : HoldsQ v1.val 2629 (H.landingAt X x common).r.sum) (lst) :
    open.list field.Fp.Insts.Moulin_coreFieldScalar c nm p key.SEEDS ⦃ m =>
      LateGoes X role ρ y sid keep { s with ch := c } (H.afterAt X o x common) (k (H.landingAt X x common).r lst)
        (.Ok m, { s with ch := c, sums := (v, v1) }) ⦄ := by
  have a := after_of (X := X) h.past o x common
  have h1 := h.toLately.after a hc
  obtain ⟨-, -, hw, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ := h.stage <;> try omega
  generalize H.afterAt X o x common = H1 at *
  rw [after24, ← a.t, ← a.party]
  let S := listSent H1.l.task H1.l.party (· .seedCoin)
  have h' := h1.sending (S.body keep) S.echo S.lists false (v, v1) s.matrix s.weights s.own
  have hf := (fields_at h'.task h'.attempts).2.1 (a.n.trans (by omega))
  have en : (S.body keep).entry H1.l.party = keep .seedCoin := if_pos h1.party
  refine spec_mono (list_spec (h := false) X (b := S.body keep) side_p hc (H' := H1.sending (S.body keep) S.echo S.lists false .other) rfl rfl h1.plain.1
    nm key.SEEDS (by rw [seeds12]; exact hf) (by rw [hnm]; rfl) p (by rw [seeds12]; omega) (by rw [seeds12, en]; exact points_p hp)) fun m hm => ?_
  exact ⟨rfl, m, rfl, rfl, hm, h'.staged hf rfl (.inr ⟨_, _, rfl⟩) (fun _ => rfl) (fun _ _ _ u => by cases u) fun _ =>
      back_of_cut X (roundOk_session h'.ch.group.sound h'.attempts (.inl (by rw [h'.task]; rfl))) rfl (f := .echo "omega" H1.l.task.partyList H1.l.task.partyList [(false, 12)])
        (hf ▸ List.mem_singleton_self _) rfl (by simp) (mem_olds.2 h'.party)
        (by rw [echo_entry]; exact en.trans (h.kept.seeds.trans (congrArg _ en.symm))),
    h', .inr (.inl ⟨a.n.trans (by omega), rfl, hw, _, ⟨hv, hv1⟩, rfl⟩)⟩
include h hd hc in
/-- Round 26. -/
theorem open_image_spec (hn : H.l.n = 24) : keygen.KeyGen.open_image (X := X.ext) { s with ch := c } d ⦃
    LateGoes X role ρ y sid keep { s with ch := c } (H.afterAt X o x common)
      (answered X (k (H.landingAt X x common).r (H.landingAt X x common).lst)) ⦄ := by
  have a := after_of (X := X) h.past o x common
  have h1 := h.toLately.after a hc
  have mx := h.ch.group.sound.max
  obtain ⟨e, -⟩ | ⟨-, sp, hw, D, hD, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩ := h.stage <;> try omega
  have f0 := (fields_at h.task h.attempts).2.1 hn
  have hr := rows_echo (X := X) (b := false) side_p hd f0 0#usize (cnt := 12) rfl
  have ft := fit_iff_p (f := H.l.task.f) (list_cut (X := X) hd f0)
  rw [show (H.landingAt X x common).lst = (H.landingAt X x common).r.list from if_neg (by simp [sp])]
  generalize (H.landingAt X x common).r = r at *
  generalize H.afterAt X o x common = H1 at *
  simp only [show Form.span (List.take (0#usize : Usize).val [(false, 12)]) = (0, 0) from rfl, skip_zero] at hr
  rw [← a.t] at hr ft; rw [← a.t, ← a.party]
  unfold keygen.KeyGen.open_image after25
  refine spec_bind (listed_spec (X := X.ext) hc.group.sound.wide hc.group hr (by omega)) fun z hz => ?_
  cases z with
  | Err e =>
    obtain ⟨rfl, no⟩ := hz
    rw [fit_none_iff.2 (mt ft.1 no)]
    simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, by rw [why_fit h1.task h1.attempts (.inl (a.n.trans (by omega)))]; rfl⟩
  | Ok v =>
    obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.1 (ft.2 hz.1)
    have hv := hz.2 cf (onCurve_of_fit hcf _ _)
    rw [hcf]
    simp only [try_ok, bind_tc_ok, Std.lift, secret_deref]
    refine spec_bind (rho_spec _ (ω := omegaOf cf) ((deref_val v).symm ▸ (holdsIn_p.1 hv).fps) fun _ => rfl) fun ar ea =>
      spec_bind (Fips.expand_spec (X := X.core) ar (X.expands _)) fun M hM =>
      spec_bind (side_p.write_spec (s := alloc.vec.Vec.deref v) ((deref_val v).symm ▸ hv) (by omega)) fun pk hpk => ?_
    rw [ea] at hM
    have hpk' : bytes (alloc.vec.Vec.deref pk).val = MoulinHelped.pack [(false, 12)] (ofP (nth (omegaOf cf))) := by
      rw [deref_val, hpk]; exact pack_same fun i hi => by simp [half_p, ofP, nth, hi, omegaOf]; rfl
    have ss : bytes c.session.to_slice.val = List.ofFn sid := by rw [to_slice_val, hc.session h1.past]; exact h1.named
    have e21 : (UScalar.cast .U16 key.ROWS).val = 21 := by have := rows21; scalar_tac
    unfold keygen.KeyGen.open_image_loop
    refine spec_bind (Rust.span_loop steps16 _ (fun i (w : alloc.vec.Vec (alloc.vec.Vec U8)) =>
        owned w.val = (List.ofFn fun l => List.ofFn (X.ora (.tie sid (omegaOf cf)) l)).take i)
      (fun z => z.1 = c ∧ WeightsAre z.2.val (X.ora (.tie sid (omegaOf cf)))) _ _ _ (by rw [hw]; rfl)
      (fun i it it' w _ hi e J => ?_) fun it it' w e J => ?_) fun ⟨c', W⟩ ⟨ec, hW⟩ => ?_
    · unfold keygen.KeyGen.open_image_loop.body
      simp only [e, bind_tc_ok, Std.lift]
      have wl : w.val.length ≤ 21 := by
        have := congrArg List.length J; rw [owned, List.length_map, List.length_take, List.length_ofFn] at this; omega
      refine spec_bind (weight_row_spec ss hpk' i (by omega)) fun row er => ?_
      step as ⟨w', ew⟩
      refine .inl ⟨w', rfl, ?_⟩
      rw [ew, List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn, ← J, ← er]; simp [owned]
    · unfold keygen.KeyGen.open_image_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rwa [List.take_of_length_le (by rw [List.length_ofFn, e21]; simp)] at J
    obtain rfl : c' = c := ec
    simp only [Std.uncurry_apply_pair]
    let S := spreadSent H1.l.task (X.ora (.a (rhoOf (omegaOf cf))))
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 => PointsP role z.val 1536 (publicVectorShares (X.ora (.a (rhoOf (omegaOf cf)))) keep)) ?_ fun im him =>
      spec_bind Fips.len_k_spec fun n hn' => ?_
    · have := h.kept.tied
      unfold PointsP at this ⊢
      split_ifs at this ⊢
      exacts [image_nil M (by rw [deref_val]; exact this), image_spec hM _ keep (by rw [deref_val]; exact this)]
    have hf := (fields_at (l := (H1.sending (S.body keep) S.echo true true .other).l) h1.task h1.attempts).2.2.1 (a.n.trans (by omega))
    refine spec_bind (open_spread_spec (X := X.ext) (h := false) X (b := S.body keep) (x := publicVectorShares (X.ora (.a (rhoOf (omegaOf cf)))) keep) side_p hc (H' := H1.sending (S.body keep) S.echo true true .other) rfl _ n
      (by rw [hn']; exact hf) (by rfl) _ (by omega) (by rw [hn']; rfl) (by rw [hn', deref_val]; exact points_p him)) fun ⟨m, own⟩ ⟨hm, ho⟩ => ?_
    have h' := h1.sending (S.body keep) S.echo true true s.sums (some M) W own
    have en : (S.body keep).entry H1.l.party = codeword H1.l.task.f (cut (1536, 0) (publicVectorShares _ keep)) (G.point H1.l.party) := if_pos h1.party
    refine (spec_ok _).2 ⟨rfl, m, rfl, rfl, hm, h'.staged hf rfl (.inl ⟨rfl, nofun⟩) (fun _ => rfl) (fun _ w z u j hj => ?_) fun _ =>
      back_of_spread X rfl h1.plain.1, h', .inr (.inr (.inl ⟨a.n.trans (by omega), rfl, D, _, hD, ⟨⟨M, rfl, hM⟩, hW⟩, rfl, ?_, ?_⟩))⟩
    · cases u
      refine (if_pos hj).trans (congrArg (codeword _ · _) (funext fun k => twin_ext fun b => ?_))
      show _ = half b (cut (1536, 0) (cut (1536, 0) _) k)
      rw [half_cut, half_cut, half_cut]; split_ifs <;> rfl
    · rw [hn'] at ho
      show PointsP role own.val _ ((S.body keep).entry H1.l.party)
      unfold PointsP
      rw [en]
      split_ifs at ho ⊢
      exacts [ho, holdsIn_p.1 ho]
    · show (S.body keep).entry H1.l.party = cut _ ((S.body keep).entry H1.l.party)
      rw [en]; exact symbols_cut ..
include h hd hc in
/-- Round 27. A follower gets no piece of the spread, so for it lst is any row of values that fit. -/
theorem list_image_spec (hn : H.l.n = 25) {lst : Party G → Vals}
    (hl : if role = .follower then (fit G.point H.l.task.parties H.l.task.f lst).isSome = true else lst = (H.landingAt X x common).lst) :
    keygen.KeyGen.list_image { s with ch := c } d ⦃ r =>
      LateGoes X role ρ y sid keep { s with ch := c } (H.afterAt X o x common) (k (H.landingAt X x common).r lst)
        (r, { s with ch := c }) ⦄ := by
  let _ := X.ext
  have a := after_of (X := X) h.past o x common
  have h1 := h.toLately.after a hc
  have mx := h.ch.group.sound.max
  obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, sp, D, ω, hD, hW, rfl, ho, oc⟩ | ⟨e, -⟩ := h.stage <;> try omega
  have f0 := (fields_at h.task h.attempts).2.2.1 hn
  have pl := h.toLately.plain
  have e0 : (H.landingAt X x common).lst = H.l.received x false := if_pos sp
  rw [e0] at hl
  have ft : (fit G.point H.l.task.parties H.l.task.f (H.l.received x false)).isSome ↔ FitsIn false H.l.task.parties H.l.task.f (H.l.task.groups 1536) (H.l.received x false) := by
    refine fit_iff_p fun j hj => ?_
    by_cases e : j = H.l.party
    · rw [e, handed_own pl.1]; exact oc
    · obtain ⟨p, hp, -⟩ := hd.cut
      rw [handed_spread hd.ok hp rfl rfl (w := "Tz") (y := (false, 1536)) (by simp [f0]) (List.mem_filter.2 ⟨mem_olds.2 hj, decide_eq_true
        ((List.mem_erase_of_ne (Ne.symm e)).2 (mem_olds.2 h.toLately.party))⟩)]
      exact (Check.unpack_cut ..).trans (congrArg (cut · _) (by simp [Form.span, span]))
  have os := own_symbols_spec h.ch.group.sound.wide side_p copies_p hc hd a.t.symm a.party.symm pl.1 pl.2.1 f0 (by omega) (alloc.vec.Vec.deref s.own)
    fun r => by have := points_p ho; rwa [if_neg r, ← deref_val] at this
  generalize (H.landingAt X x common).r = r at *
  generalize H.afterAt X o x common = H1 at *
  rw [← a.t] at os ft hl; rw [← a.t, ← a.party]
  have gl := groups_le H1.l.task 1536
  unfold keygen.KeyGen.list_image after26
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind os fun z hz => ?_
  have key : (z = .Err .Inconsistent ∧ fit G.point H1.l.task.parties H1.l.task.f lst = none) ∨ ∃ v cf, z = .Ok v ∧ fit G.point H1.l.task.parties H1.l.task.f lst = some cf ∧
      if role = .follower then alloc.vec.Vec.val v = [] else HoldsIn fpLaws false (alloc.vec.Vec.val v) (H1.l.task.groups 1536) (cf 0) := by
    split_ifs at hz hl ⊢
    · obtain ⟨v, rfl, hv⟩ := hz
      obtain ⟨cf, e⟩ := Option.isSome_iff_exists.1 hl
      exact .inr ⟨v, cf, rfl, e, hv⟩
    · subst hl
      cases z with
      | Err e => obtain ⟨rfl, no⟩ := hz; exact .inl ⟨rfl, fit_none_iff.2 (mt ft.1 no)⟩
      | Ok v =>
        obtain ⟨cf, e⟩ := Option.isSome_iff_exists.1 (ft.2 hz.1)
        exact .inr ⟨v, cf, rfl, e, hz.2 cf (onCurve_of_fit e _ _)⟩
  obtain ⟨rfl, e⟩ | ⟨v, cf, rfl, e, hv⟩ := key <;> rw [e]
  · simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, by rw [why_fit h1.task h1.attempts (.inr (a.n.trans (by omega)))]; rfl⟩
  simp only [try_ok, bind_tc_ok, Std.lift]
  generalize eg : X.ora (.tie sid ω) = g at *
  have w : owned (alloc.vec.Vec.deref s.weights).val = List.ofFn fun l => List.ofFn (g l) := by rw [deref_val, ← eg]; exact hW.2
  refine spec_bind (entry_vec (b := false) side_p (hv) (by omega)) fun p0 ⟨l0, b0⟩ =>
    spec_bind (entry_vec (b := false) side_p (points_p h.kept.bits) (by omega)) fun p1 ⟨l1, b1⟩ =>
    spec_bind (secret_extend _ (fun _ => rfl) p0 _ (by rw [deref_val]; omega)) fun q1 e1 => spec_bind (rows_kept_p h.kept w) fun r1 g1 =>
    spec_bind (entry_vec (b := false) side_p (g1) (by omega)) fun p2 ⟨l2, b2⟩ => ?_
  have e1 : alloc.vec.Vec.val q1 = alloc.vec.Vec.val p0 ++ alloc.vec.Vec.val p1 := by rw [← deref_val p1]; exact e1
  refine spec_bind (secret_extend _ (fun _ => rfl) q1 _ (by rw [deref_val, e1, List.length_append]; omega)) fun q2 e2 =>
    spec_bind Fips.len_l_spec fun i1 n1 => spec_bind (min_spec _ i1) fun i2 n2 =>
    spec_bind (vec_from s.masks_q i2 (by rw [n2]; simp)) fun s14 e14 => spec_bind (rows_kept_q h.kept w (by rw [e14, n2, n1]; simp)) fun r2 g2 =>
    spec_bind (entry_vec (b := true) side_q (g2) (by omega)) fun p3 ⟨l3, b3⟩ => ?_
  have e2 : alloc.vec.Vec.val q2 = alloc.vec.Vec.val q1 ++ alloc.vec.Vec.val p2 := by rw [← deref_val p2]; exact e2
  refine spec_bind (secret_extend _ (fun _ => rfl) q2 _ (by rw [deref_val, e2, e1]; simp only [List.length_append]; omega)) fun q3 e3 =>
    spec_bind Fips.len_k_spec fun n hn' => spec_bind (symbol_form_spec (h := false) side_p hc.group n) fun v13 f13 => ?_
  have e3 : alloc.vec.Vec.val q3 = alloc.vec.Vec.val q2 ++ alloc.vec.Vec.val p3 := by rw [← deref_val p3]; exact e3
  step as ⟨v14, f14⟩; step as ⟨v15, f15⟩; step as ⟨v16, f16⟩
  rw [hn'] at f13; rw [rows21] at f15 f16
  let S := listSent H1.l.task H1.l.party fun o => cat (H1.l.task.groups 1536, Check.ceilDiv 0 (H1.l.task.f + 1)) (cf 0) (moreOf g o)
  have h' := h1.sending (S.body keep) S.echo S.lists false s.sums s.matrix s.weights s.own
  have hf := (fields_at h'.task h'.attempts).2.2.2.1 (a.n.trans (by omega))
  have en : (S.body keep).entry H1.l.party = cat (H1.l.task.groups 1536, 0) (cf 0) (moreOf g keep) := by
    refine (if_pos h1.party).trans ?_
    rw [per_zero]
  refine spec_bind (echo_spec (l := (H1.sending (S.body keep) S.echo S.lists false .other).l) (w := "T") h'.ch.group (by rfl)
    (.cons f13 (.cons f14 (.cons f15 (.cons f16 .nil))))) fun fc hfc => ?_
  rw [keepers_plain h'.plain.1] at hfc
  refine spec_bind (message_one X (b := S.body keep) hf hfc fun r _ => ?_) fun m hm => (spec_ok _).2 (goes_send (S := S) rfl rfl hm
    (h'.staged hf rfl (.inr ⟨_, _, rfl⟩) (fun _ => rfl) (fun _ _ _ u => by cases u) fun _ => back_of_cut X
      (roundOk_session h'.ch.group.sound h'.attempts (.inl (by rw [h'.task]; rfl))) rfl (f := .echo "T" H1.l.task.partyList H1.l.task.partyList [(false, H1.l.task.groups 1536), (false, 2), (false, 21), (true, 21)])
      (hf ▸ List.mem_singleton_self _) rfl (by simp) (mem_olds.2 h'.party) ?_)
    ⟨h', .inr (.inr (.inr ⟨a.n.trans (by omega), rfl, D, ω, hD, hW, eg ▸ rfl⟩))⟩)
  · show _ = MoulinHelped.pack (Field.entry _ _ _) ((S.body keep).entry H1.l.party)
    rw [echo_entry, en, e3, e2, e1, bytes_append, bytes_append, bytes_append, b0 r, b1 r, b2 r, b3 r]
    exact listed_pack ..
  · rw [echo_entry]
    exact en.trans ((listed_cut ..).trans (congrArg _ en.symm))
include h hd hc in
/-- Round 28, whose message gives way to the first list of the tag test. -/
theorem store_spec (hn : H.l.n = 26) : keygen.KeyGen.store (X := X.ext) { s with ch := c } d ⦃
    Stores X role ρ y sid keep { s with ch := c } (H.afterAt X o x common)
      (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  have a := after_of (X := X) h.past o x common
  have h1 := h.toLately.after a hc
  obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, sp, D, ω, hD, hW, rfl⟩ := h.stage <;> try omega
  have sh := share_spec h.toLately hn hd hc hD hW
  rw [show (H.landingAt X x common).lst = (H.landingAt X x common).r.list from if_neg (by simp [sp])]
  generalize (H.landingAt X x common).r = r at *
  generalize H.afterAt X o x common = H1 at *
  have wy := why_image h1.task h1.attempts (a.n.trans (by omega))
  rw [a.past] at wy
  rw [← a.t] at sh ⊢
  rw [← a.party]
  unfold keygen.KeyGen.store after27
  refine spec_bind sh fun ⟨z, s1⟩ ⟨e1, hz⟩ => ?_
  dsimp only at e1 hz
  simp only [Std.uncurry_apply_pair]
  cases hfit : fit G.point H1.l.task.parties H1.l.task.f r.list with
  | none =>
    rw [hfit] at hz wy
    rw [show z = _ from hz, stops]
    simp only [residual_eq, bind_tc_ok]
    exact (spec_ok _).2 (.inl ⟨rfl, by rw [wy]; rfl, e1⟩)
  | some cf =>
    rw [hfit] at hz wy
    simp only [Option.elim_some] at hz wy ⊢
    by_cases small : Small H1.l.task cf
    swap
    · rw [if_neg small] at hz wy ⊢
      rw [hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨rfl, by rw [wy]; rfl, e1⟩)
    rw [if_pos small] at hz wy ⊢
    by_cases tied : Tied H1.l.task (X.ora (.tie sid ω)) D cf
    swap
    · rw [if_neg tied] at hz ⊢
      rw [hz, stops]
      simp only [residual_eq, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨rfl, by rw [wy]; rfl, e1⟩)
    rw [if_pos tied] at hz ⊢
    · obtain ⟨sx, rfl, hx, l1, d1⟩ := hz
      simp only [try_ok, bind_tc_ok, Std.lift, empty_eq]
      have h' := (h1.last (a.n.trans (by omega))).sending {} H1.l.task.parties false false s.sums s.matrix s.weights s.own
      have hf := (fields_at h'.task h'.attempts).2.2.2.2 rfl
      have fl := h'.staged (X := X) hf rfl (.inr ⟨_, _, rfl⟩) (fun _ => rfl) (fun _ _ _ u => by cases u) fun _ => back_of_quiet X rfl
      have hg : GroupIs s1.ch.group H1.l.task := e1 ▸ hc.group
      have gone (e : s1.extra.1.val.isEmpty = true) : KeptIs role { s1 with tied := alloc.vec.Vec.new _, gram := alloc.vec.Vec.new _, bits := alloc.vec.Vec.new _, masks := alloc.vec.Vec.new _, masks_q := alloc.vec.Vec.new _ } keep := by
        have k := l1.kept
        by_cases f : role = .follower
        · exact ⟨(if_pos f).mpr rfl, (if_pos f).mpr rfl, (if_pos f).mpr rfl, (if_pos f).mpr rfl, (if_pos f).mpr rfl, k.seeds, k.extra⟩
        · have := congrArg List.length ((if_neg f).mp k.extra.1)
          rw [List.isEmpty_iff.1 e] at this
          simp [nats] at this
      have stay := l1.kept
      rcases ex : s1.extra with ⟨x1, x2⟩
      simp only [ex, secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, bind_tc_ok, Std.uncurry_apply_pair] at gone ⊢
      cases em : (alloc.vec.Vec.val x1).isEmpty <;> simp only [forget_eq, Bool.false_eq_true, if_true, if_false, bind_tc_ok]
      on_goal 1 => have kp := stay
      on_goal 2 => have kp := gone em
      all_goals
        refine spec_bind (echo_spec (l := (Here.sending { H1 with l := { H1.l with n := 31, start := H1.l.start + 4 } } {} H1.l.task.parties false false .other).l) (w := "stored") (F := []) hg
          (by rfl) .nil) fun fc hfc => ?_
        rw [keepers_plain h'.plain.1] at hfc
        refine spec_bind (message_one X (role := role) (b := {}) hf hfc (e := alloc.vec.Vec.new U8) fun _ _ => ?_) fun m hm => ?_
        · show _ = MoulinHelped.pack (Field.entry _ _ _) _
          rw [echo_entry]; rfl
        rw [e1]
        refine spec_bind (h'.ch.send_spec fl.flies (fun _ => fl.sized) hm) fun ⟨v, c1⟩ ⟨u1, u2⟩ => (spec_ok _).2
          (.inr ⟨D, _, sx, v, rfl, rfl, rfl, hx, ⟨l1.runs, l1.laid, ?_, l1.task, l1.attempts, l1.past, l1.named, l1.committee, kp.congr (f := by first | rfl | exact ex), l1.keys⟩, d1⟩)
        dsimp only at u2 ⊢
        rw [u2]
        exact hc.fields _ _
end Refine.Helped.Key

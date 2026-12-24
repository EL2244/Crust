import Refine.MoulinUnaided.Proof.ReshareLate
import Refine.MoulinUnaided.Proof.Marks
/-! # src/reshare.rs: the session and its starts -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : reshare.Reshare E} {ch : Chan} {st : Making ε ω}
  {old : Com} {G : Group} {sh : Auth} {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}

theorem ReshareIs.absorb (h : ReshareIs pl B R s ch st fs) {sid} (d) (same : ch.task = none → sid = ch.sid) :
    ReshareIs pl B R s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ := st
  obtain ⟨old, G, sh, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := h
  refine ⟨old, G, sh, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | (obtain rfl := same h.2.1; exact ⟨h.1, rfl, h.2.2⟩) | exact h
/-- The arm of a step that may move the channel. -/
theorem turned_arm {S σ C A B A' B'} {chan : S → _} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B}
    {spec : Session σ A' B'} {RA RB} {ok' : Prop} (yes : ch.party → ok') {f : Result (core.result.Result channel.Round Abort × S)}
    {z : Except Abort (Next × Chan × σ)} (h : f ⦃ x => Ends (fun Rd z => ∃ y, z.1 = Next.round y ∧ ChannelIs (chan x.2) z.2.1 ∧
      z.2.1.party = ch.party ∧ RoundIs Rd z.2.1 y ∧ Is x.2 z.2.1 z.2.2 y.fields) x.1 z ⦄) :
    (do let (r, s) ← f
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => ok (core.result.Result.Ok (session.Next.Round val), s)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual session.Next
            (core.convert.FromSame error.Abort) residual
          ok (r1, s)) ⦃ r => match (generalizing := false) z with
      | .error a => r.1 = .Err a
      | .ok (n, ch', st') => ∃ N, r.1 = .Ok N ∧ ChannelIs (chan r.2) ch' ∧ ch'.party = ch.party ∧
          Left (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok')) I spec RA RB r.2 ch' st' N n ⦄ := by
  refine spec_bind h fun ⟨r, s⟩ hr => ?_
  rcases hr.split with ⟨a, e, rfl⟩ | ⟨Rd, ⟨_, ch', st'⟩, e, rfl, y, rfl, h1, h2, h3, h4⟩ <;> obtain rfl : r = _ := e <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, fun p => yes (h2 ▸ p)⟩
variable (w : Wide)
include w
theorem reshare_meets (hrun : ReshareRuns pl B R) (hK : Encapsulates K) (expand r) : Meets (·.channel) (fun s c => { s with channel := c })
    (fun s ch st fs => ReshareIs pl B R s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r)) (reshareCode I) calls
      (making calls expand K En R) r
    (fun _ _ => False) GroupIs where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  served s ch st fs h hc hp := let ⟨_, _, _, g⟩ := h.1; served_eq w hc hp g.2.1 g.2.2.2.2.2.2.2.2.1 (iff_of_true rfl (h.2 hp).1)
  keep s ch st fs c h := by
    obtain ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ := st
    obtain ⟨⟨old, G, sh, -, -, -, -, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | exact (t h.2.1).elim | (rw [h.2.2.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := by
    obtain ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ := st
    obtain ⟨⟨old, G, sh, -, h1, -, -, -, -, -, -, h4, -, h⟩, -⟩ := h
    have old := h1.old
    have e : (alloc.vec.Vec.len s.channel.parties.signers).val = ch.parties.signers.length := by
      simpa using (PartiesAre.mk hc.parties hc.fine).signers
    have := prep_hand_out w B (g := g) (m := alloc.vec.Vec.len s.channel.parties.signers) h4 (by rw [e, old.2.2.1]) (by omega)
      (e ▸ hc.fine.1) hx
      (by rw [e, hp]) fun f hf a b ef => ?_
    · rw [e] at this; exact this
    rw [e, old.2.2.1]
    have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
      have := ((B.shape e).2 i f hi).2.2
      rw [if_neg (by simp [he]), ef] at this; simp at this
    have none' {fs : List Field} (e : g.fields = fs) (all : ∀ f ∈ fs, ∀ a b, f.route ≠ .products a b) {p : Prop} : p :=
      absurd ef (all f (e ▸ hf) a b)
    have one {fs : List Field} (e : g.fields = fs) : f ∈ fs := e ▸ hf
    cases ph
    case nonces => exact none' h.2.2.2.2.2.2.2.2 (by simp [nonces, plain])
    case upload =>
      have := one h.2.2.2.2.2.2.2.2
      simp only [keyFields, Bool.false_eq_true, if_false, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | c | rfl | rfl <;> first | exact absurd c (no _ nofun) | cases ef
    case key =>
      have := one h.2.2.2.2.2.2.2.2.2
      simp only [keyFields, Bool.false_eq_true, if_false, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with rfl | c | rfl <;> first | exact absurd c (no _ nofun) | cases ef
    case products =>
      rcases List.mem_cons.1 (one h.2.2.2.2.2.2.2.2.2) with rfl | c
      · cases ef
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 c
      have := ((B.shape _).2 i f hi).2.2
      rcases Nat.eq_zero_or_pos i with rfl | c
      · exact hi
      · rw [if_neg (by omega), ef] at this; simp at this
    case dealTest => obtain ⟨_, -, _, e, -⟩ := h.2.2.2.2.2.2; exact none' e (by simp [dealFields, toAll, plain, Field.values])
    case program => obtain ⟨_, -, _, e, -⟩ := h.2.2.2.2.2.2; exact none' e (by simp [Field.values])
    case final =>
      have := one h.2.2.2.2.1.2.2.2.2.2
      unfold Prep.checkFields at this
      split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
    case convert => exact none' h.2.2.2.2.2.2.2 (by simp [toAll, plain])
    case seed => exact none' h.2.2.2.2.2.2.2.2 (by simp [toAll, plain])
    case seedCommit => exact none' h.2.2.2.2.2.2.2.2 (by simp [echo])
    case seedOpen => exact none' h.2.2.2.2.2.2.2.2 (by simp [echo])
    case claims => exact none' h.2.2.2.2.2.2.2 (by simp [echo, toAll, plain])
    case claimsCommit => exact none' h.2.2.2.2.2.2.2.2 (by simp [echo])
    case claimsOpen => exact none' h.2.2.2.2.2.2.2.2 (by simp [echo, listedQ, plain])
    case handed => exact none' h.2.2.2.2.2 (by simp [handed, echo])
    case stored => exact none' h.2.2.2.2 (by simp [stored, echo])
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, same⟩ := absorb_eq calls ch l
    obtain ⟨h, lent⟩ := h
    replace h := h.absorb d same
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at lent ⊢
    generalize ch.absorb calls l = ch at *
    obtain ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ := st
    obtain ⟨old, G, sh, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := h
    have on (g : GroupIs s.public G) : On σ pl s ch ⟨o, n, ctx, kem, c, p, four, pts, wd, ph⟩ old G sh :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g, hc, ht⟩
    have arm {s' : reshare.Reshare E} {f z} (e : s'.channel = s.channel) (h : f ⦃ x => Moved B R s' ch x z ⦄) : f ⦃ x => Went (·.channel)
        (fun s ch st fs => ReshareIs pl B R s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r)) ch s.channel x z ⦄ :=
      spec_mono h fun ⟨x, _⟩ h => by
        cases x <;> cases z <;> simp only [Went, Ends] at h ⊢
        exacts [⟨h.1, ⟨h.2.1, lent⟩, h.2.2.trans e⟩, h]
    show reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.step I s r L ⦃ _ ⦄
    unfold reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.step
    have ready : ch.party → B.Ready r := fun p => (lent p).2
    cases ph
    case nonces =>
      obtain ⟨g, k1, k2, k3, k4, k5, k6, k7, -⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (move_upload w (on g) hrun hK ready k2 k3 k4 k5 k6 k7 rfl))
    case upload =>
      obtain ⟨g, -, k1, k2, k3, k4, k5, k6, k7⟩ := h
      rw [k1]; exact turned_arm (chan := reshare.Reshare.channel) lent (move_deal w (on g) hrun hK k2 k3 k4 k5 k6 (k7 ▸ hl))
    case key =>
      obtain ⟨g, -, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (move_multiply w (on g) hrun ready k2 k3 k4 k5 k6 k7 rfl (k8 ▸ hl)))
    case products =>
      obtain ⟨g, -, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h
      rw [k1]; exact turned_arm (chan := reshare.Reshare.channel) lent (move_start w (K := K) (expand := expand) (on g) k2 k3 k4 k5 k6 k7 rfl (k8 ▸ hl))
    case dealTest =>
      obtain ⟨g, -, k1, k2, k3, k4, t, k5, m, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (move_test w (on g) k2 hrun ready k5 (k6 ▸ hl) k4 k3 rfl k7))
    case program =>
      obtain ⟨g, -, k1, k2, k3, k4, t, k5, m, k6, k7, u, k8, k9⟩ := h
      rw [k1]
      refine spec_bind (values_of w (k6 ▸ hl) (i := 0#usize) rfl (fun _ => .inl h1.old.1) k7) fun v ⟨hv, hn⟩ => ?_
      exact spec_bind (k9 _ _ (by simpa using hv) hn) fun p' hp' => went_arm hc (arm rfl (move_run w
        (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { on g with } k2 hrun ready k8 k5 hl k4 k3 hp'))
    case final =>
      obtain ⟨g, -, ⟨i, k1, rfl⟩, k2, k3, k4⟩ := h
      rw [k1]
      refine spec_bind (Usize.add_spec (by have := k3.1; have := usize_big; simp; omega)) fun j hj => ?_
      have hj : j.val = i.val + 1 := by simpa using hj
      exact went_arm hc (arm rfl (by have := move_final w (on g) k2 hrun ready k4 hl k3.2.2.1 (.inr ⟨_, hj, k3⟩); rwa [hj] at this))
    case convert =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5⟩ := h
      rw [k1]
      refine spec_bind (all_values w (on g) (k5 ▸ hl) (by norm_num)) fun v hv => spec_bind (fixed_fields w hc.fine).2.1 fun f hf => ?_
      simp only [Std.lift, bind_tc_ok]
      exact went_arm hc (arm rfl (move_seed w (K := K) (expand := expand) (s := { s with phase := .Load }) { on g with } k0 k2 k3 k4 hv (by exact hf) rfl))
    case seed =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; exact turned_arm (chan := reshare.Reshare.channel) lent (move_check_seed w (K := K) (expand := expand) (on g) k0 k2 k3 k4 k5 rfl (k6 ▸ hl))
    case seedCommit =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; simp only [Std.lift, bind_tc_ok]
      exact spec_bind (check_open w hc.fine k5 (k6 ▸ hl) (more := []) ⟨List.map_eq_nil_iff.2 (List.eq_nil_of_length_eq_zero (by simp)),
          by simp, by simp, fun f hf => absurd (List.length_pos_of_mem hf) (by simp)⟩ (by simp) (by simp)) fun ⟨Rd, m⟩ hr =>
        (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2, ⟨old, G, sh, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g, ht, k0, rfl, k2, k3, k4, hr.1, rfl⟩, lent⟩
    case seedOpen =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (move_reveal_sums w (on g) k0 k2 k3 k4 k5 rfl (k6 ▸ hl)))
    case claims =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (move_check_sums w (on g) k0 k2 k3 k4 rfl (k5 ▸ hl)))
    case claimsCommit x u sd y k =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]
      refine spec_bind ((fixed_fields w hc.fine).2.2.2.2.1 .New) fun f hf => ?_
      simp only [Std.lift, bind_tc_ok, making, Making.step, Making.next, (on g).gen, Bool.false_eq_true, if_false]
      exact spec_bind (check_open w hc.fine k5 (k6 ▸ hl) (more := [listedQ .new]) hf (by simp) fun f hf _ => by
          rw [List.mem_singleton.1 hf]; exact (on g).notNew) fun ⟨Rd, m⟩ hr =>
        (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2, ⟨old, G, sh, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g, ht, k0, rfl, k2, k3, k4, hr.1, rfl⟩, lent⟩
    case claimsOpen x u sd y k l₀ =>
      obtain ⟨g, -, k0, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]
      refine spec_mono (move_hand_over w (B := B) (R := R) (expand := expand) (x := x) (on g) k0 k2 k3 k4 k5 (k6 ▸ hl)) fun o ho => ?_
      simp only [making, Making.step]
      rcases ho.split with ⟨z, e1, e2⟩ | ⟨N, _, e1, e2, Rd, rfl, rfl, hR, same, is⟩ <;> rw [e2]
      · exact e1
      · refine ⟨_, e1, same ▸ hc, rfl, ?_⟩
        split_ifs with p
        exacts [⟨hR, fun no => absurd p no⟩, ⟨hR, is p, lent⟩]
    case handed =>
      obtain ⟨g, -, k0, k1, k2, k3⟩ := h
      obtain rfl : o = _ := h0
      rw [k1]
      unfold reshare.Reshare.name
      simp only [LawfulMonad.bind_assoc, channel.Round.silent]
      refine spec_bind (com_numbers w h5).2.2.2.2.1 fun y hy => spec_bind ((fixed_fields w hc.fine).2.2.2.2.2 .New) fun v hv => ?_
      refine spec_bind (first_round w (x := []) hv rfl (by simp) fun p => absurd p k2) fun Rd hR => ?_
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hc, rfl, hR, ⟨old, G, sh, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, ht, rfl, ⟨hy, hc.dg, k0, g.2.2.2⟩, rfl, rfl⟩,
        lent⟩
    case stored G' z =>
      obtain ⟨-, k1, k2, rfl, -⟩ := h
      rw [k1]
      refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
      simp only [Left, reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.party_result,
        reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.coordinator_result, (group_facts w k2).1, bind_tc_ok]
      split_ifs
      exacts [(spec_ok _).2 rfl, (spec_ok _).2 k2]

/-! ## The starts -/
theorem reshare_new (hrun : ReshareRuns pl B R) (placed : placement.Placement.reshare = ok pl) {o c g C} (ho : ComIs o old) (hc : ComIs c C)
    (hg : GroupIs g G) (n th) : reshare.Reshare.impl.new I n th o c g ⦃ s => s.channel = n ∧ s.phase = .Nonces ∧ s.task_hash = th ∧
      s.old = o ∧ s.new = c ∧ s.public = g ∧ s.placement = pl ∧ CoinsIs s.coins .empty ∧ PrepIs B ch 0 s.prep .start ∧
      Began pl.layout s.prep.program none ∧ TossesIs ch s.tosses 4 1 [] none ⦄ := by
  unfold reshare.Reshare.impl.new
  simp only [placed, bind_tc_ok, (com_numbers w ho).2.2.2.2.2.2, (com_numbers w hc).2.2.2.2.2.2, (group_facts w hg).1,
    placement.Placement.impl.layout]
  refine spec_bind (prep_new w B (ch := ch) hrun.1) fun p hp => spec_bind coins_none fun c hc => ?_
  simp only [secret_new, check.MacCheck.idle, deal.Encapsulated.none, toss.Tosses.new, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, hp.1, hp.2, rfl, rfl, rfl, by simp, by simp⟩
omit w in
theorem reshares (w : Wide) : Reshares := by
  intro E ε ω I En σ pl B R K expand hrun placed hK
  have big := usize_big
  refine ⟨fun c => ⟨fun a b => party_of ⟨a, b⟩ ((reshare_meets w hrun hK expand c).party w answers),
    fun a => party_waits fun _ _ _ _ ⟨_, _, _, g⟩ hc hp => served_eq w hc hp g.2.1 g.2.2.2.2.2.2.2.2.1 (iff_of_false nofun a),
    coordinator_of ((reshare_meets w hrun hK expand c).coordinator w answers)⟩, join_rounds w B hK, fun c C hc =>
    ⟨fun r id d s S a y fresh hd hs seat => ?_, fun o old g G ho hg => ⟨fun S seat => ?_,
      fun id d y fresh hd seat => join_start w ho hc hg B hK placed hd y fresh seat⟩⟩⟩
  · unfold reshare.Reshare.party
    refine spec_bind (share_file w hs) fun v hv => spec_bind (com_numbers w hc).2.2.2.2.1 fun u hu => ?_
    rw [consent_names a ((congrArg bytes (deref_val v)).trans hv) hs.2.2.1 hu, check, Share.file]
    split_ifs with given <;> simp only [bind_tc_ok, ok_bind, err_bind]
    swap
    · simp only [secret.erase, core.hint.black_box, bind_tc_ok]; exact (spec_ok _).2 rfl
    refine erased ?_ _
    unfold reshare.Reshare.start reshareParty
    simp only [secret_deref, secret_new, bind_tc_ok]
    refine spec_bind (coins_new _ _) fun co hco => spec_bind (admit_move w hs.2.1 hc hs.1 y) fun x hx => ?_
    rw [deref_val, hd.2.1] at hco
    rcases hx.split with ⟨z, rfl, e⟩ | ⟨t, _, rfl, e, rfl, kind, q, named⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    refine spec_bind (com_place w hs.2.1 hd) fun x hx => ?_
    rcases hx.split with ⟨z, rfl, e1⟩ | ⟨i2, _, rfl, e1, rfl, lt⟩ <;> simp only [e1, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    have few := hs.2.1.2.2.2.2.1
    have few' := hc.2.2.2.2.1
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 h3 => ?_
    simp only [Std.lift, bind_tc_ok, check_eq, check]
    by_cases same : i2.val + 1 = S.index
    swap
    · rw [if_neg (by rw [← hs.2.2.1] at same; scalar_tac), if_neg same]; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
    rw [if_pos (by rw [← hs.2.2.1] at same; scalar_tac), if_pos same]
    simp only [asks, bind_tc_ok, ok_bind, channel.Round.new]
    have len : t.signers.val.length ≤ 128 := by simpa [jobOf, nats] using quorum_few hs.2.1.2 q
    refine spec_bind (task_place w (by omega) ((List.isChain_iff_pairwise.1 q.2.1).imp ne_of_lt) _) fun x hx => ?_
    rw [hs.2.2.1] at hx
    rcases hx.split with ⟨z, rfl, e2⟩ | ⟨i, _, rfl, e2, rfl, hi⟩ <;> simp only [e2, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    obtain rfl := seat _ _ e e2
    refine spec_bind (task_hash w (by omega) named) fun th hth => spec_bind (com_numbers w hc).2.1 fun n hn => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun m hm => ?_
    replace hm : m.val = t.signers.val.length + C.N := by simpa [hn] using hm
    refine spec_bind (keys_for_spec w hs (by simpa [jobOf] using q) (by simp; omega)) fun ks hks => ?_
    have fine : ((jobOf t).channel C.N i.val (S.keyFor (jobOf t).signers) true S.group.seed).parties.Fine :=
      ⟨by simpa [Job.channel, jobOf, nats] using len, few', by simp [Job.channel, jobOf, kind]⟩
    refine spec_bind (nonces_spec w fine .All) fun fs hfs => spec_bind (nonce_spec hco nofun (by omega)) fun v ⟨hv, lv⟩ => ?_
    refine spec_bind (com_numbers w hc).2.1 fun n' hn' => spec_bind (channel_party w (by omega) named len (m := n') ⟨by omega, fun h => absurd kind h⟩
      (by omega) (key := S.keyFor (jobOf t).signers) (by rw [hn', ← hm]; simpa [jobOf] using hks) _ nofun) fun cn hcn => ?_
    rw [hn', Option.map_some, hs.1.2.2.1] at hcn
    refine spec_bind (reshare_new w (ch := (jobOf t).channel C.N i.val (S.keyFor (jobOf t).signers) true S.group.seed) hrun placed hs.2.1 hc
      hs.1 cn th) fun b ⟨b1, b2, b3, b4, b5, b6, b7, _, b8, b9, b0⟩ => ?_
    simp only [prep.Prep.impl.layout, bind_tc_ok, b8.1, b1]
    refine spec_bind (holds_spec' w r _ _ _ (jobOf t) (by simpa [partiesOf, Job.channel] using congrArg (·.signers) hcn.parties)) fun f hf => ?_
    simp only [Option.map_some, hs.1.2.2.1] at hf
    simp only [hf]
    split_ifs with serves <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 rfl
    refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m1 k1 => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m2 k2 => ?_
    rw [partsOf_eq _ named] at hv
    simp only [hv, ok_bind]
    refine begin_of w (reshare_meets w hrun hK expand r) hcn rfl ⟨hfs, rfl, .cons (fun _ c => ?_) .nil⟩ fun _ => ⟨S.com, S.group, S.sh, rfl,
      ⟨rfl, by simpa [jobOf, nats] using hi, q.2.1, fun i h => ⟨(q.2.2 i h).1, (q.2.2 i h).2.trans few⟩⟩,
      by simp [Chan.sent, Job.channel, jobOf, kind, Making.fresh], b4 ▸ hs.2.1, q, b5 ▸ hc, b3 ▸ hth, b7, b8.1, hco, b6 ▸ hs.1, b2,
      fun _ => by simpa [k2] using hs.2.2.2.1, b8, rfl, b9, b0, fun _ => ⟨nofun, by simpa [Seeds, k1, Making.fresh] using hd.1⟩, rfl⟩
    simp only [plain] at c
    simp [plain, Field.sent, c, Field.entryOf, lv]
  · unfold reshare.Reshare.coordinator reshareCoordinator
    refine spec_bind (task_of_spec w ho hc hg S) fun x hx => ?_
    rcases hx.split with ⟨z, rfl, e⟩ | ⟨t, _, rfl, e, rfl, kind, q, named⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    have same : (jobOf t).signers = nats S.val := by
      unfold moving check at e
      split_ifs at e
      · exact (congrArg (·.signers) (Except.ok.inj e)).symm
      · cases e
    obtain rfl := seat (same ▸ q)
    have len : t.signers.val.length ≤ 128 := by simpa [jobOf, nats] using quorum_few ho.2 q
    have few := hc.2.2.2.2.1
    refine spec_bind (task_write w (by omega) named) fun y hy => spec_bind (task_hash w (by omega) named) fun th hth =>
      spec_bind (com_numbers w hc).2.1 fun n hn => spec_bind (channel_coordinator w (by omega) named len (m := n) ⟨by omega, fun h => absurd kind h⟩
        noKey _ nofun) fun cn hcn => ?_
    rw [hn, Option.map_some, hg.2.2.1] at hcn
    refine spec_bind (reshare_new w (ch := (jobOf t).channel C.N 0 noKey false G.seed) hrun placed ho hc hg cn th)
      fun b ⟨b1, b2, b3, b4, b5, b6, b7, b0, b8, b9, b10⟩ => spec_bind (nonces_spec w hcn.fine _) fun fs hfs => ?_
    refine spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun Rd hR => ?_
    refine spec_bind (opens_of w (reshare_meets w hrun hK expand default) (st := .fresh (some (old, G, 0)) C (calls.digest "task" (jobOf t).parts) [] .empty)
      (b1 ▸ hcn) (by simp [Job.channel]) hR ⟨old, G, 0, rfl, ⟨by rw [← same]; rfl, by have := (quorum_le ho.2 q).1; rw [← same]; show 0 < (jobOf t).signers.length; omega,
        same ▸ q.2.1, fun i h => ⟨(q.2.2 i (same ▸ h)).1, (q.2.2 i (same ▸ h)).2.trans ho.2.2.2.2.1⟩⟩,
        by simp [Job.channel, ← same, jobOf, kind, Making.fresh], b4 ▸ ho, same ▸ q, b5 ▸ hc, b3 ▸ hth, b7, b8.1, b0, b6 ▸ hg, b2, nofun, b8,
        rfl, b9, b10, nofun, rfl⟩) fun c h => (spec_ok _).2 ⟨h, hy⟩
end Refine.MoulinUnaided.Wire

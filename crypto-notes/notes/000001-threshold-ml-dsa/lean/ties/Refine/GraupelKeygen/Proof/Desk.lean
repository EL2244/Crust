import Refine.GraupelKeygen.Proof.Early
import Refine.GraupelKeygen.Proof.DeskClose
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.StoredCode
/-! # src/coordinator.rs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open moulin_mpc
variable [X : graupel_keygen.Ext] {U : Outside}
variable {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement} {B : Box I pl.layout En σ} {run : Run ω}
namespace Desk
/-- The replies in their two parts, for n signers and no new party. -/
def Parted (n : ℕ) (t : session.Replies) (reply : ℕ → Bytes) : Prop := t.new.val = n ∧ t.common.val.length ≤ 2 ^ 60 ∧ t.private.val.length = n ∧
  ∀ j (h : j < t.private.val.length), bytes t.common.val ++ bytes t.private.val[j].val = reply j ∧ t.private.val[j].val.length ≤ 2 ^ 60
theorem of_spec {g : Gather} {n handed L} {v : alloc.vec.Vec (alloc.vec.Vec U8)} (hp : g.parties = first n) (hL : LandedIs L (g.landed handed))
    (hv : owned v.val = (g.parties.places .all).map fun j => g.fields.zipIdx.flatMap fun (f, i) => g.own handed j i f)
    (short : ∀ x ∈ v.val, x.val.length ≤ 2 ^ 60) : session.Replies.of L v ⦃ t => Parted n t (g.reply handed calls) ⦄ := by
  have ha : PartiesAre L.parties g.parties := ⟨hL.parties, hL.fine⟩
  have hc : bytes L.common.val = (g.landed handed).common.flatten := by simpa [Gather.landed] using hL.common
  rw [hp, places_first _ _ (by simp)] at hv
  have vl : v.val.length = n := by simpa [owned] using congrArg List.length hv
  unfold session.Replies.of channel.Landed.impl.parties channel.Landed.all_common
  simp only [bind_tc_ok]
  rw [if_neg (by have := ha.new; rw [hp] at this; simp only [first] at this; scalar_tac), bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun c e => (spec_ok _).2 ⟨by have := ha.signers; simpa [hp, first] using this, ?_, vl, fun j h => ⟨?_, short _ (List.getElem_mem _)⟩⟩
  · rw [e, deref_val, ← bytes_length, hc]; exact hL.short
  · rw [e, deref_val, hc, owned_get (n := n) hv, Gather.reply, if_pos (by simp only [Parties.IsNew, hp, first, List.length_range']; exact not_le.2 (vl ▸ h))]
theorem close_parted {S τ C A A' B' B''} {chan : S → channel.Channel} {set Is} {J : session.Session S C A B'} {spec : Session τ A' B''} {ctx RA RB}
    (w : Wide) (m : Meets chan set Is J calls spec ctx RA RB) {s G last ch st g n} (hG : GatherIs G g) (hp : g.parties = ch.parties)
    (hc : ChannelIs (chan s) ch) (hq : ¬ ch.party) (hi : Is s ch st g.fields) (hn : g.parties = first n) (all : g.owing = []) :
    session.Coordinator.close J ⟨s, some G, last⟩ ctx ⦃ r => let z := Coordinator.close calls spec ⟨ch, st, some g, last⟩
      Ends (fun t T => Option.Rel RB t.done T.done ∧ Parted n t.replies T.reply) r.1 z.1 ∧ CoordinatorIs chan Is r.2 z.2 ⦄ := by
  unfold session.Coordinator.close
  refine spec_bind (gather_owing w hG) fun v hv => ?_
  simp only [Wire.check_eq, bind_tc_ok, Coordinator.close, alloc.vec.Vec.is_empty]
  have emp : v.val.isEmpty = true ↔ g.owing = [] := by rw [← hv]; simp [nats]
  rw [if_pos (emp.2 all), if_neg (not_not.2 all)]; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (gather_products w hG) fun x hx => ?_
  obtain ⟨hh, h1⟩ := m.hand s ch st g x hi hc hp hx hq
  refine spec_bind h1 fun v hv => spec_bind (gather_close w hG all hv hh) fun ⟨L, pr⟩ ⟨hL, hpr, short⟩ => ?_
  refine spec_bind (readers_of hL) fun rd hrd => spec_bind (of_spec hn hL hpr short) fun rp hrp => ?_
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (absorb_spec w answers hc hL (fun h => (h rfl).elim) (m.first _ _ _ _ hi)) fun c hc' => ?_
  refine spec_bind (m.step _ _ _ L _ (m.keep _ _ _ _ c hi).1 ((m.get ..).symm ▸ hc') hL (landed_formed hG all hh hp hq))
    fun ⟨r, s'⟩ hr => ?_
  rcases e' : spec.step (ch.absorb calls (g.landed (spec.handOut ch st g.products))) st (g.landed (spec.handOut ch st g.products))
    with a | ⟨n, ch', st'⟩ <;> simp only [e'] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨rfl, trivial⟩
  obtain ⟨N, hr, hc, hq', hl⟩ := hr
  obtain rfl : r = _ := hr
  have hp' : ¬ ch'.party := hq' ▸ hq
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  cases N <;> cases n <;> simp only [Left] at hl
  · exact spec_bind (m.open w hc hp' hl.1 hl.2 _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨(show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · exact spec_bind (m.open w hc hp' hl.2.1 hl.2.2 _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨(show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · exact spec_bind (m.open w hc hp' hl.1 (hl.2 hp') _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨(show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · rw [if_neg hp'] at hl
    refine spec_bind hl fun ⟨r, s''⟩ hr => ?_
    cases r <;> cases e : spec.atCoordinator st' <;> simp only [e, Ends] at hr <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair] <;> simp only [e]
    · exact (spec_ok _).2 ⟨⟨.some hr, hrp⟩, trivial⟩
    · exact (spec_ok _).2 ⟨hr, trivial⟩

theorem start_spec (hU : Lawful U) (hp : layout.placement = ok pl) (hr : Runs pl B run) (com C) (hc : ComIs com C)
    (hσ : C.Valid U → σ = ⟨List.range' 1 C.N, 0, none⟩) : coordinator.Coordinator.start I com ⦃ r =>
      Gives (fun x z => DeskIs U pl B x.1 z.1 ∧ bytes x.2.val = z.2) r (Desk.start (ε := ε) (ω := ω) U C) ⦄ := by
  have w := hU.1
  unfold coordinator.Coordinator.start Desk.start
  refine spec_bind (valid_spec hU.2.1 com C hc) fun b hb => ?_
  simp only [check_is, bind_tc_ok, test]
  cases b
  · rw [if_neg (show ¬ C.Valid U by simpa using hb)]
    simp only [Bool.false_eq_true, if_false, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have hv := hb.1 rfl
  obtain ⟨T2, TN, N128, -⟩ := id hv
  rw [if_pos hv]
  simp only [if_true, branch_ok, bind_tc_ok]
  refine spec_bind (task_of_spec hU com C hc hv) fun t ht => ?_
  have fine : (first C.N).Fine := ⟨by simpa [first] using N128, by simp [first], fun _ => rfl⟩
  refine spec_bind (write_task w ht N128) fun y hy => spec_bind (desk_channel ht N128) fun c hch => ?_
  refine spec_bind coins_none fun k hk => ?_
  refine spec_bind (early_new_spec hU hp hr hch com C hc hv k _ hk _ (hσ hv ▸ seated_at hv (by omega) false) rfl rfl nofun) fun s ⟨e1, hs⟩ => ?_
  refine spec_bind (nonces_spec w fine .Signers) fun v hv' => ?_
  unfold channel.Round.silent
  refine spec_bind (first_round (ch := C.channel U 0 false) w (x := []) hv' rfl (by simp) nofun) fun R hR => ?_
  unfold session.Coordinator.begin
  simp only [early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.channel,
    bind_tc_ok, Std.uncurry_apply_pair, parties_clone, LawfulMonad.bind_assoc, Std.lift]
  refine spec_bind (gather_new w ⟨(e1 ▸ hch).parties, hch.fine⟩ hR.fields) fun G hG => (spec_ok _).2 ⟨⟨?_, ?_, hv, rfl, _, rfl, hG, rfl, e1 ▸ hch, nofun, rfl, ?_⟩, ?_⟩
  · rw [← hc.1]; simp
  · simpa [Committee.N, owned] using congrArg List.length hc.2.2
  · obtain ⟨a1, a2, a3, -, a5⟩ := hs
    exact ⟨a1, a2, a3, rfl, a5.1, a5.2.1, a5.2.2.1, a5.2.2.2.1, a5.2.2.2.2.1, a5.2.2.2.2.2.1, a5.2.2.2.2.2.2.1, a5.2.2.2.2.2.2.2.1,
      a5.2.2.2.2.2.2.2.2.1, a5.2.2.2.2.2.2.2.2.2.1, a5.2.2.2.2.2.2.2.2.2.2.1, a5.2.2.2.2.2.2.2.2.2.2.2.1, nofun, rfl⟩
  · exact hy

variable {d : coordinator.Coordinator E} {st : Desk ε ω}
theorem owing_top (w : Wide) (h : DeskIs U pl B d st) : coordinator.Coordinator.owing I d ⦃ l => nats l.val = st.owing ⦄ := by
  unfold coordinator.Coordinator.owing
  rcases st with ⟨C, c⟩ | g | _
  · obtain ⟨-, -, -, -, ⟨s, G, last⟩, he, h⟩ := h
    rw [show d.early = _ from he]
    obtain ⟨ch, x, g, last'⟩ := c
    cases G <;> cases g <;> simp only [CoordinatorIs] at h
    · exact (spec_ok _).2 rfl
    · exact gather_owing w h.1
  · obtain ⟨-, -, hv, he, l, hl, h⟩ := h
    rw [he, show d.late = _ from hl]
    exact owing_spec h hv
  · rw [h.1, h.2]; exact (spec_ok _).2 rfl
theorem take_top (hU : Lawful U) (h : DeskIs U pl B d st) (j : Usize) (y : Slice U8) : coordinator.Coordinator.take I d j y ⦃ r =>
    let z := st.take j.val (bytes y.val); Gives (fun _ _ => True) r.1 z.1 ∧ DeskIs U pl B r.2 z.2 ⦄ := by
  have w := hU.1
  unfold coordinator.Coordinator.take
  rcases st with ⟨C, c⟩ | g | _
  · obtain ⟨h1, h2, h3, h4, ⟨s, G, last⟩, he, h⟩ := h
    rw [show d.early = _ from he]
    obtain ⟨ch, x, g, last'⟩ := c
    unfold session.Coordinator.take
    cases G <;> cases g <;> simp only [CoordinatorIs] at h
    · simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_err, residual_engine]
      exact (spec_ok _).2 ⟨rfl, h1, h2, h3, h4, _, rfl, trivial⟩
    rename_i G g
    obtain ⟨hG, hp, hc, hq, rfl, hi⟩ := h
    simp only [LawfulMonad.bind_assoc]
    refine spec_bind (gather_take w hG j y) fun ⟨r, G'⟩ hr => ?_
    simp only [Desk.take, Coordinator.take]
    rcases e : g.take j.val (bytes y.val) with a | g' <;> simp only [e] at hr
    · obtain ⟨rfl, rfl⟩ := hr
      simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_err, residual_engine]
      exact (spec_ok _).2 ⟨rfl, h1, h2, h3, h4, _, rfl, hG, hp, hc, hq, rfl, hi⟩
    · have : g'.fields = g.fields ∧ g'.parties = g.parties := by
        simp only [Gather.take, check, Bind.bind, Except.bind] at e
        split_ifs at e; cases e; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, h⟩ := hr
      simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_ok]
      exact (spec_ok _).2 ⟨trivial, h1, h2, h3, h4, _, rfl, h, this.2 ▸ hp, hc, hq, rfl, this.1 ▸ hi⟩
  · obtain ⟨h1, h2, hv, he, l, hl, h⟩ := h
    rw [he, show d.late = _ from hl]
    refine spec_bind (take_spec hU h hv j y) fun ⟨r, l'⟩ hr => (spec_ok _).2 ?_
    simp only [Desk.take]
    rcases e : g.take j.val (bytes y.val) with a | g' <;> simp only [e] at hr
    · obtain ⟨rfl, h'⟩ := hr; exact ⟨rfl, h1, h2, hv, rfl, _, rfl, h'⟩
    · have : g'.com = g.com := by
        simp only [Open.take, test, Bind.bind, Except.bind] at e
        split_ifs at e; cases e; rfl
      obtain ⟨rfl, h'⟩ := hr; exact ⟨trivial, this ▸ h1, this ▸ h2, this ▸ hv, rfl, _, rfl, h'⟩
  · rw [h.1, h.2]
    simp only [into_engine, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩

theorem close_late (hU : Lawful U) {g : Open} (h : DeskIs U pl B d (.late g)) (all : g.owing = []) (c ready) :
    coordinator.Coordinator.close I d c ⦃ r => let z := (Desk.late g : Desk ε ω).close calls U En run ready
      Gives RepliesAre r.1 z.1 ∧ DeskIs U pl B r.2 z.2 ⦄ := by
  have w := hU.1
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold coordinator.Coordinator.close
  rw [into_engine, bind_tc_ok]
  refine spec_bind (owing_top w h) fun v hv => ?_
  obtain ⟨h1, h2, valid, he, l, hl, h⟩ := h
  obtain ⟨T2, TN, N128, -⟩ := id valid
  have emp : v.val.isEmpty = true := by simpa [Desk.owing, all, nats] using hv
  simp only [alloc.vec.Vec.is_empty, emp, check_is, if_true, branch_ok, bind_tc_ok, he, show d.late = _ from hl, asks, Std.uncurry_apply_pair,
    Desk.close, all, ne_eq, not_true_eq_false, if_false]
  refine spec_bind (summed_spec' w h (by omega)) fun cm ⟨c1, c2⟩ => spec_bind (all_spec w h all) fun ⟨L, Q⟩ ⟨a1, a2, a3, a4⟩ => ?_
  dsimp only at a1 a2 a3
  simp only [Std.uncurry_apply_pair, channel.Landed.all_common, bind_tc_ok]
  refine spec_bind (extend_spec cm _ (by rw [deref_val]; omega)) fun cm1 hcm => ?_
  have ec : bytes cm1.val = g.common := by rw [hcm, deref_val, bytes_append, c1, a1]; rfl
  have lc : cm1.val.length ≤ 2 ^ 61 := by rw [hcm, deref_val, List.length_append]; omega
  obtain ⟨u24, u32, -⟩ := upload_val
  have hr := h.round
  refine spec_bind (Pₘ := fun P : alloc.vec.Vec (alloc.vec.Vec U8) => owned P.val = upTo g.com.N g.apart ∧ ∀ j < g.com.N, (g.apart j).length ≤ 2 ^ 61) ?_
    fun P ⟨p1, p2⟩ => ?_
  · split
    · rename_i c
      have r24 : g.round = 24 := by rw [← hr.1, c, u24]
      have mid (j) : g.middle j = [] := by simp [Open.middle, r24, ofAll]
      have came (i) (hi : i < g.com.T) : ∃ y, g.came i = some y := Option.ne_none_iff_exists'.1 fun n => by
        have : i ∈ g.owing := mem_owing.2 ⟨by rwa [if_pos r24], n⟩
        simp [all] at this
      have same (j) : (g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f) ++ ((List.range g.com.T).filter (g.com.Travels · j)).flatMap
          (piece g.com (fun j => ((g.came j).getD []).drop (len (g.own j) + len (g.middle j))) · j) = g.apart j := by
        unfold Open.apart piece
        simp only [if_pos r24, mid, len_nil, add_zero, List.drop_drop]
      simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (hand_spec w ⟨T2, TN, N128⟩ _ _ (by rw [deref_val]; exact h.points) (fun i hi => ?_) a3 a4) fun R hR => (spec_ok _).2 ⟨?_, fun j hj => ?_⟩
      · obtain ⟨y, e⟩ := came i hi
        have := (h.came i y e).2.1
        simp only [len_append, len_cons, len_bytes, len_nil, Open.points, if_pos r24] at this
        simp only [e, Option.getD_some, List.length_drop]; omega
      · exact hR.trans (upTo_congr fun j _ => same j)
      · rw [← same, List.length_append]
        refine (Nat.add_le_add_right (a4 j hj) _).trans ?_
        have := (flatMap_le (B := pointBytes) (l := (List.range g.com.T).filter (g.com.Travels · j)) (F := (piece g.com
          (fun j => ((g.came j).getD []).drop (len (g.own j) + len (g.middle j))) · j)) fun _ _ => List.length_take_le ..).trans
          (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (show _ ≤ 128 by simp; omega)))
        simp only [pointBytes] at this; omega
    · rename_i c
      have r24 : g.round ≠ 24 := fun e => c (UScalar.eq_of_val_eq (by omega))
      have same (j) : g.apart j = g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f := by
        unfold Open.apart; rw [if_neg r24, List.append_nil]
      exact (spec_ok _).2 ⟨a3.trans (upTo_congr fun j _ => (same j).symm), fun j hj => by rw [same]; exact (a4 j hj).trans (by norm_num)⟩
  refine spec_bind (Pₘ := fun o : Option coordinator.Late => if g.round < 32 then ∃ l ∈ o, OpenIs l ⟨g.com, g.round + 1, fun _ => none⟩ else o = none) ?_
    fun o ho => (spec_ok _).2 ⟨⟨by simpa [owned] using congrArg List.length p1, ?_, fun j hj => ?_⟩, ?_⟩
  · split
    · rename_i c
      have : g.round < 32 := by scalar_tac
      step as ⟨i, hi⟩
      exact spec_bind (open_spec hU valid i _ _ (by omega) h1 h2) fun l' hl' => (spec_ok _).2 (by
        rw [if_pos this]; exact ⟨l', rfl, by rwa [hi, hr.1] at hl'⟩)
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  · exact decide_eq_decide.2 ⟨fun e => by rw [← hr.1, e, u32], fun e => UScalar.eq_of_val_eq (by omega)⟩
  · exact ec ▸ replies_to ⟨cm1, P, _⟩ p1 j hj (by have := p2 j hj; dsimp only; omega)
  · split_ifs at ho ⊢
    · exact ⟨h1, h2, valid, rfl, ho⟩
    · exact ⟨rfl, ho⟩

theorem close_early (hU : Lawful U) (hr : Runs pl B run) {C k} (h : DeskIs U pl B d (.early C k)) (all : k.owing = []) (c) :
    coordinator.Coordinator.close I d c ⦃ r => let z := (Desk.early C k : Desk ε ω).close calls U En run (Stocks c pl.layout none σ.signers)
      Gives RepliesAre r.1 z.1 ∧ DeskIs U pl B r.2 z.2 ⦄ := by
  have w := hU.1
  have big := usize_big
  have m := early_meets (B := B) hU hr C c false nofun
  unfold coordinator.Coordinator.close
  rw [into_engine, bind_tc_ok]
  refine spec_bind (owing_top w h) fun v hv => ?_
  obtain ⟨h1, h2, valid, hl, e, he, h⟩ := h
  obtain ⟨T2, TN, N128, -⟩ := id valid
  have emp : v.val.isEmpty = true := by simpa [Desk.owing, all, nats] using hv
  simp only [alloc.vec.Vec.is_empty, emp, check_is, if_true, branch_ok, bind_tc_ok, show d.early = _ from he, Desk.close]
  have iff (e k) : CoordinatorIs (·.channel) (fun s ch st fs => EarlyIs U pl B C s ch st fs ∧ ch.party = false) e k ↔
      CoordinatorIs (·.channel) (EarlyIs U pl B C) e k := by
    unfold CoordinatorIs; split <;> simp +contextual
  obtain ⟨s, G, last⟩ := e
  obtain ⟨ch, x, g, last'⟩ := k
  cases G <;> cases g <;> simp only [CoordinatorIs] at h
  · unfold session.Coordinator.close session.Coordinator.owing
    simp only [bind_tc_ok, Wire.check_eq, alloc.vec.Vec.is_empty, LawfulMonad.bind_assoc]
    rw [if_pos (by simp)]
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, residual_engine, Coordinator.close]
    exact (spec_ok _).2 ⟨rfl, h1, h2, valid, hl, _, rfl, trivial⟩
  rename_i G g
  obtain ⟨hG, hp, hc, hq, rfl, hi⟩ := h
  refine spec_bind (close_parted w m hG hp hc hq ⟨hi, by simpa using hq⟩ (hp.trans hi.2.1) all) fun ⟨r, e'⟩ ⟨h3, h4⟩ => ?_
  rw [iff] at h4
  generalize Coordinator.close calls (session calls U En run (Stocks c pl.layout none σ.signers)) ⟨ch, x, some g, last⟩ = z at h3 h4 ⊢
  obtain ⟨z1, k'⟩ := z
  rcases r with t | a <;> rcases z1 with a' | T <;> simp only [Ends] at h3
  swap
  · subst h3
    simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_err, residual_engine]
    exact (spec_ok _).2 ⟨rfl, h1, h2, valid, hl, _, rfl, h4⟩
  obtain ⟨t2, new, cl, pl', part⟩ := h3
  simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_ok]
  refine spec_bind (Pₘ := fun o : Option (session.Coordinator (early.Early E)) × Option coordinator.Late =>
    DeskIs U pl B { d with early := o.1, late := o.2 } (if T.done.isSome then .late ⟨C, 23, fun _ => none⟩ else .early C k')) ?_ fun ⟨o1, o2⟩ ho => ?_
  · have : core.option.Option.is_some t.done = T.done.isSome := by
      revert t2; cases t.done <;> cases T.done <;> simp [core.option.Option.is_some]
    rw [this]
    split
    · exact spec_bind (open_spec hU valid _ _ _ (by rw [upload_val.2.2]; omega) h1 h2) fun l hl' =>
        (spec_ok _).2 ⟨h1, h2, valid, rfl, l, rfl, by rwa [upload_val.2.2] at hl'⟩
    · exact (spec_ok _).2 ⟨h1, h2, valid, hl, _, rfl, h4⟩
  simp only [Std.uncurry_apply_pair]
  unfold coordinator.Coordinator.close_loop
  have cat (j) (hj : j < C.N) : bytes t.replies.common.val ++ (T.reply j).drop t.replies.common.val.length = T.reply j ∧
      ((T.reply j).drop t.replies.common.val.length).length ≤ 2 ^ 60 := by
    obtain ⟨e1, e2⟩ := part j (by omega)
    rw [← e1, List.drop_left' (bytes_length _), bytes_length]; exact ⟨rfl, e2⟩
  refine spec_bind (push_upTo (fun v : alloc.vec.Vec U8 => bytes v.val) (fun j => (T.reply j).drop t.replies.common.val.length) _ rfl
    (fun i it it' s hi e hs => ?_) fun it it' s e => by simp only [coordinator.Coordinator.close_loop.body, e, bind_tc_ok]; rfl) fun P hP => ?_
  · simp only [coordinator.Coordinator.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, session.Replies.impl.private]
    rw [if_pos (by scalar_tac)]
    simp only [LawfulMonad.bind_assoc, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨s', hs'⟩
    exact ⟨_, _, rfl, hs', by rw [hy, deref_val, hx, ← (part i (by omega)).1, List.drop_left' (bytes_length _)]⟩
  unfold session.Replies.impl.common
  rw [if_neg (by scalar_tac), bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun cm hcm => (spec_ok _).2 ⟨⟨by simpa [owned, h2] using congrArg List.length hP, rfl, fun j hj => ?_⟩, ho⟩
  rw [deref_val] at hcm
  have w' : Usize.max = 2 ^ 64 - 1 := w
  refine spec_mono (replies_to ⟨cm, P, false⟩ (F := fun j => (T.reply j).drop t.replies.common.val.length) (h2 ▸ hP) j hj (by
    have := (cat j hj).2
    dsimp only; rw [hcm]; omega)) fun y hy => ?_
  rw [hy, hcm]; exact (cat j hj).1
end Desk

theorem desk_calls (hU : Lawful U) (hp : layout.placement = ok pl) (hr : Runs pl B run) : DeskCalls U pl B run := by
  refine ⟨Desk.start_spec hU hp hr, fun d st h => ⟨Desk.owing_top hU.1 h, Desk.take_top hU h, fun c => ?_⟩⟩
  by_cases all : st.owing = []
  · rcases st with ⟨C, k⟩ | g | _
    · exact Desk.close_early hU hr h all c
    · exact Desk.close_late hU h all c _
    · unfold coordinator.Coordinator.close coordinator.Coordinator.owing
      simp only [Desk.into_engine, h.1, h.2, bind_tc_ok, alloc.vec.Vec.is_empty, Desk.check_is]
      rw [if_pos (by simp)]
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, Desk.residual_engine]
      exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  · unfold coordinator.Coordinator.close
    simp only [Desk.into_engine, bind_tc_ok]
    refine spec_bind (Desk.owing_top hU.1 h) fun v hv => ?_
    have shut : st.close calls U En run (Stocks c pl.layout none σ.signers) = (.error (.Engine .OutOfTurn), st) := by
      rcases st with ⟨C, ch, x, _ | g, last⟩ | g | _
      · exact absurd rfl all
      · simp only [Desk.close, Coordinator.close, if_pos (show g.owing ≠ [] from all)]
      · simp only [Desk.close, if_pos (show g.owing ≠ [] from all)]
      · rfl
    simp only [alloc.vec.Vec.is_empty, Desk.check_is, bind_tc_ok, shut]
    rw [if_neg fun e => all (by rw [← hv]; simpa [nats] using e)]
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
end Refine.GraupelKeygen

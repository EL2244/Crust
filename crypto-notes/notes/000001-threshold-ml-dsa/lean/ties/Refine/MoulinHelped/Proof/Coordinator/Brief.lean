import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Channel.Split
import Refine.MoulinHelped.Proof.Coordinator.Gather
import Refine.MoulinHelped.Proof.Coordinator.Online
import Refine.MoulinHelped.Proof.Coordinator.Signed
import Refine.MoulinHelped.Proof.Short.Round
open Common Refine.Helped.Short Refine.Moulin MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The coordinator's four-round phases -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Helped.Short
open Refine.Helped.Sign (Loaded liveOf muAt)
variable {G : Setup} (X : Tables) (S : List (Party G)) (pub : ℕ → ℕ → Fq) (H0 : Here G) (keep : OutputShares) (terms : Vals) (p : ReadyBatch) (ts : List ℕ) (mu : Bytes)

/-- The coordinator's shares: the sum of the helpers' terms, and 0 for each random value. -/
abbrev coordinatorShares (terms : Vals) : OutputShares := Function.update 0 .part terms
abbrev Four := moulin_helped.coordinator.FourRounds
/-- The coordinator s waits in round r + 1 on the link l, after the step c, and its follower waits in the state H. -/
structure Briefing (r : ℕ) (w : Vals) (H : Here G) (s : Four) (c : Outgoing G OutputShares) (l : Link G) (seen : Seen) : Prop
    extends Sent' X .follower H0 ts mu r s.follower H where
  (near : Near (lively l c) H.l) (brief : l.fast = true) (live : r ≠ 0 → (lively l c).live = H.l.live ∧ H.l.live ≠ 0)
  (set : SetIs s.set.deref H0.l.task S) (own : H.full = ownShare c terms) (shut : (c.step matches .release _) ↔ r = 3)
  (seen : r ≠ 0 → seen.digits = Short.digits p ts w ∧ seen.picks = picked X H0 p ts mu w)
/-- The steps after round r + 1, by the place of the own verdicts. -/
inductive Ahead (w : Vals) : ℕ → (ℕ → Rest G) → Prop
  | one : Ahead w 0 fun a => after1 H0.l.task a p ts mu
  | two : Ahead w 1 fun a => after2 H0.l.task a (liveOf ts (picked X H0 p ts mu w)) (Sign.chosen (picked X H0 p ts mu w))
  | three {x} : Ahead w 2 fun a => after3 H0.l.task a (liveOf ts (picked X H0 p ts mu w)) (Sign.chosen (picked X H0 p ts mu w)) x
/-- Where the coordinator stands in a phase, but for its mark of the end. -/
def Brief (s : Four) : Phase G → Prop
  | .ended => Belongs .follower H0 s.follower
  | .waits c k l _ seen _ => ∃ r w H, Briefing X S H0 terms p ts mu r w H s c l seen ∧
    ((∃ κ a, Ahead X H0 p ts mu w r κ ∧ k = κ a ∧ Short.Stands X .follower pub H0 keep (coordinatorShares terms) p ts mu w s.follower H r (κ #H0.l.task.signers)) ∨
      r = 3 ∧ ∃ u, Short.Lives X .follower pub H0 keep (coordinatorShares terms) p ts mu w u s.follower H)
def Briefs (s : Four) (x : Phase G) : Prop := Brief X S pub H0 keep terms p ts mu s x ∧ s.ended = (x matches .ended)
variable {X S pub H0 keep terms p ts mu} {r : ℕ} {w H s c l seen} {b : moulin_helped.deposit.Ready}

theorem paired_formOf {n : ℕ × ℕ} (h : n.1 ≠ 0 ∨ n.2 ≠ 0) : Paired (Short.formOf n) n := by
  obtain ⟨a, c⟩ := n
  by_cases u : a = 0 <;> by_cases v : c = 0 <;> simp_all [Paired, Short.formOf]
theorem Near.sum {l l' : Link G} (N : Near l l') {s F cs} (e : l'.fields = [.sum s F]) (h : FieldsAre l' cs) : FieldsAre l cs := by
  unfold FieldsAre at *
  rw [N.fields, e] at *
  cases h with | cons a r => cases r; exact .cons ⟨a.route, trivial, N.t ▸ a.senders, N.t ▸ a.entry, N.t ▸ a.targets, N.t ▸ a.given⟩ .nil
theorem lively_live (l : Link G) (H : Here G) (m : Outgoing G OutputShares) (h : ¬ (m.step matches .testValue _) → l.live = H.l.live) :
    (lively l m).live = (H.staged m.step).l.live := by
  unfold lively Here.staged
  generalize m.step = st at *
  cases st <;> first | rfl | exact h (by simp)
/-- The link after a reply, at the coordinator and at its follower, once the next step has left. -/
theorem near_next (h : Briefing X S H0 terms p ts mu r w H s c l seen) (hb : Signer .follower b H0 keep (coordinatorShares terms) p) (r3 : r < 3) (v x) (m m' : Outgoing G OutputShares)
    (e : m'.step = m.step) (g : r = 0 ↔ m.step matches .testValue _) : let H' := sentAs X .follower (coordinatorShares terms) (H.afterAt X ⟨0, 0, 0⟩ x v.common) m'
    let l' := lively (tookAt X (lively l c) v).1 m
    Near l' H'.l ∧ (tookAt X (lively l c) v).1.fast = true ∧ l'.live = H'.l.live := by
  intro H' l'
  obtain ⟨ph, lv, -⟩ := h.phase.after (X := X) hb.past ⟨0, 0, 0⟩ x v.common
  have ph' : InShort H0 ts (r + 1) H' := ph.sent _
  obtain ⟨b1, b2, b3, b4, b5, -, b7⟩ := lively_parts (tookAt X (lively l c) v).1 m
  have sh : (tookAt X (lively l c) v).1.fast = true := (lively_parts l c).2.2.2.2.2.2.trans h.brief
  have N := h.near
  have live : l'.live = H'.l.live := by
    show (lively _ m).live = ((H.afterAt X ⟨0, 0, 0⟩ x v.common).staged m'.step).l.live
    rw [e]
    exact lively_live _ _ m fun u => (h.live (mt g.1 u)).1.trans lv.symm
  have t : l'.task = H'.l.task := b1.trans (N.t.trans (h.phase.t.trans ph'.t.symm))
  have n : l'.n = H'.l.n := b3.trans (by show (lively l c).n + 1 = _; rw [N.n, h.phase.n, ph'.n]; rfl)
  have st : l'.start = H'.l.start := b4.trans (N.start.trans (h.phase.start.trans ph'.start.symm))
  have tr : l'.attempts = H'.l.attempts := b5.trans (N.attempts.trans (h.phase.attempts.trans ph'.attempts.symm))
  refine ⟨⟨t, b2.trans (N.party.trans (h.phase.party.trans ph'.party.symm)), n, st, tr, ?_⟩, sh, live⟩
  have z : H'.l.attempts ≠ 0 := ph'.attempts ▸ h.asked.pos
  have s' : l'.fast = true := b7.trans sh
  simp only [Link.fields, t, n, st, tr, live, if_neg z, s', ph'.brief, if_true]
/-- A turn is a round of the statement, but for the mark of the end. -/
theorem brief_turn {at' ρ} (R : Plan.Committee G ρ #(G.members ρ) (G.minBatch ρ) at') (hρ : H0.l.task.committee = ρ) {m k due accept ms} {y : Words G} {pub : ℕ → Vec 5 Fq}
    (h : Brief X S (fun τ => nth (pub τ)) H0 keep terms p ts (muAt X p m) s (.waits c k l due seen accept))
    (hb : Signer .follower b H0 keep (coordinatorShares terms) p) (hw : Hears H0.l.task ms y) :
    moulin_helped.coordinator.FourRounds.turn (X := X.ext) s b ms ⦃ e =>
      ShortRound X at' (Brief X S (fun τ => nth (pub τ)) H0 keep terms p ts (muAt X p m)) S p pub ts m terms y e (.waits c k l due seen accept) ⦄ := by
  obtain ⟨r, w, H, h, hk⟩ := h
  have N := h.near
  set L := lively l c with eL
  have lt : L.task = H0.l.task := N.t.trans h.phase.t
  have ok' : RoundOk L := N.ok h.flies.ok
  have bl := h.phase.belongs hb.past h.ch
  have r4 : r < 4 := by
    rcases hk with ⟨_, _, a, -⟩ | ⟨rfl, -⟩
    exacts [by cases a <;> decide, by decide]
  set n := sizeAt H0 ts H.l.live r with en
  have pos := h.asked.pos; have h32 := h.asked.le; have l32 := h.phase.live; have kc := hb.count.2
  have nb : (n.1 ≠ 0 ∨ n.2 ≠ 0) ∧ n.1 ≤ 2 ^ 16 ∧ n.2 ≤ 2 ^ 16 ∧ (r = 3 → n.1 = 1280 * H.l.live) := by
    have : 8 * #H0.l.task.signers * H.l.live ≤ 8 * 128 * 32 := Nat.mul_le_mul (by omega) l32
    have lv (u : r ≠ 0) := (h.live u).2
    have p0 : ts.length ≠ 0 := pos
    match r, r4, lv, en with
    | 0, _, _, en => rw [en]; simp only [sizeAt, List.getD_cons_zero]; omega
    | 1, _, lv, en | 2, _, lv, en | 3, _, lv, en => have := lv (by decide); rw [en]; simp only [sizeAt, List.getD_cons_succ, List.getD_cons_zero]; exact ⟨.inl (by omega), by omega, by omega, fun u => by omega⟩
  have e : L.fields = [.sum (L.task.signers.sort (· ≤ ·)) (Short.formOf n)] := by rw [N.fields, h.fields, lt]
  have bt : ∃ S key K, L.task = .batch S key K := let ⟨_, _, _, u⟩ := hb.task; ⟨_, _, _, lt.trans u⟩
  have so : L.task.signers.sort (· ≤ ·) = L.task.partyList.filter (· ∈ L.task.signers) := by
    rw [← among_olds bt L.task.keepers_old]; obtain ⟨_, _, _, u⟩ := bt; rw [u]; rfl
  have mx := ok'.sound.max
  unfold moulin_helped.coordinator.FourRounds.turn
  simp only [channel.Channel.impl.fields, bind_tc_ok]
  refine spec_bind (sums_spec ok' bt L.task.keepers_old e so (paired_formOf nb.1) (by rw [deref_val]; exact N.sum h.fields h.waits.1.fields)
    (N.t ▸ h.ch.group) (lt ▸ h.set) (lt ▸ hw)) fun z hz => ?_
  dsimp only at hz
  by_cases c0 : (ByteBlame.sortMessages { L with task := L.task.among L.task.signers } y (fun j d => (ByteBlame.parts L j d).isSome) S).Nonempty
  · rw [if_pos c0] at hz
    obtain ⟨f, rfl, a⟩ := hz
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back_eq]
    exact (spec_ok _).2 (by unfold ShortRound; exact (if_pos c0).mpr ⟨f, rfl, a at' (lt ▸ hρ ▸ R), bl⟩)
  rw [if_neg c0] at hz
  by_cases c1 : (c.step matches .release _) = true
  all_goals
    obtain ⟨⟨u, u'⟩, rfl, hu, hu'⟩ := hz
    set Z := ((L.task.signers.sort (· ≤ ·)).map (sumsOf L y)).sum with eZ
    obtain ⟨a1, a2⟩ := h.last
    rw [h.own] at a1 a2
    rcases el : s.follower.last with ⟨o1, o2⟩
    rw [el] at a1 a2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, secret_deref_mut, secret_deref, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (own_added (u := u.slice) hu (deref a1)) fun sp hp => spec_bind (own_added (u := u'.slice) hu' (deref a2)) fun sq hq => ?_
    have rd := h.phase.round h.ch
  · obtain rfl := h.shut.1 c1
    obtain ⟨_, _, a, -⟩ | ⟨-, lv, hl⟩ := hk
    · cases a
    rw [if_pos (UScalar.eq_of_val_eq rd)]
    refine spec_bind (brief_signatures (X := X) hb.toLoaded hl.all (hl.count ▸ l32) (sums := alloc.vec.Vec.deref ⟨sp⟩)
      (z := fun k => ((Z + ownShare c terms) k).1) (by rw [← hl.count, ← nb.2.2.2 rfl]; exact deref (v := ⟨sp⟩) hp)) fun g hg => ?_
    simp only [wire.Reply.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    refine (spec_ok _).2 ?_
    unfold ShortRound
    refine (if_neg c0).mpr ((if_pos c1).mpr ⟨_, _, rfl, ?_, rfl, rfl, bl⟩)
    show _ = signatures X p pub ts m seen (fun _ => (1, 0)) fun n => (0, (((Z + ownShare c terms) n).1.val : Fq))
    obtain ⟨s1, s2⟩ := h.seen (by decide)
    rw [signatures_eq X p pub ts m (fun τ y e => pickAt_ball X (s2 ▸ e)), s1, s2, hg, h.digest, ← hl.eq,
      show Sign.takenOf lv (fun _ => (1, 0)) = lv from List.filter_eq_self.2 (by simp)]
  have r3 : r < 3 := by have := mt h.shut.2 c1; omega
  obtain ⟨κ, a, ha, rfl, st⟩ | ⟨rfl, -⟩ := hk
  swap; · omega
  rw [if_neg fun u => by have := congrArg UScalar.val u; simp at this; omega]
  set sum := Z + ownShare c terms with es
  refine spec_bind (side_p.write_spec (s := alloc.vec.Vec.deref ⟨sp⟩) (z := sum) ((holds_in (b := false)).1 (deref (v := ⟨sp⟩) hp)) (by omega)) fun v6 e6 =>
    spec_bind h.ch.group.size_spec fun sz esz => spec_bind (alloc.vec.from_elem_spec _ _ sz (vec_clone _)) fun v7 e7 =>
    spec_bind (side_q.write_spec (s := alloc.vec.Vec.deref ⟨sq⟩) (z := sum) ((holds_in (b := true)).1 (deref (v := ⟨sq⟩) hq)) (by omega)) fun v10 e10 => ?_
  have l6 : v6.val.length ≤ 2 ^ 20 := by rw [← bytes_length, e6, Byte.pack_length]; simp [Form.size, width]; omega
  have l10 : v10.val.length ≤ 2 ^ 20 := by rw [← bytes_length, e10, Byte.pack_length]; simp [Form.size, width]; omega
  refine spec_bind (extend_spec v6 _ (by rw [deref_val]; omega)) fun v11 e11 => ?_
  rw [deref_val] at e11
  have ec : bytes v11.val = briefCommon L sum := by
    rw [e11, bytes_append, e6, e10, ← pack_formOf, briefCommon, e]; simp
  set v : ByteBlame.View G := { common := briefCommon L sum } with ev
  have ho : ReplyIs L.task ⟨v11, v7⟩ v := ⟨ec, by
    show v7.val.map _ = _
    rw [e7.1, esz, N.t]; simp [ev, partyList, List.map_const']⟩
  refine spec_bind (shared_spec ⟨v11, v7⟩ (by show v11.val.length < _; rw [e11, List.length_append]; omega) mx) fun y' hy => ?_
  obtain ⟨x, hx⟩ : ∃ x, L.cut v.common [] = some x := Option.isSome_iff_exists.1 ((cut_one e).2 ⟨(cut_isSome_iff _ _).2
    ⟨[v.common], by simp, .cons ⟨sum, [], by simp [ev, briefCommon, e], rfl⟩ .nil⟩, rfl⟩)
  have n0 := h.phase.ne hb.past
  obtain ⟨⟨d, ch⟩, et, tk, cl, -⟩ := spec_imp_exists (h.ch.take_spec h.flies h.waits n0 y'.deref)
  rw [deref_val, hy, show bytes (wire.Reply.mk v11 v7).common.val = v.common from ec] at tk
  have land : (H.landingAt X x v.common).r.sum = (tookAt X L v).2.1.sum := by
    simp only [tookAt, show v.own L.party = [] from rfl, hx, Option.getD_some, Here.landingAt, Link.common]
  rw [N.cut] at hx
  simp only [Takes, ((cut_isSome ..).1 (Option.isSome_iff_exists.2 ⟨x, hx⟩)).1, true_and, if_true] at tk
  obtain ⟨d, rfl, tk⟩ := tk
  refine spec_bind (step_took ⟨h.toSent', st⟩ hb ⟨et, (tk _ _ hx).1, (tk _ _ hx).2.afterAt n0 ⟨0, 0, 0⟩, cl⟩) ?_
  rintro ⟨e', s'⟩ g
  simp only [uncurry_apply_pair]
  refine spec_mono (P₀ := fun e => ∃ out, ReplyIs L.task out v ∧ match settled X (tookAt X L v).1 (κ a (tookAt X L v).2.1 0) seen with
      | (.send c' k', seen') => e.1 = .Ok (.Reply out) ∧
          Brief X S (fun τ => nth (pub τ)) H0 keep terms p ts (muAt X p m) e.2 (.waits c' k' (tookAt X L v).1 none seen' 0)
      | _ => ∃ u, e.1 = .Ok (.Done u out) ∧ u.val = [] ∧ Brief X S (fun τ => nth (pub τ)) H0 keep terms p ts (muAt X p m) e.2 .ended) ?_ fun e he => by
    unfold ShortRound
    refine (if_neg c0).mpr ((if_neg c1).mpr ?_)
    simp only [(gives_taking _ _).val]
    exact he
  obtain ⟨ph, lv, fu⟩ := h.phase.after (X := X) hb.past ⟨0, 0, 0⟩ x v.common
  have flies {w' m₁ m₂ k₁ seen'} {κ' : ℕ → Rest G} (g : Short.Goes X .follower (fun τ => nth (pub τ)) H0 keep (coordinatorShares terms) p ts (muAt X p m) (r + 1) w'
      (H.afterAt X ⟨0, 0, 0⟩ x v.common) (.send m₂ (κ' #H0.l.task.signers)) (e', s')) (e1 : m₂.step = m₁.step) (e2 : m₂.body = m₁.body) (e3 : ∀ z, m₂.holds z)
      (e4 : r = 0 ↔ m₁.step matches .testValue _) (e5 : (m₁.step matches .release _) ↔ r + 1 = 3)
      (e6 : seen'.digits = Short.digits p ts w' ∧ seen'.picks = picked X H0 p ts (muAt X p m) w')
      (e7 : r + 1 ≠ 3 → Ahead X H0 p ts (muAt X p m) w' (r + 1) κ' ∧ k₁ = κ' a) :
      (match e' with
        | .Ok _ => do
          let n ← moulin_helped.short.Short.impl.live s'
          if n = 0#usize then ok (.Ok (.Done (alloc.vec.Vec.new _) ⟨v11, v7⟩), { s with follower := s' })
          else ok (.Ok (.Reply ⟨v11, v7⟩), { s with follower := s' })
        | .Err a => ok (.Err (.Abort a), { s with follower := s' }) : Result (Turned Four (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ e =>
        ∃ out, ReplyIs L.task out v ∧ e.1 = .Ok (.Reply out) ∧
          Brief X S (fun τ => nth (pub τ)) H0 keep terms p ts (muAt X p m) e.2 (.waits m₁ k₁ (tookAt X L v).1 none seen' 0) ⦄ := by
    obtain ⟨b1, b2, b3⟩ := near_next h hb r3 v x m₁ m₂ e1 e4
    obtain ⟨z, -, g⟩ := g
    have fin {H' u} (hs : Sent' X .follower H0 ts (muAt X p m) (r + 1) s' H')
        (eH : H' = sentAs X .follower (coordinatorShares terms) (H.afterAt X ⟨0, 0, 0⟩ x v.common) m₂)
        (hl : Short.Lives X .follower (fun τ => nth (pub τ)) H0 keep (coordinatorShares terms) p ts (muAt X p m) w' u s' H') :
        s'.live.val ≠ [] ∧ Briefing X S H0 terms p ts (muAt X p m) (r + 1) w' H' { s with follower := s' } m₁ (tookAt X L v).1 seen' := by
      subst eH
      refine ⟨fun c => hl.ne (List.length_eq_zero_iff.1 (hl.all.length_eq.symm.trans (congrArg _ c))), hs, b1, b2,
        fun _ => ⟨b3, hl.count.trans_ne (mt List.length_eq_zero_iff.1 hl.ne)⟩, h.set, ?_, e5, fun _ => e6⟩
      simp only [sentAs, e3, if_true, add_zero, e2, ownShare]
    have done {z} (ez : e' = .Ok z) (ne : s'.live.val ≠ []) (Q) (hQ : Q (.Ok (.Reply ⟨v11, v7⟩), { s with follower := s' })) : (match e' with
        | .Ok _ => do
          let n ← moulin_helped.short.Short.impl.live s'
          if n = 0#usize then ok (.Ok (.Done (alloc.vec.Vec.new _) ⟨v11, v7⟩), { s with follower := s' })
          else ok (.Ok (.Reply ⟨v11, v7⟩), { s with follower := s' })
        | .Err a => ok (.Err (.Abort a), { s with follower := s' }) : Result (Turned Four (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ Q ⦄ := by
      subst ez
      simp only [moulin_helped.short.Short.impl.live, bind_tc_ok]
      rw [if_neg fun c => ne (List.length_eq_zero_iff.1 (by simpa using congrArg (·.val) c))]
      exact (spec_ok _).2 hQ
    split_ifs at g with cl
    · obtain ⟨ez, -, g⟩ := g
      rw [if_pos rfl] at g
      obtain ⟨hs, u, hl⟩ := g
      have r2 : r + 1 = 3 := by
        have := hs.phase.n; have := (ph.sent (X := X) (role := .follower) (o := coordinatorShares terms) m₂).n; omega
      obtain ⟨ne, hB⟩ := fin (r2 ▸ hs) rfl hl
      exact done ez ne _ ⟨_, ho, rfl, _, w', _, hB, .inr ⟨r2, u, hl⟩⟩
    · obtain ⟨ez, hs⟩ := g
      have r2 : r + 1 ≠ 3 := fun c => cl ((hs.phase.last hs.fields).2 c)
      obtain ⟨ah, rfl⟩ := e7 r2
      obtain ⟨u, hl⟩ : ∃ u, Short.Lives X .follower (fun τ => nth (pub τ)) H0 keep (coordinatorShares terms) p ts (muAt X p m) w' u s' _ := by
        have := hs.stands
        generalize κ' _ = K at this
        generalize eq : r + 1 = q at this
        cases this <;> first | omega | exact ⟨_, ‹_›⟩
      obtain ⟨ne, hB⟩ := fin hs.toSent' rfl hl
      exact done ez ne _ ⟨_, ho, rfl, _, w', _, hB, .inl ⟨κ', a, ah, rfl, hs.stands⟩⟩
  cases ha with
  | one =>
    simp only [after1, settled, answered, answer_picks, land, if_true, onPicks, Seen.note] at g ⊢
    by_cases u : liveOf ts (Sign.pickAt X H0.l.task.row p.A (muAt X p m) (Short.digits p ts (tookAt X L v).2.1.sum)) = []
    · rw [if_pos u] at g ⊢
      obtain ⟨⟨z, rfl, -⟩, g1, -, g2⟩ := g
      simp only [moulin_helped.short.Short.impl.live, bind_tc_ok]
      rw [if_pos (UScalar.eq_of_val_eq (by simpa using g2.1))]
      exact (spec_ok _).2 ⟨_, ho, _, rfl, rfl, g1⟩
    · rw [if_neg u] at g ⊢
      exact flies (κ' := fun a => after2 _ a _ _) g rfl rfl (fun _ => trivial) (by simp [second, rowSent]) (by simp [second, rowSent]) ⟨rfl, rfl⟩
        fun _ => ⟨.two, rfl⟩
  | two =>
    simp only [after2, settled, answered, land, Nat.one_ne_zero, if_false] at g ⊢
    exact flies (κ' := fun a => after3 _ a _ _ _) g rfl rfl (fun _ => trivial) (by simp [third, rowSent]) (by simp [third, rowSent]) (h.seen (by decide))
      fun _ => ⟨.three, rfl⟩
  | three =>
    simp only [after3, settled, answered, land, OfNat.ofNat_ne_zero, if_false] at g ⊢
    exact flies (κ' := fun _ _ _ => .fail) g rfl rfl (fun _ k hk => absurd hk.2 (Nat.mod_lt _ kc.1).ne) (by simp [fourth, rowSent]) (by simp [fourth, rowSent])
      (h.seen (by decide)) fun c => absurd rfl c
end Refine.Helped.Coordinator

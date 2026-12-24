import Refine.ChainRelay.Proof.RoundAsk
import Refine.ChainRelay.Proof.RoundSurvey
/-! One whole round in the code. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

theorem marks_onWant (l : List (ℕ × ℕ)) (k w : ℕ) (f : Spec.Want → Spec.Want) (s : Spec.State) :
    l.foldl (fun t g => t.mark g.1 k) (s.onWant w f) = (l.foldl (fun t g => t.mark g.1 k) s).onWant w f := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih => exact ih (s.mark g.1 k)
theorem onWant_onWant (s : Spec.State) (w : ℕ) (f g : Spec.Want → Spec.Want) :
    (s.onWant w f).onWant w g = s.onWant w fun x => g (f x) := by
  simp only [Spec.State.onWant, List.modify_modify_eq]; rfl
theorem close_facts (C : Spec.Conf) (s : Spec.State) (now w : ℕ) :
    (Spec.close C s now w).wants.length = s.wants.length ∧ (Spec.close C s now w).waiting = s.waiting ∧
    (Spec.close C s now w).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.close C s now w).actions = s.actions := by
  obtain ⟨a, b⟩ := marks_facts (s.want w).given (max s.step 1) s
  exact ⟨by simp [Spec.close, Spec.State.onWant, a.wants], a.waiting, a.votes, b⟩

variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem close_loop_spec (h : Rep LI HI C r s) (given : alloc.vec.Vec (U32 × core.time.Duration))
    (hg : ∀ g ∈ given.val, g.1.val < s.peers.length) : core.Relay.close_loop LI HI ⟨0#usize, given.len⟩ r given ⦃ x =>
      Rep LI HI C x ((given.val.map fun g => (g.1.val, g.2.nanos)).foldl (fun t g => t.mark g.1 (max s.step 1)) s) ⦄ := by
  unfold core.Relay.close_loop
  refine index_loop _ (fun k (x : core.Relay L H) => Rep LI HI C x
    (((given.val.map fun g => (g.1.val, g.2.nanos)).take k).foldl (fun t g => t.mark g.1 (max s.step 1)) s))
    _ _ _ _ (by simp) h ?_ ?_
  · intro j it it' x hj e hx
    have hj : j.val < given.val.length := by simpa using hj
    have kp := (marks_facts ((given.val.map fun g => (g.1.val, g.2.nanos)).take j.val) (max s.step 1) s).1
    have hp := hg _ (List.getElem_mem hj)
    rw [take_fold _ _ _ (by simpa using hj), List.getElem_map]
    simp only [core.Relay.close_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj]
    generalize given.val[j.val] = g at hp ⊢
    obtain ⟨p, d⟩ := g
    simp only [uncurry_apply_pair]
    step with max64 as ⟨m, hm⟩
    step with mark_spec hx p (kp.peers ▸ hp) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rwa [hm, ← step_eq hx, kp.step] at hy
  · intro it it' x e hx
    simp only [core.Relay.close_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩

theorem close_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.close LI HI r now w ⦃ x => Rep LI HI C x (Spec.close C s now.nanos w.val) ⦄ := by
  have hw' : w.val < r.wants.val.length := by rwa [← wants_len h]
  have ew := h.want hw'
  have ok := want_ok fine w.val
  have hw2 : ∀ y, w.val < (r.wants.set w y).val.length := fun y => by simpa using hw'
  unfold core.Relay.close
  simp only [idxm _ _ hw', idxm _ _ (hw2 _), bind_tc_ok, uncurry_apply_pair, set_set, get_set, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.is_empty]
  generalize r.wants.val[w.val] = x at ew ⊢
  have first : ∃ y, (if x.given.val.isEmpty then Result.ok (r.wants.set w { x with given := alloc.vec.Vec.new _ })
      else Result.ok (r.wants.set w { x with given := alloc.vec.Vec.new _, reach := 0#usize, asked := alloc.vec.Vec.new _ })) =
      Result.ok (r.wants.set w y) ∧ toWant y = (fun x : Spec.Want =>
        { (if x.given = [] then x else { x with reach := 0, asked := [] }) with given := [] }) (s.want w.val) := by
    rw [ew]
    by_cases c : x.given.val = []
    · exact ⟨_, by rw [if_pos (by simp [c])], by simp [toWant, c]⟩
    · exact ⟨_, by rw [if_neg (by simp [c])], by simp [toWant, c, nats]⟩
  obtain ⟨y, e, hy⟩ := first
  rw [e, bind_tc_ok]
  have h1 := h.onWant hw' (alloc.vec.Vec.set_val_eq r.wants w y)
    (fun x => { (if x.given = [] then x else { x with reach := 0, asked := [] }) with given := [] }) hy
  have hg : ∀ g ∈ x.given.val, g.1.val < s.peers.length := fun g hg =>
    (ok.2.2.2.2.2.1 (g.1.val, g.2.nanos) (by rw [ew]; exact List.mem_map_of_mem hg)).trans_le fine.peers.1
  step with close_loop_spec h1 x.given hg as ⟨r1, h2⟩
  step as ⟨d, hd⟩
  rw [marks_onWant] at h2
  have hw3 : w.val < r1.wants.val.length := by
    rw [← wants_len h2]; simp only [Spec.State.onWant, List.length_modify]; rw [(marks_facts ..).1.wants]; exact hw
  simp only [idxm' _ _ hw3, bind_tc_ok, uncurry_apply_pair, spec_ok]
  have h3 := h2.onWant hw3 (alloc.vec.Vec.set_val_eq r1.wants w { r1.wants.val[w.val] with due := some d })
    (fun x => { x with due := some (Spec.after now.nanos C.timeout) }) (by
      rw [h2.want hw3, timeout_eq h2, ← after_eq, ← hd]; rfl)
  rw [onWant_onWant] at h3
  rw [Spec.close, ew]
  exact h3

theorem give_again_spec (h : Rep LI HI C r s) (hn : C.n ≤ s.peers.length) (x : core.Want) (hx : (toWant x).Ok C)
    (again : Slice (Usize × Slice U8)) (ha : s.actions.length + again.val.length < 2 ^ 63)
    (hk : ∀ e ∈ again.val, e.1.val < x.offers.val.length) : core.Relay.give_again LI HI r x again ⦃ y =>
      Rep LI HI C y.1 ((again.val.map toGiven).foldl Spec.giveAgain (s, toWant x)).1 ∧
      toWant y.2 = ((again.val.map toGiven).foldl Spec.giveAgain (s, toWant x)).2 ⦄ := by
  have hm := usize_max h.fixed.words
  unfold core.Relay.give_again core.Relay.give_again_loop
  refine index_loop _ (fun k (y : core.Relay L H × core.Want) =>
    Rep LI HI C y.1 (((again.val.map toGiven).take k).foldl Spec.giveAgain (s, toWant x)).1 ∧
    toWant y.2 = (((again.val.map toGiven).take k).foldl Spec.giveAgain (s, toWant x)).2) _ _ _ _ (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro j it it' ⟨r1, x1⟩ hj e ⟨h1, h2⟩
    have hj : j.val < again.val.length := by simpa using hj
    obtain ⟨a1, a2, a3, a4, -⟩ := @again_facts C ((again.val.map toGiven).take j.val) s (toWant x)
    have hk := hk _ (List.getElem_mem hj)
    rw [take_fold _ _ _ (by simpa using hj), List.getElem_map]
    generalize ((again.val.map toGiven).take j.val).foldl Spec.giveAgain (s, toWant x) = z at *
    obtain ⟨t, y⟩ := z
    dsimp only at h1 h2 a1 a2 a3 a4
    subst h2
    simp only [core.Relay.give_again_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ _ hj]
    generalize again.val[j.val] = g at hk ⊢
    obtain ⟨k, m⟩ := g
    have hk : k.val < x1.offers.val.length := by simp [toWant] at a3; exact a3 ▸ hk
    have ok := offer_ok (a4 hx) (k := k.val) (by simpa [toWant] using hk)
    simp only [uncurry_apply_pair, idx _ _ hk, idxm _ _ hk, bind_tc_ok, bytes.bytes.Bytes.Insts.CoreCloneClone.clone,
      Spec.giveAgain, toGiven]
    rw [toWant_offer x1 hk] at ok ⊢
    step with mark_spec h1 _ (a1.peers ▸ ok.1.trans_le hn) as ⟨r2, h2⟩
    step as ⟨c, hc⟩
    have : r2.actions.val.length < Usize.max := by
      rw [← actions_len h2]; simp only [List.length_take, List.length_map] at a2
      show t.actions.length < _; omega
    step as ⟨acts, hacts⟩
    refine ⟨_, rfl, ⟨h2.fixed, ?_⟩, ?_⟩
    · rw [step_eq h1, show (toOffer x1.offers.val[k.val]).peer = x1.offers.val[k.val].peer.val from rfl, ← h2.state]
      simp only [toState, Spec.State.emit, Spec.State.count, hacts, toCounts, hc, List.map_append, List.map_cons,
        List.map_nil, toAction]
    · rw [toWant, onOffer_eq x1 hk _ (fun o => { o with fresh := false }) rfl]; rfl
  · rintro it it' ⟨r1, x1⟩ e ⟨h1, h2⟩
    simp only [core.Relay.give_again_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    exact ⟨_, rfl, h1, h2⟩

theorem rest_spec (x : core.Want) : core.Want.rest x ⦃ y => toWant y = (toWant x).rest ∧ y.offers = x.offers ⦄ := by
  unfold core.Want.rest
  simp only [iter_eq, bind_tc_ok]
  have a := any_spec' core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool () (·.running)
    (alloc.vec.Vec.deref x.offers) fun _ _ => rfl
  step with a as ⟨b, _, hb⟩
  have : (toWant x).offers.any (·.running) = b := by rw [hb, deref_val, toWant, List.any_map]; rfl
  rw [Spec.Want.rest, this]
  cases b <;> exact (spec_ok _).2 ⟨rfl, rfl⟩

variable [Ext]
theorem give_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (ha : s.actions.length < 2 ^ 63) (w : Usize)
    (hw : w.val < s.wants.length) (x : core.Want) (hx : (toWant x).Ok C) (k : Usize) (hk : k.val < x.offers.val.length)
    (m : Slice U8) (up : Spec.Rising { s with wants := s.wants.set w.val (toWant x) }) :
    core.Relay.give LI HI r now w x k m ⦃ y => Rep LI HI C y (Spec.deliver C
      (Spec.State.count { s with wants := s.wants.set w.val ((toWant x).onOffer k.val fun o => { o with fresh := false }) }
        fun c => { c with rebuilt := Spec.plus c.rebuilt 1 }) now.nanos ((toWant x).offer k.val).peer m.val) ⦄ := by
  have hw' : w.val < r.wants.val.length := by rwa [← wants_len h]
  unfold core.Relay.give
  simp only [idx _ _ hk, idxm _ _ hk, idxm _ _ hw', bind_tc_ok, uncurry_apply_pair]
  step as ⟨c, hc⟩
  rw [toWant_offer x hk]
  have ok := (ok_setWant fine w.val (ok_onOffer hx k.val (f := fun o => { o with fresh := false })
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).count fun c => { c with rebuilt := Spec.plus c.rebuilt 1 }
  refine deliver_spec now ?_ ok (up.of (by simp [Spec.State.count, List.map_set, Spec.Want.onOffer])) ha x.offers.val[k.val].peer m
  refine ⟨h.fixed, ?_⟩
  rw [← h.state]
  simp only [toState, Spec.State.count, toCounts, hc, alloc.vec.Vec.set_val_eq, List.map_set]
  rw [toWant, onOffer_eq x hk _ (fun o => { o with fresh := false }) rfl]; rfl

theorem search_spec (h : Rep LI HI C r s) (hv : Few s) (hn : C.n ≤ s.peers.length) (w : Usize)
    (hw : w.val < s.wants.length) (x : core.Want) (hx : (toWant x).Ok C) (order : Slice core.Rank)
    (hl : order.val.length ≤ 2 ^ 16) (ha : s.actions.length + order.val.length < 2 ^ 63)
    (ho : ∀ e ∈ order.val, e.offer.val < x.offers.val.length) (salt : Slice U8) (hs : salt.val.length ≤ 16) :
    core.Relay.search LI HI r now w x order salt ⦃ y =>
      let z := if order.val.map toRank = [] then (toWant x).rest else toWant x
      let u := Spec.round C now.nanos salt.val (Spec.plus z.reach 1) ((order.val.map toRank).map (·.2)) 0 0 0 (s, z)
      Rep LI HI C y { u.1 with wants := u.1.wants.set w.val u.2 } ⦄ := by
  unfold core.Relay.search
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  have first : (if decide (order.length = 0) then core.Want.rest x else Result.ok x) ⦃ y => y.offers = x.offers ∧
      toWant y = if order.val.map toRank = [] then (toWant x).rest else toWant x ⦄ := by
    by_cases c : order.val = []
    · simp only [Slice.length, c, List.length_nil, decide_true, if_true, List.map_nil]
      exact spec_mono (rest_spec x) fun y hy => ⟨hy.2, hy.1⟩
    · simp [c]
  step with first as ⟨x1, e1, e2⟩
  rw [← e2, List.map_map]
  have hx1 : (toWant x1).Ok C := by rw [e2]; split; exacts [hx.rest, hx]
  step with round_spec now h hv hn x1 hx1 order hl ha (e1 ▸ ho) salt hs as ⟨r1, x2, h1, h2⟩
  have hw' : w.val < r1.wants.val.length := by rw [← wants_len h1, (round_facts ..).1.wants]; exact hw
  simp only [idxm' _ _ hw', bind_tc_ok, uncurry_apply_pair, spec_ok]
  have := setWant h1 (alloc.vec.Vec.set_val_eq r1.wants w x2)
  rw [h2] at this
  exact this

omit [Ext] in
/-- A round from the survey on. -/
def finish (C : Spec.Conf) (now w : ℕ) (salt : Spec.Bytes) (secret : ℕ) (u : Spec.State) (x : Spec.Want) : Spec.State :=
  let v := Spec.survey C u x secret
  let (s₃, y) := v.again.foldl Spec.giveAgain (u, x)
  match v.rebuilt with
  | some (k, m) =>
    let s₄ := { s₃ with wants := s₃.wants.set w (y.onOffer k fun o => { o with fresh := false }) }
    Spec.deliver C (s₄.count fun c => { c with rebuilt := Spec.plus c.rebuilt 1 }) now (y.offer k).peer m
  | none =>
    let z := if v.order = [] then y.rest else y
    let (s₄, u) := Spec.round C now salt (Spec.plus z.reach 1) (v.order.map (·.2)) 0 0 0 (s₃, z)
    { s₄ with wants := s₄.wants.set w u }
omit [Ext] in
theorem pursue_eq (C : Spec.Conf) (s : Spec.State) (now w : ℕ) : Spec.pursue C s now w =
    finish C now w (Spec.draw C (Spec.close C s now w).stepped).1 (Spec.draw C (Spec.close C s now w).stepped).2
      (Spec.opening C s now w).1 (Spec.opening C s now w).2 := rfl

theorem finish_spec {u : Spec.State} (h3 : Rep LI HI C r u) (ok3 : Spec.Ok C u) (a3 : u.actions.length < 2 ^ 62)
    (f3 : Few u) (w : Usize) (w3 : w.val < u.wants.length) (y : core.Want) (ox' : (toWant y).Ok C) (salt : Slice U8)
    (hs : salt.val.length ≤ 16) (secret : U64) (up : Spec.Rising { u with wants := u.wants.set w.val (toWant y) }) :
    (do let (survey, self3) ← core.Relay.survey LI HI r y secret
        let (self4, want1) ← core.Relay.give_again LI HI self3 y (alloc.vec.Vec.deref survey.again)
        match survey.rebuilt with
        | none => core.Relay.search LI HI self4 now w want1 (alloc.vec.Vec.deref survey.order) salt
        | some p =>
          let (k, message) := p
          core.Relay.give LI HI self4 now w want1 k message) ⦃ x =>
      Rep LI HI C x (finish C now.nanos w.val salt.val secret.val u (toWant y)) ⦄ := by
  have h := h3
  unfold finish
  dsimp only
  step with survey_spec h3 ok3 y ox' secret as ⟨v, r3, hv', h4⟩
  have wi := within_survey (C := C) (s := u) (toWant y) secret.val
  rw [← hv'] at wi ⊢
  have hl : y.offers.val.length ≤ 2 ^ 16 := by simpa [toWant] using ox'.offers_le.1.trans h.fixed.fits.n.2
  have cnt : v.order.val.length + v.again.val.length ≤ y.offers.val.length := by simpa [toSurvey, toWant] using wi.count
  step with give_again_spec h4 ok3.peers.1 y ox' (alloc.vec.Vec.deref v.again) (by rw [deref_val]; omega) (fun g hg => by
    simpa [toWant, toGiven] using wi.again (toGiven g) (List.mem_map_of_mem (deref_val v.again ▸ hg))) as ⟨r4, y1, h5, ey⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := @again_facts C (v.again.val.map toGiven) u (toWant y)
  obtain ⟨g6, g7⟩ := Spec.again_slots (v.again.val.map toGiven) (u, toWant y)
  rw [deref_val] at h5 ey
  rw [show (toSurvey v).again = v.again.val.map toGiven from rfl]
  generalize (v.again.val.map toGiven).foldl Spec.giveAgain (u, toWant y) = z at *
  obtain ⟨u1, y2⟩ := z
  dsimp only at h5 ey g1 g2 g3 g4 g5 g6 g7 ⊢
  subst ey
  have hy1 : y1.offers.val.length = y.offers.val.length := by simpa [toWant] using g3
  simp only [List.length_map] at g2
  rw [show (toSurvey v).rebuilt = v.rebuilt.map toGiven from rfl]
  cases er : v.rebuilt with
  | none =>
    refine spec_mono (search_spec now h5 (g1.few f3) (g1.peers ▸ ok3.peers.1) w (g1.wants ▸ w3) y1 (g4 ox') _
      (by rw [deref_val]; omega) (by rw [deref_val]; omega) (fun e he => ?_) salt hs) fun x hx => ?_
    · rw [hy1]; simpa [toWant, toRank] using wi.order (toRank e) (List.mem_map_of_mem (deref_val v.order ▸ he))
    · rw [deref_val] at hx; exact hx
  | some p =>
    obtain ⟨k, m⟩ := p
    refine give_spec now h5 (g5 ok3) (by omega) w (g1.wants ▸ w3) y1 (g4 ox') k ?_ m
      (up.of (by simp [List.map_set, g6, g7]))
    rw [hy1]; simpa [toWant, toGiven] using wi.rebuilt (toGiven (k, m)) (by simp [toSurvey, er])

theorem pursue_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 62) (hv : Few s)
    (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.pursue LI HI r now w ⦃ x => Rep LI HI C x (Spec.pursue C s now.nanos w.val) ⦄ := by
  unfold core.Relay.pursue
  rw [pursue_eq, Spec.opening]
  obtain ⟨c1, -, c3, c4⟩ := close_facts C s now.nanos w.val
  have ok1 := (fine.close (now := now.nanos) w.val).stepped
  step with close_spec now h fine w hw as ⟨r1, h1⟩
  obtain ⟨⟨⟨salt, secret⟩, r2⟩, e, hd, h2⟩ := spec_imp_exists (draw_spec h1)
  dsimp only at hd h2 ⊢
  have hs : salt.val.length ≤ 16 := by
    rw [show salt.val = _ from congrArg Prod.fst hd]; simp [Spec.draw]
  have f1 : Few (Spec.close C s now.nanos w.val).stepped := few_of c3 hv
  have a1 : (Spec.close C s now.nanos w.val).stepped.actions.length < 2 ^ 62 := c4 ▸ ha
  have w1 : w.val < (Spec.close C s now.nanos w.val).stepped.wants.length := c1 ▸ hw
  have u1 : Spec.Rising (Spec.close C s now.nanos w.val).stepped := up.close (C := C) now.nanos w.val
  generalize (Spec.close C s now.nanos w.val).stepped = t at *
  have hw' : w.val < r2.wants.val.length := by rwa [← wants_len h2]
  simp only [e, bind_tc_ok, uncurry_apply_pair, idx' _ _ hw', idxm' _ _ hw', ← hd, lift]
  have ox := want_ok ok1 w.val
  have sx : (t.want w.val).slot = (t.want w.val).slot := rfl
  conv at sx => lhs; rw [h2.want hw']
  rw [h2.want hw'] at ox ⊢
  generalize r2.wants.val[w.val] = x at ox sx ⊢
  step as ⟨empty, hempty⟩
  step with umax as ⟨reach, hreach⟩
  have h3 := setWant h2 (alloc.vec.Vec.set_val_eq r2.wants w empty)
  rw [hempty] at h3
  have : (core.option.Option.unwrap_or x.parked 0#usize).val = (toWant x).parked.getD 0 := by
    unfold toWant; cases x.parked <;> rfl
  rw [← this, show (toWant x).reach = x.reach.val from rfl, ← hreach]
  exact finish_spec now h3 (ok_setWant ok1 w.val (ok_empty (toSlot x.slot))) a1 f1 w (by simpa using w1)
    { x with reach := reach, began := now, parked := none } ox salt hs secret (u1.set rfl sx)

omit [Ext] in
theorem deliver_facts (C : Spec.Conf) (s : Spec.State) (now : ℕ) {p : ℕ} (hp : p < s.peers.length) (m : Spec.Bytes) :
    (Spec.deliver C s now p m).wants.length = s.wants.length ∧ (Spec.deliver C s now p m).waiting = s.waiting ∧
    (Spec.deliver C s now p m).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.deliver C s now p m).actions.length = s.actions.length + 1 := by
  have e : s.admit p = s := by simp [Spec.State.admit, Nat.sub_eq_zero_of_le hp]
  unfold Spec.deliver
  rw [e]
  dsimp only
  split
  · simp [Spec.State.emit]
  · split
    · exact ⟨rfl, rfl, (keeps_mark s _ _).votes, by simp [Spec.State.emit, Spec.State.mark, Spec.State.onPeer]⟩
    · simp [Spec.State.emit, Spec.State.onWant]

omit [Ext] in
theorem pursue_frame (f : C.Fits) (fine : Spec.Ok C s) (t w : ℕ) :
    (Spec.pursue C s t w).wants.length = s.wants.length ∧ (Spec.pursue C s t w).waiting = s.waiting ∧
    (Spec.pursue C s t w).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.pursue C s t w).actions.length ≤ s.actions.length + 2 ^ 18 := by
  obtain ⟨c1, c2, c3, c4⟩ := close_facts C s t w
  have ok1 := (fine.close (now := t) w).stepped
  have ox : (Spec.opening C s t w).2.Ok C := want_ok ok1 w
  have o1 : (Spec.opening C s t w).1.wants.length = s.wants.length := by simpa [Spec.opening, Spec.State.stepped] using c1
  have o2 : (Spec.opening C s t w).1.waiting = s.waiting := c2
  have o3 : (Spec.opening C s t w).1.peers.map (·.votes.length) = s.peers.map (·.votes.length) := c3
  have o4 : (Spec.opening C s t w).1.actions = s.actions := c4
  have o5 : C.n ≤ (Spec.opening C s t w).1.peers.length := ok1.peers.1
  rw [pursue_eq]
  generalize Spec.draw C _ = d
  generalize Spec.opening C s t w = z at *
  obtain ⟨u, x⟩ := z
  dsimp only at *
  have wi := within_survey (C := C) (s := u) x d.2
  have hl := ox.offers_le.1.trans f.n.2
  unfold finish
  dsimp only
  generalize Spec.survey C u x d.2 = v at *
  obtain ⟨g1, g2, g3, g4, -⟩ := @again_facts C v.again u x
  have cnt := wi.count
  generalize v.again.foldl Spec.giveAgain (u, x) = z at *
  obtain ⟨u1, y⟩ := z
  dsimp only at *
  split
  · rename_i k m e
    have hk : k < y.offers.length := g3 ▸ wi.rebuilt (k, m) e
    obtain ⟨d1, d2, d3, d4⟩ := deliver_facts C (Spec.State.count
      { u1 with wants := u1.wants.set w (y.onOffer k fun o => { o with fresh := false }) }
      fun c => { c with rebuilt := Spec.plus c.rebuilt 1 }) t ((offer_ok (g4 ox) hk).1.trans_le (g1.peers ▸ o5)) m
    refine ⟨d1.trans ?_, d2.trans (g1.waiting.trans o2), d3.trans (g1.votes.trans o3), d4.trans_le ?_⟩
    · simp [Spec.State.count, g1.wants, o1]
    · show u1.actions.length + 1 ≤ _; rw [g2, o4]; omega
  · obtain ⟨r1, r2⟩ := @round_facts C t d.1 (Spec.plus (if v.order = [] then y.rest else y).reach 1) (v.order.map (·.2))
      0 0 0 u1 (if v.order = [] then y.rest else y)
    refine ⟨?_, r1.waiting.trans (g1.waiting.trans o2), r1.votes.trans (g1.votes.trans o3), r2.trans ?_⟩
    · simp only [List.length_set]; rw [r1.wants, g1.wants, o1]
    · rw [g2, o4, List.length_map]; omega

end Refine.ChainRelay.Round

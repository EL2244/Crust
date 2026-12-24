import Refine.ChainRelay.Spec.Runs
/-! # A step reads no action

Actions that wait to be taken change nothing in a step but its own list of actions, which they lead. -/
namespace Refine.ChainRelay.Spec
variable (a : List Action) (C : Conf) (s : State) (now : ℕ)

/-- The state s with the actions a before its own. -/
def pre : State := { s with actions := a ++ s.actions }

theorem mk_pre f h r o rp k w e fa c ou wa p st t g x co :
    State.mk f h r o rp k w e fa c ou wa p st t g (a ++ x) co = pre a ⟨f, h, r, o, rp, k, w, e, fa, c, ou, wa, p, st, t, g, x, co⟩ := (rfl)

theorem pre_fields : (pre a s).finalized = s.finalized ∧ (pre a s).held = s.held ∧ (pre a s).reached = s.reached ∧
    (pre a s).owed = s.owed ∧ (pre a s).replay = s.replay ∧ (pre a s).kept = s.kept ∧
    (pre a s).waiting = s.waiting ∧ (pre a s).earned = s.earned ∧ (pre a s).freeAt = s.freeAt ∧
    (pre a s).cycle = s.cycle ∧ (pre a s).outer = s.outer ∧ (pre a s).wants = s.wants ∧
    (pre a s).peers = s.peers ∧ (pre a s).step = s.step ∧ (pre a s).turn = s.turn ∧
    (pre a s).goals = s.goals ∧ (pre a s).counts = s.counts ∧
    (pre a s).actions = a ++ s.actions := by
  simp only [pre, and_self]

/-! ## What a step reads -/

theorem pre_peer : (pre a s).peer = s.peer := (rfl)
theorem pre_want : (pre a s).want = s.want := (rfl)
theorem pre_ask : (pre a s).ask = s.ask := (rfl)
theorem pre_holds : (pre a s).holds = s.holds := (rfl)
theorem pre_wanted : (pre a s).wanted = s.wanted := (rfl)
theorem draw_pre : draw C (pre a s) = draw C s := (rfl)
theorem owes_pre : owes (pre a s) = owes s := (rfl)
theorem passed_pre : passed (pre a s) = passed s := (rfl)
theorem announcers_pre : announcers (pre a s) = announcers s := (rfl)
theorem recall_pre : recall C (pre a s) = recall C s := (rfl)
theorem lowest_pre : lowest (pre a s) = lowest s := (rfl)
theorem cycleOf_pre : cycleOf C (pre a s) = cycleOf C s := (rfl)
theorem next_pre : next C (pre a s) = next C s := (rfl)
theorem credit_pre : credit C (pre a s) = credit C s := (rfl)
theorem pays_pre : pays C (pre a s) = pays C s := (rfl)
theorem sends_pre : sends C (pre a s) = sends C s := (rfl)
theorem keptFor_pre : keptFor (pre a s) = keptFor s := (rfl)
theorem awaited_pre : awaited (pre a s) = awaited s := (rfl)
theorem part_pre : part (pre a s) = part s := (rfl)
theorem openAsk_pre : openAsk (pre a s) = openAsk s := (rfl)
theorem better_pre : better C (pre a s) = better C s := (rfl)
theorem due_pre : due (pre a s) = due s := (rfl)
theorem canPin_pre : canPin C (pre a s) = canPin C s := (rfl)
theorem lacking_pre : lacking C (pre a s) = lacking C s := (rfl)
theorem survey_pre : survey C (pre a s) = survey C s := (rfl)
theorem scan_pre : scan (pre a s) = scan s := (rfl)
theorem gather_pre subject len l sent : gather C (pre a s) subject len l sent = gather C s subject len l sent := by
  induction l generalizing sent with
  | nil => rfl
  | cons x rest ih => obtain ⟨j, _ | _⟩ := x <;> simp only [gather, ih, part_pre]

/-! ## What a step writes -/

theorem onPeer_pre p f : (pre a s).onPeer p f = pre a (s.onPeer p f) := (rfl)
theorem onWant_pre p f : (pre a s).onWant p f = pre a (s.onWant p f) := (rfl)
theorem count_pre f : (pre a s).count f = pre a (s.count f) := (rfl)
theorem admit_pre p : (pre a s).admit p = pre a (s.admit p) := (rfl)
theorem mark_pre p n : (pre a s).mark p n = pre a (s.mark p n) := (rfl)
theorem stepped_pre : (pre a s).stepped = pre a s.stepped := (rfl)
theorem emit_pre x : (pre a s).emit x = pre a (s.emit x) := by
  simp only [State.emit, pre, List.append_assoc]
theorem ite_pre (c : Prop) [Decidable c] (t : State) : (if c then pre a s else pre a t) = pre a (if c then s else t) := by
  split <;> rfl
theorem foldl_pre {α : Type} {f : State → α → State} (h : ∀ t x, f (pre a t) x = pre a (f t x)) (l : List α) :
    l.foldl f (pre a s) = pre a (l.foldl f s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, h, ih, List.foldl_cons]
theorem marks_pre (l : List (ℕ × ℕ)) n :
    l.foldl (fun t g => t.mark g.1 n) (pre a s) = pre a (l.foldl (fun t g => t.mark g.1 n) s) :=
  foldl_pre a s (fun _ _ => rfl) l

theorem refuse_pre p d : refuse (pre a s) p d = pre a (refuse s p d) := by simp only [refuse, emit_pre, count_pre]
theorem drained_pre : drained C (pre a s) now = pre a (drained C s now) := by
  simp only [drained, pre_fields, mk_pre a, ite_pre]
theorem reach_pre v : reach C (pre a s) now v = pre a (reach C s now v) := by
  unfold reach; rw [← ite_pre, ← ite_pre]; rfl
theorem replay_pre : replay (pre a s) = pre a (replay s) := by
  simp only [replay, pre, List.append_assoc]; rfl
theorem unplayed_pre p m : unplayed (pre a s) now p m = pre a (unplayed s now p m) := by
  simp only [unplayed, pre_peer]; split <;> rfl
theorem thank_pre x m : thank C (pre a s) x m = pre a (thank C s x m) := by
  simp only [thank, pre_fields]; split <;> rfl
theorem markHeld_pre x : markHeld (pre a s) x = pre a (markHeld s x) := by
  simp only [markHeld, pre_fields, pre_holds, mk_pre a, ite_pre]
theorem expire_pre : expire C (pre a s) now = pre a (expire C s now) := (rfl)
theorem announce_pre k : announce C (pre a s) now k = pre a (announce C s now k) := by
  simp only [announce, pre_fields, List.append_assoc, mk_pre a, expire_pre]
theorem broadcast_pre m : (broadcast C (pre a s) now m).2 = pre a (broadcast C s now m).2 := by
  simp only [broadcast, passed_pre, thank_pre, markHeld_pre, reach_pre, ite_pre, recall_pre, announcers_pre, count_pre,
    pre_fields, mk_pre a, announce_pre]
  split
  · rfl
  split_ifs <;> first | rfl | (split <;> rfl)
theorem remember_pre p v : remember C (pre a s) now p v = pre a (remember C s now p v) := (rfl)
theorem readVote_pre p m : readVote C (pre a s) now p m = pre a (readVote C s now p m) := by
  simp only [readVote, pre_peer, reach_pre, ite_pre, pre_holds, remember_pre, pre_fields]
  split
  · rfl
  split_ifs <;> first | rfl | (split <;> rfl)
theorem vote_pre p m : vote C (pre a s) now p m = pre a (vote C s now p m) := by
  simp only [vote, heardOf, onPeer_pre, ite_pre, readVote_pre]
theorem turnAway_pre i : turnAway C (pre a s) now i = pre a (turnAway C s now i) := by
  simp only [turnAway, pre_fields, mk_pre a, drained_pre, refuse_pre]; rfl
theorem queue_pre x : queue C (pre a s) now x = pre a (queue C s now x) := by
  simp only [queue, pre_fields, mk_pre a, lowest_pre, turnAway_pre, ite_pre]
  split <;> rfl
theorem asked_pre p d t h : asked C (pre a s) now p d t h = (asked C s now p d t h).map id (pre a) := by
  simp only [asked, pre_fields, mk_pre a, refuse_pre, stepped_pre, queue_pre, draw_pre, ite_pre]
  split
  · rfl
  split
  · rfl
  split <;> rfl
theorem charge_pre k p n : charge C (pre a s) k p n = pre a (charge C s k p n) := (rfl)
theorem answer_pre i : answer C (pre a s) now i = pre a (answer C s now i) := by
  simp only [answer, pre_fields, List.append_assoc, mk_pre a, ite_pre, drained_pre, refuse_pre, charge_pre, onPeer_pre,
    pre_ask, keptFor_pre, sends_pre, cycleOf_pre]
  split <;> rfl
theorem serveOne_pre : serveOne C (pre a s) now = pre a (serveOne C s now) := by
  simp only [serveOne, next_pre, answer_pre]; split <;> rfl
theorem serve_pre : serve C (pre a s) now = pre a (serve C s now) :=
  (Function.Semiconj.iterate_right (f := pre a) (fun t => (serveOne_pre a C t now).symm) s.waiting.length s).symm

theorem deliver_pre p m : deliver C (pre a s) now p m = pre a (deliver C s now p m) := by
  simp only [deliver, admit_pre, pre_peer, pre_wanted, pre_want, mark_pre, onWant_pre, ite_pre, pre_fields]
  split <;> exact emit_pre ..
theorem block_pre p b : block C (pre a s) now p b = pre a (block C s now p b) := by
  simp only [block, admit_pre, onPeer_pre, pre_fields, mk_pre a, drained_pre, ite_pre]
theorem join_pre x : join (pre a s) x = (join s x).map id (pre a) := by
  simp only [join, pre_wanted]; split <;> rfl
theorem withdraw_pre p x : withdraw (pre a s) p x = pre a (withdraw s p x) := by
  simp only [withdraw, onPeer_pre, pre_wanted, pre_want, pre_fields, mk_pre a, marks_pre, onWant_pre, ite_pre]
  split <;> rfl
theorem trim_pre p : trim C (pre a s) p = pre a (trim C s p) :=
  foldl_pre a s (fun t x => withdraw_pre a t p x) _
theorem announced_pre p j f d : announced C (pre a s) now p j f d = (announced C s now p j f d).map id (pre a) := by
  simp only [announced, onPeer_pre, pre_fields, mk_pre a, drained_pre]
  split
  · rfl
  split
  · rfl
  split <;> simp only [pre_holds, join_pre, Prod.map_fst, Prod.map_snd, id, onWant_pre, onPeer_pre, trim_pre] <;>
    split <;> rfl
theorem failed_pre p d : failed (pre a s) now p d = pre a (failed s now p d) := by
  simp only [failed, openAsk_pre, onWant_pre, pre_want, mark_pre, pre_fields, ite_pre]
  split <;> rfl
theorem filled_pre p d t : filled C (pre a s) now p d t = (filled C s now p d t).map id (pre a) := by
  simp only [filled, openAsk_pre, onWant_pre, pre_want, failed_pre, gather_pre, count_pre, deliver_pre]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl
theorem heed_pre p : heed C (pre a s) now p = pre a (heed C s now p) := by
  simp only [heed, pre_fields, mk_pre a, onPeer_pre, emit_pre, pre_peer]
  split <;> rfl
theorem receive_pre p m : receive C (pre a s) now p m = pre a (receive C s now p m) := by
  simp only [receive, deliver_pre, admit_pre, pre_peer, announced_pre, asked_pre, filled_pre, failed_pre, Prod.map_fst,
    Prod.map_snd, id, heed_pre, ite_pre]
  rcases Message.decode m C.size C.payload with _ | _ | _ | _ | _ <;>
    simp only [Prod.map_fst, Prod.map_snd, id, count_pre, ite_pre]

theorem close_pre w : close C (pre a s) now w = pre a (close C s now w) := by
  simp only [close, marks_pre, pre_want, pre_fields, onWant_pre]
theorem park_pre w : park C (pre a s) now w = (park C s now w).map id (pre a) := by
  simp only [park, better_pre, pre_want, onWant_pre, ite_pre, close_pre]
  split
  · rfl
  split <;> rfl
theorem foldl_pre₂ {α β : Type} {f : β × State → α → β × State}
    (h : ∀ b t x, f (b, pre a t) x = (f (b, t) x).map id (pre a)) (l : List α) (b : β) :
    l.foldl f (b, pre a s) = (l.foldl f (b, s)).map id (pre a) := by
  induction l generalizing s b with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, h, List.foldl_cons]; exact ih _ _
theorem parkDue_pre : parkDue C (pre a s) now = (parkDue C s now).map id (pre a) :=
  foldl_pre₂ a s (fun b t x => by simp only [park_pre]; rfl) _ _
theorem markLate_pre : markLate C (pre a s) now = pre a (markLate C s now) := (rfl)
theorem pin_pre j p : pin C (pre a s) now j p = pre a (pin C s now j p) := by
  simp only [pin, pre_peer, canPin_pre, onPeer_pre, ite_pre]; split <;> rfl
theorem claim_pre j t l : claim C now j t l (pre a s) = (claim C now j t l s).map id (Prod.map id (pre a)) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [claim, pin_pre, ih, canPin_pre, part_pre]; rfl
theorem ask_pre t x k : ask C (pre a s) now t x k = (ask C s now t x k).map (pre a) id := by
  simp only [ask, claim_pre, Prod.map_fst, Prod.map_snd, id, emit_pre, count_pre, onPeer_pre]; rfl
theorem round_pre t w l c g m x :
    round C now t w l c g m (pre a s, x) = (round C now t w l c g m (s, x)).map (pre a) id := by
  induction l generalizing s c g m x with
  | nil => rfl
  | cons k l ih =>
    simp only [round, lacking_pre, ask_pre]
    split
    · rfl
    · exact ih ..
theorem again_pre (l : List (ℕ × Bytes)) x :
    l.foldl giveAgain (pre a s, x) = (l.foldl giveAgain (s, x)).map (pre a) id := by
  induction l generalizing s x with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons, giveAgain, mark_pre, count_pre, emit_pre, pre_fields]; exact ih ..
theorem pursue_pre w : pursue C (pre a s) now w = pre a (pursue C s now w) := by
  simp only [pursue, close_pre, stepped_pre, draw_pre, pre_want, pre_fields, mk_pre a, survey_pre, again_pre, Prod.map_fst,
    Prod.map_snd, id, count_pre, deliver_pre, round_pre]
  split <;> rfl
theorem askInTurn_pre b w k : askInTurn C (pre a s) now b w k = pre a (askInTurn C s now b w k) := by
  simp only [askInTurn, stepped_pre, draw_pre, pre_want, pre_fields, mk_pre a, ask_pre, Prod.map_fst, Prod.map_snd, id,
    onPeer_pre]
theorem halfTurn_pre b : halfTurn C (pre a s) now b = pre a (halfTurn C s now b) := by
  simp only [halfTurn, scan_pre, askInTurn_pre]; split <;> rfl
theorem takeTurn_pre : takeTurn C (pre a s) now = pre a (takeTurn C s now) := by
  simp only [takeTurn, halfTurn_pre]; rfl
theorem search_pre : search C (pre a s) now = pre a (search C s now) := by
  have h₁ t l := foldl_pre a t (f := (pursue C · now)) (fun t x => pursue_pre a C t now x) l
  have h₂ t l := foldl_pre a t (f := fun t w => if better C t now w = none then pursue C t now w else t)
    (fun t x => by simp only [better_pre, pursue_pre, ite_pre]) l
  simp only [search, due_pre, markLate_pre, ite_pre, parkDue_pre, Prod.map_fst, Prod.map_snd, id, h₁, h₂, pre_fields,
    takeTurn_pre, replay_pre, expire_pre]

/-- A step on a state with further actions in front gives the same state with these actions in front. -/
theorem step_pre (e : Event) : step C (pre a s) e = pre a (step C s e) := by
  cases e with
  | broadcast now m => exact broadcast_pre a C s now m
  | vote now p m => exact vote_pre a C s now p m
  | receive now p m => exact receive_pre a C s now p m
  | block now p b => exact block_pre a C s now p b
  | unplayed now p m => exact unplayed_pre a s now p m
  | tick now => simp only [step, tick, search_pre, serve_pre]
  | counts => rfl

end Refine.ChainRelay.Spec

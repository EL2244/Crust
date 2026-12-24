import MoulinMajority.Sealed.Adaptive.Keys.Same.Statement
import MoulinMajority.Sealed.Adaptive.Same.Proof.Maps
/-! # The steps of key runs, translated -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {β β' : Type} {D : MoulinMajority.Sealed.Wire (G.static C)} {W : Gear G}

/-! ## Inner steps -/
abbrev upStored (z : Option (MoulinMajority.KeyInfo × Vals)) : Option (KeyInfo × Vals) := z.map fun y => (y.1.up, y.2)
abbrev upMoved (y : MoulinMajority.Sealed.Keys.Moved (G.static C)) : Moved G := (upOut y.1, upMemory y.2.1, upStored y.2.2)
theorem asking_same {f : β → β'} (own) (p : MoulinMajority.PostCommit (G.static C) β) :
    Carries id (fun _ y => y) (fun y => (upPost f y.1, upStored y.2)) (MoulinMajority.Sealed.Keys.asking own p) (asking (upShares own) (upPost f p)) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact (ih ()).map fun _ => by dsimp only; rw [shares_down_up]; rfl
    | _ => exact (answered_same _).bind fun y => ih y
  | _ => exact .pure rfl
variable (i : Party G) (t : MoulinMajority.Task (G.static C)) (m : MoulinMajority.Sessions.Memory (G.static C))
theorem onward_same (a p) {a' p' m'} (ha : upPhase a = a') (hp : upPost (Option.map (·.up)) p = p') (hm : upMemory m = m') :
    AlikeCode upMoved (MoulinMajority.Sealed.Keys.onward t m a p) (onward t.up m' a' p') := by
  subst ha hp hm
  refine ((asking_same a.own p).via (z := upNeed) (w := downNeed) (h' := fun z => call (Need.ora z)) fun z => ⟨rfl⟩).bind fun y => ?_
  refine (send_same t true a shares_down_up y.1).bind fun _ => .pure ?_
  simp only [upMoved, upMemory, up_phases]; rfl
theorem dealt_same : AlikeCode upBoth (MoulinMajority.Sealed.Keys.dealt i t) (dealt i t.up) := by
  unfold MoulinMajority.Sealed.Keys.dealt dealt
  have s (j out) : AlikeCode (fun (y : MoulinMajority.PairStreams) (u : Use) => y u.down) (call (MoulinMajority.Sessions.Need.stream t j out)) (call (Need.stream t.up j out)) :=
    .ask (MoulinMajority.Sessions.Need.stream t j out) fun y => funext fun u => congrArg y (use_up_down u)
  refine Carries.bind (g := fun v j => upPair (v j)) (.each fun j => (s j true).bind fun _ => (s j false).bind fun _ => by exact .pure rfl) fun keys => ?_
  have := send_same (h := (·.up)) (e := PartyState.down C) (q := id) (R' := fun _ : Empty => Unit) (r := fun _ => id) (f := MoulinMajority.PrepResult.up) t false
    (⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ : MoulinMajority.Sessions.Batch (G.static C)) state_down_up
    (match t.plan.party t i with | .send _ k => k {} 0 | p => p)
  rw [up_plan, ← up_party]
  refine Carries.bind (g := fun y => (upOut y.1, upBatch y.2)) (Eq.mp ?_ this) fun _ => .pure rfl
  congr 2
theorem entered_same (v rid w a κ) : AlikeCode upMoved (MoulinMajority.Sealed.Keys.entered i t m v rid w a κ) (entered i t.up (upMemory m) v rid w (upBatch a) κ.up) := by
  have out : κ.up.out i (upBatch a).own + Pi.single .pad (padOver i t.up.parties (upBatch a).own.streams .online) =
      upShares (κ.out i a.own + Pi.single .pad (MoulinMajority.padOver (G := G.static C) i t.parties a.own.streams .online)) := by
    rw [show Output.pad = MoulinMajority.Output.pad.up from rfl, up_single, show Use.online = MoulinMajority.Use.online.up from rfl, up_padOver]
    simp only [upBatch, MoulinMajority.Run.up, MoulinMajority.PrepResult.up, state_down_up, up_parties]; rfl
  unfold MoulinMajority.Sealed.Keys.entered entered
  dsimp only
  rw [out]
  cases t with
  | keygen ρ =>
    refine onward_same _ _ _ _ ?_ (steps_map (up_keygenFinish ..) fun _ => rfl) rfl
    rw [show Output.wideMask = MoulinMajority.Output.wideMask.up from rfl, up_single]; rfl
  | batch => exact .pure rfl
  | reshare S key ρ =>
    refine onward_same _ _ _ _ ?_ (steps_map (up_resharing ..) fun _ => rfl) rfl
    simp only [upPhase, MoulinMajority.Run.up, List.map_nil, Option.map_none]
    congr 1
    funext x
    by_cases u : i ∈ S <;> cases x <;> simp [upShares, Output.down, u]
theorem replied_same (v rid w) (r : MoulinMajority.Broadcast (G.static C)) (handed tags) :
    AlikeCode upMoved (MoulinMajority.Sealed.Keys.replied i t m v rid w r handed tags) (replied i t.up (upMemory m) v rid w r.up handed tags) := by
  unfold MoulinMajority.Sealed.Keys.replied replied
  rw [show (upMemory m).phases 0 = (m.phases 0).map upPhase from rfl, show (upMemory m).batch = m.batch.map upBatch from rfl]
  rcases m.phases 0 with _ | a
  · rcases m.batch with _ | a
    · exact .pure rfl
    refine (hear_same t false a r handed tags).bind fun o => ?_
    rcases o with _ | o | p
    · exact .pure rfl
    · exact .pure rfl
    have n : (upBatch a).transcript.past.length = a.transcript.past.length := List.length_map _
    simp only [Option.map_some, Sum.map_inr, n, up_receives]
    cases p with
    | done κ => exact entered_same i t m v rid w _ κ
    | _ => exact (send_same _ false _ state_down_up _).map fun _ => rfl
  · refine (hear_same t true a r handed tags).bind fun o => ?_
    rcases o with _ | o | p
    exacts [.pure rfl, .pure rfl, onward_same t m _ p rfl rfl rfl]

/-! ## Processes -/
abbrev AlikeActs (f : β → β') (p : MoulinMajority.Sealed.Keys.Acts (G.static C) β) (p' : Acts G β') : Prop := Carries MoulinMajority.Sealed.Keys.Wish.up downWish f p p'
abbrev upResult (y : MoulinMajority.Sealed.Keys.Result (G.static C)) : Result G := y.map fun z => (z.1.up, z.2.1.up, z.2.2.map upRecord)
theorem old_same (κ : MoulinMajority.Sealed.Keys.Ring (G.static C)) {f : β → β'} {p p'} (h : AlikeSteps f p p') : AlikeActs f (MoulinMajority.Sealed.Keys.old κ p) (old (upRing κ) p') := h.via fun _ => ⟨rfl⟩
theorem up_everyone : everyone t.up = MoulinMajority.Sealed.Keys.everyone t := by cases t <;> rfl
theorem up_mates : mates i t.up = MoulinMajority.Sealed.Keys.mates i t := by cases t <;> rfl
theorem up_tagging (d) : tagging t.up d = MoulinMajority.Sealed.Keys.tagging t d := by cases t; exacts [rfl, up_taggers _ d, rfl]
theorem up_keyIn : keyIn t.up = (MoulinMajority.Sealed.Keys.keyIn t).map (·.up) := by cases t <;> rfl
variable (a : MoulinMajority.Sealed.Keys.Seat (G.static C))
theorem seat_needs (u v) (x : MoulinMajority.Sessions.Need (G.static C)) : AlikeActs id (a.needs i u v x) (downNeed x <$> a.up.needs i u v (upNeed x)) := by
  cases x <;> exact ⟨rfl⟩
theorem greet_same (nonces cts list) : AlikeActs upResult (a.greet i nonces cts list) (a.up.greet i nonces cts list) := by
  unfold MoulinMajority.Sealed.Keys.Seat.greet Seat.greet
  dsimp only
  rw [show a.up.proc.t = a.proc.t.up from rfl, up_mates, up_everyone]
  refine .next ⟨rfl⟩ fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => .next ⟨rfl⟩ fun rid => .next ⟨rfl⟩ fun th => ?_
  have ring : (fun j => if j ∈ MoulinMajority.Sealed.Keys.mates i a.proc.t then
      some (if i < j then (a.proc.t.up, a.up.sent j, cts j) else (a.proc.t.up, cts j, a.up.sent j)) else a.up.ring j) =
      upRing fun j => if j ∈ MoulinMajority.Sealed.Keys.mates i a.proc.t then some (if i < j then (a.proc.t, a.sent j, cts j) else (a.proc.t, cts j, a.sent j)) else a.ring j :=
    funext fun j => by rw [upRing]; split_ifs <;> rfl
  rw [ring]
  refine ((dealt_same i a.proc.t).via (seat_needs i ⟨{ a.proc with rid := rid, first := th, th := th }, _, a.share, a.sent⟩ th th)).bind fun y => .pure ?_
  obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := y <;> rfl
variable (h : Matches (MoulinMajority.Sealed.Keys.formOf D) (formOf W))
include h
theorem seat_reply (r handed tags sum list) : AlikeActs upResult (a.reply i D r handed tags sum list) (a.up.reply W i r.up handed tags sum list) := by
  unfold MoulinMajority.Sealed.Keys.Seat.reply Seat.reply
  refine .next ⟨rfl⟩ fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  rw [show a.up.proc.depth = a.proc.depth from up_depth _, show a.up.proc.t = a.proc.t.up from rfl, up_tagging]
  refine Carries.fork (g := id) .rfl (.pure rfl) (by cases sum; exacts [.pure rfl, ⟨rfl⟩]) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  refine .next ⟨rfl⟩ fun th => Carries.fork (g := id) (and_congr (by cases a.proc.t <;> rfl) (up_commits _ ▸ .rfl)) ⟨rfl⟩ (.pure rfl) fun w => ?_
  refine ((replied_same i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (seat_needs i a a.proc.th th)).bind fun y => ?_
  obtain ⟨⟨w, u⟩, m, z⟩ := y
  cases w with
  | sent b =>
    let p := { a.proc with th := th, past := r :: a.proc.past, memory := m }
    have d := up_depth p
    have s := up_bytes p i h b 0 u
    have (l l' : Bool) (e : l = l') : AlikeActs id (MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want (.close .view th (MoulinMajority.Sealed.Keys.tagging a.proc.t p.depth) l
        (p.bytes i (MoulinMajority.Sealed.Keys.formOf D) b 0 u)))) (old a.up.ring (want (.close .view th (tagging a.proc.t.up p.up.depth) l' (p.up.bytes i (formOf W) b.up 0 u)))) := by
      subst e; rw [s, d, up_tagging]; exact ⟨rfl⟩
    have l {x x' : Prop} (e : x ↔ x') : (x ∧ i ∉ a.proc.t.receivers ∧ p.depth = 5) ↔ (x' ∧ i ∉ a.proc.t.up.receivers ∧ p.up.depth = 5) := by rw [d, up_receivers, e]
    refine (this _ _ (decide_eq_decide.2 (l ?_))).bind fun _ => .pure ?_
    · dsimp only; cases a.proc.t <;> rfl
    · refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
      · refine congrArg (fun x => ({ a.up with proc := { p.up with live := x } } : Seat G)) (decide_eq_decide.2 (l ?_).not)
        dsimp only; cases a.proc.t <;> rfl
      · rcases z with _ | z
        · rfl
        · exact congrArg (fun x => some (z.1.up, z.2, x)) (funext fun j => apply_ite (Option.map upHandle) ..)
  | _ => exact .pure rfl
theorem seat_take (armed x) : AlikeActs upResult (a.take i D armed x) (a.up.take W i (armed.map upRequest) x.up) := by
  cases x with
  | layer x =>
    refine Carries.ite (by rw [show a.up.proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl) (fun _ => ?_) fun _ => ?_
    · have l : (keyIn a.up.proc.t).toList.map (i, ·, a.up.share) = upKept (C := C) ((MoulinMajority.Sealed.Keys.keyIn a.proc.t).toList.map (i, ·, a.share)) := by
        rw [show a.up.proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl
      rw [l]
      exact (old_same a.ring (take_same a.proc i _ h armed x)).map fun y => by cases y <;> rfl
    · cases x with
      | reply r u v w y => exact .ite (up_waits a.proc ▸ .rfl) (fun _ => seat_reply i a h ..) fun _ => .pure rfl
      | _ => exact .pure rfl
  | greet u c l =>
    refine .ite (and_congr .rfl (and_congr (up_depth a.proc ▸ .rfl) ?_)) (fun _ => greet_same ..) fun _ => .pure rfl
    rw [show a.up.proc.t = a.proc.t.up from rfl]; cases a.proc.t <;> rfl
omit h
theorem up_seats (d : MoulinMajority.Sealed.Keys.Desk (G.static C)) (p o) :
    (fun n => (update d.procs p o n).map (·.up)) = update d.up.procs p (o.map (·.up)) := by
  funext n; by_cases c : n = p
  · subst c; simp
  · simp [update_of_ne c, MoulinMajority.Sealed.Keys.Desk.up]
theorem up_lookup (l : List (MoulinMajority.Sealed.Keys.Record (G.static C))) (key : MoulinMajority.KeyInfo) :
    (l.map upRecord).lookup key.up = (l.lookup key).map fun y => (y.1, upRing y.2) :=
  lookup_up key_up_inj (fun y : Vals × MoulinMajority.Sealed.Keys.Ring (G.static C) => (y.1, upRing y.2)) key l
theorem up_holds (d : MoulinMajority.Sealed.Keys.Desk (G.static C)) : d.up.holds i t.up = (d.holds i t).map fun y => (y.1, upRing y.2) := by
  unfold Desk.holds MoulinMajority.Sealed.Keys.Desk.holds
  rw [up_parties, up_keyIn]
  split_ifs
  · cases MoulinMajority.Sealed.Keys.keyIn t
    exacts [rfl, up_lookup ..]
  · rfl
include h
theorem step_same' (d : MoulinMajority.Sealed.Keys.Desk (G.static C)) (x) : AlikeActs (fun y => (y.1.up, y.2.up)) (d.step i D x) (d.up.step W i (upInput x)) := by
  rcases x with x | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, x⟩
  · cases x <;> exact .pure rfl
  · simp only [MoulinMajority.Sealed.Keys.Desk.step, upInput, Sum.map_inr, MoulinMajority.Sealed.Keys.Order.up, Desk.step, up_holds]
    generalize MoulinMajority.Sealed.Keys.Desk.holds (G := G.static C) i d t = o
    rcases o with _ | y
    · exact .pure rfl
    simp only [Option.map_some, up_mates, up_everyone, up_ok]
    refine Carries.ite (and_congr (by simp [MoulinMajority.Sealed.Keys.Desk.up]) .rfl) (fun _ => .next ⟨rfl⟩ fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .pure ?_)
      fun _ => .pure rfl
    simp only [MoulinMajority.Sealed.Keys.Desk.up, up_seats]; rfl
  · refine .pure (Prod.ext rfl ?_)
    show MoulinMajority.Sealed.Keys.Desk.up (if _ then _ else _) = if _ then _ else _
    rw [apply_ite MoulinMajority.Sealed.Keys.Desk.up]
    refine ite_congr (by simp [MoulinMajority.Sealed.Keys.Desk.up]) (fun _ => ?_) fun _ => rfl
    simp only [MoulinMajority.Sealed.Keys.Desk.up, up_seats]
  · simp only [MoulinMajority.Sealed.Keys.Desk.step, upInput, Sum.map_inr, MoulinMajority.Sealed.Keys.Order.up, Desk.step, show d.up.procs p = (d.procs p).map (·.up) from rfl]
    rcases d.procs p with _ | a
    · exact .pure rfl
    refine (seat_take i a h d.armed x).bind fun y => ?_
    rcases y with _ | ⟨w, b, z⟩
    · exact .pure rfl
    refine .pure ?_
    have e : b.up.proc.depth = b.proc.depth := up_depth _
    simp only [MoulinMajority.Sealed.Keys.Said.up, MoulinMajority.Sealed.Keys.Desk.up, up_seats, e, apply_ite (Option.map _), List.map_append]
    cases z <;> rfl
omit h

/-! ## Answers -/
theorem key_same (spare j) (o : Option (MoulinMajority.Sealed.Keys.Handle (G.static C))) :
    keyOf W i spare j (o.map upHandle) = (MoulinMajority.Sealed.Keys.keyOf i spare j o).via (rendered W) := by cases o <;> rfl
theorem up_peers (x : MoulinMajority.Sealed.Want (G.static C)) : peers i x.up = MoulinMajority.Sealed.Keys.peers i x := by cases x <;> rfl
theorem lift_same {p : Prog (MoulinMajority.Sealed.Oracle (G.static C)) (MoulinMajority.Sealed.Oracle.Ans _) β} {p'} (e : Carries upOracle downOracle id p p') :
    (p'.via fun z => .ask (.inl (.inl z)) .ret : Real G β) = (p.via fun z => (.ask (.inl (.inl z)) .ret : MoulinMajority.Sealed.Keys.Real _ _)).via (rendered W) := by
  rw [e.out]; clear e
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext fun _ => ih _)
theorem wish_same (spare hedge) (x : MoulinMajority.Sealed.Keys.Wish (G.static C)) : downWish x <$> x.up.real W i spare hedge = (x.real i spare hedge).via (rendered W) := by
  cases x with
  | old κ x =>
    have l (l : List (Party G)) : (l.mapM fun j => (j, ·) <$> keyOf W i spare j (upRing κ j)) =
        (l.mapM fun j => (j, ·) <$> MoulinMajority.Sealed.Keys.keyOf i spare j (κ j)).via (rendered W) := by
      induction l with
      | nil => rfl
      | cons j l ih => rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, Hop.via_map, ← key_same, ih]; exact congrArg _ (funext fun _ => by rw [Hop.via_bind]; rfl)
    simp only [MoulinMajority.Sealed.Keys.Wish.up, Wish.real, MoulinMajority.Sealed.Keys.Wish.real, up_peers, l, Hop.via_bind]
    refine (_root_.map_bind ..).trans (congrArg _ (funext fun k => ?_))
    rw [← lift_same (real_same i _ hedge x), Hop.via_map]; rfl
  | flow j o rid out =>
    simp only [MoulinMajority.Sealed.Keys.Wish.up, Wish.real, MoulinMajority.Sealed.Keys.Wish.real, key_same, Hop.via_bind]
    refine (_root_.map_bind ..).trans (congrArg _ (funext fun k => ?_))
    cases out <;> rfl
  | _ => rfl
theorem serve_same (p : MoulinMajority.Sealed.Keys.Real (G.static C) β) (b) : (p.via (rendered W)).serve (Purse.use W i) (upPurse b) =
    (fun y => (y.1, upPurse y.2)) <$> (p.serve (MoulinMajority.Sealed.Keys.RealKem.Purse.use W.K i) b).via (called W) := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun _ => ih _ b)
  | ask x k ih => rcases x with (_ | _ | _ | _ | _) | _ | _ <;> first | exact ih _ ⟨b.seed, b.pk, _⟩ | exact congrArg (Prog.ask _) (funext fun _ => ih _ b)
theorem sameSteps_holds : SameSteps := fun G C D W h => by
  refine ⟨rfl, fun i d x => (step_same' i h d x).out, wish_same, fun _ x _ => by cases x <;> exact ⟨_, _, rfl, rfl⟩, fun i n x s =>
    ⟨(fun y => (y.1.1, (s.1.1, y.1.2), y.2)) <$> ((s.1.2.step i D x).via (MoulinMajority.Sealed.Keys.Wish.real i s.1.1.1 s.1.1.2)).serve (MoulinMajority.Sealed.Keys.RealKem.Purse.use W.K i) s.2,
      congrArg onOracles (by rw [Functor.map_map]), congrArg onOracles ?_⟩, fun _ _ k m σ => ?_⟩
  swap
  · show Prog.via _ _ = Prog.via _ (Prog.via _ _)
    rw [via_via]; rfl
  have : (s.1.2.up.step W i (upInput x)).via (Wish.real W i s.1.1.1 s.1.1.2) = (fun y => (y.1.up, y.2.up)) <$>
      ((s.1.2.step i D x).via (MoulinMajority.Sealed.Keys.Wish.real i s.1.1.1 s.1.1.2)).via (rendered W) := by
    rw [(step_same' i h s.1.2 x).out, carried, Hop.via_map, via_via, via_via]
    exact congrArg (_ <$> Prog.via · _) (funext fun y => (Hop.via_map ..).trans ((congrArg _ (bind_pure _)).trans (wish_same ..)))
  simp only [running, this, serve_map, serve_same, Hop.via_map, Functor.map_map]

/-! ## Inverses -/
variable (C)
def downHandle (h : Handle G) : MoulinMajority.Sealed.Keys.Handle (G.static C) := (h.1.down C, h.2)
def downRing (κ : Ring G) : MoulinMajority.Sealed.Keys.Ring (G.static C) := fun j => (κ j).map (downHandle C)
def Wish.down : Wish G → MoulinMajority.Sealed.Keys.Wish (G.static C)
  | .old κ x => .old (downRing C κ) (x.down C) | .cts c => .cts c | .send s t j => .send s (t.down C) j
  | .flow j h rid out => .flow j (h.map (downHandle C)) rid out | .wide s th => .wide s th
def Given.down : Given G → MoulinMajority.Sealed.Keys.Given (G.static C) | .layer x => .layer (x.down C) | .greet u c l => .greet u c l
def Order.down : Order G → MoulinMajority.Sealed.Keys.Order (G.static C)
  | .start p t s => .start p (t.down C) s | .copy p p' => .copy p p' | .give p x => .give p (x.down C)
def Said.down (y : Said G) : MoulinMajority.Sealed.Keys.Said (G.static C) := ⟨y.word.down C, y.cts, y.mark.map fun z => (z.1.down C, z.2), y.stored.map (·.down)⟩
/-- The code on the static side. -/
def Gear.down (W : Gear G) : MoulinMajority.Sealed.Wire (G.static C) := ((formOf W).down C (.ret ((), fun _ => false))).wire
variable {C}
theorem gear_matches (W : Gear G) : Matches (MoulinMajority.Sealed.Keys.formOf (W.down C)) (formOf W) := ⟨fun l => by cases l <;> rfl, fun _ _ _ _ => rfl⟩
@[simp] theorem handle_down_up (x : MoulinMajority.Sealed.Keys.Handle (G.static C)) : downHandle C (upHandle x) = x := by simp [downHandle, upHandle]
@[simp] theorem handle_up_down (x : Handle G) : upHandle (downHandle C x) = x := by simp [downHandle, upHandle]
@[simp] theorem ring_down_up (x : MoulinMajority.Sealed.Keys.Ring (G.static C)) : downRing C (upRing x) = x := funext fun j => by simp [downRing, upRing, comp_def]
@[simp] theorem ring_up_down (x : Ring G) : upRing (downRing C x) = x := funext fun j => by simp [downRing, upRing, comp_def]
theorem oneToOne_holds : OneToOne := fun G C => by
  have one := Sealed.oneToOne_holds G C Unit
  refine ⟨bijective_iff_has_inverse.2 ⟨(·.down C), fun x => ?_, fun x => ?_⟩, fun x => ?_,
    bijective_iff_has_inverse.2 ⟨Sum.map (downCommand C) (·.down C), fun x => ?_, fun x => ?_⟩, bijective_iff_has_inverse.2 ⟨(·.down C), fun x => ?_, fun x => ?_⟩,
    bijective_iff_has_inverse.2 ⟨fun b => ⟨b.seed, b.pk, b.made⟩, fun _ => rfl, fun _ => rfl⟩, fun W => ⟨_, gear_matches W⟩, fun D K head inj =>
      ⟨⟨((MoulinMajority.Sealed.Keys.formOf D).up (.ret ((), fun _ => false))).wire, K, head, inj⟩, rfl, rfl, fun l => by cases l <;> rfl, (matches_up _ (.ret ((), fun _ => false))).code⟩⟩
  · cases x <;> simp [Wish.down, MoulinMajority.Sealed.Keys.Wish.up, comp_def]
  · cases x <;> simp [Wish.down, MoulinMajority.Sealed.Keys.Wish.up, comp_def]
  · cases x with
    | old _ x => exact one.2.2.2.1 x
    | flow => exact point_bijective (C := C) (.streams 0 ‹_› ‹_›)
    | _ => exact bijective_id
  · rcases x with x | _ | _ | ⟨_, _ | _⟩ <;> simp [upInput, Order.down, MoulinMajority.Sealed.Keys.Order.up, Given.down, MoulinMajority.Sealed.Keys.Given.up]
  · rcases x with x | _ | _ | ⟨_, _ | _⟩ <;> simp [upInput, Order.down, MoulinMajority.Sealed.Keys.Order.up, Given.down, MoulinMajority.Sealed.Keys.Given.up]
  · simp [Said.down, MoulinMajority.Sealed.Keys.Said.up, comp_def]
  · simp [Said.down, MoulinMajority.Sealed.Keys.Said.up, comp_def]
end MoulinMajority.Adaptive.Sealed.Keys

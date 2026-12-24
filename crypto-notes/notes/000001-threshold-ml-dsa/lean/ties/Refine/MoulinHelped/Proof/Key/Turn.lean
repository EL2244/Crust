import Refine.MoulinHelped.Proof.Channel.Take
import Refine.MoulinHelped.Proof.Key.Closing
import Refine.MoulinHelped.Proof.Key.Late
import Refine.MoulinHelped.Proof.Task.Spec
open Common MoulinHelped
/-! # One round of key generation, for a party and for the coordinator's follower -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} (X : Tables) (role : Role)

/-- The code waits for the reply to the last message of H. -/
structure Waiting' (s : keygen.KeyGen) (H : Here G) : Prop where
  (waits : Waits X role s.ch H) (flies : Flies role H) (back : role = .live → H.ReadsBack X) (start : H.l.start = 0)
def Ended (s : keygen.KeyGen) : Prop := Closed s.ch ∧ (s.ch.round.val = 23 → Spare s)
/-- The reply y passes the tests of the channel with the pieces x. -/
def Passes (H : Here G) (y : Bytes × Bytes) (x : Cut G) : Prop :=
  if role = .live then H.testAt X y.1 y.2 = .ok x else y.2 = [] ∧ ∃ p, H.l.cut y.1 p = some x
abbrev Turned := core.result.Result (moulin_majority.Step committee.Share) Abort × keygen.KeyGen
/-- The message of the body b has left in H, and At holds. -/
def Sends (H : Here G) (b : MoulinHelped.Message G) (At : keygen.KeyGen → Prop) (r : Turned) : Prop :=
  ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = sentAt X role H b ∧ ¬ H.IsLast ∧ At r.2 ∧ Waiting' X role r.2 H
/-- The points that a party keeps past the commit point, and the state there. -/
def keepAt (κ : PrepResult G) (H : Here G) : OutputShares :=
  κ.out H.l.party H.own + Pi.single .pad (padOver H.l.party H.l.task.parties H.own.streams .online) + Pi.single .wideMask H.wide
def passed (H : Here G) : Here G := { H with l := { H.l with runBelow := .inr 0 } }
def moveSent (H : Here G) : Outgoing G OutputShares := { body := fun o => { sum := moving H.l.task H.l.party o } }
variable (kem : Dig) (C : engine.Engine → Here G → ℕ → CheckRest G → Prop) (ρ : ℕ) (y : Bytes)
/-- A round up to the commit point gave r. H has taken the reply, and the steps go on as f. -/
def EarlyTurn (H : Here G) (f : PreCommit G (PrepResult G)) (r : Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Ended r.2
  | .send S k => (S.step = if H.l.n = 22 then .commit else .other) ∧ Sends X role (H.sent' S) (S.body H.own) (EarlyAt X role kem C ρ y · (H.sent' S) k) r
  | .done κ => let b := (moveSent H).body (keepAt κ H); let H' := (passed H).sending b ∅ false false .other
    H.l.task = .keygen ρ ∧ H.l.sid = List.ofFn (H.reply 1).sid ∧
      Sends X role H' b (LateAt X role ρ y (H.reply 1).sid (keepAt κ H) · H' (after24 H.l.task H.l.party (H.reply 1).sid)) r
  | _ => False
/-- The same past the commit point. -/
def LateTurn (sid : Dig) (keep : OutputShares) (H : Here G) (f : PostCommit G Unit) (r : Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Ended r.2
  | .send S k => let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
    S.step = .other ∧ Sends X role H' (S.body keep) (LateAt X role ρ y sid keep · H' k) r
  | _ => False

variable {X role kem C ρ y} {s : keygen.KeyGen} {H : Here G} {e : Bool}
theorem Spare.congr (h : Spare s) {c : channel.Channel} (e1 : c.me = s.ch.me) (e2 : c.group = s.ch.group) : Spare { s with ch := c } :=
  let ⟨b, eb, u⟩ := h; ⟨b, by rw [← eb]; simp only [channel.Channel.is_party, e1, e2], fun v => (u v).imp fun _ k => k.congr⟩
/-- The channel's part of a round. -/
theorem land_spec (hc : ChannelIs role e 0 s.ch H) (w : Waiting' X role s H) (h0 : H.l.n = 0 → H.l.attempts = 0 ∧ TaskIs s.task H.l.task H.l.parts) (inc : Slice U8) :
    keygen.KeyGen.land (X := X.ext) s inc ⦃ z => ∃ c, z.2 = { s with ch := c } ∧ (Closed c ∧ ((∃ a, z.1 = .Err a) → (s.ch.round.val = 23 → Spare s) → c.round.val = 23 → Spare z.2)) ∧ Takes X role H (unframe (bytes inc.val))
      (fun x => ChannelIs role e 0 c { H with l := H.linkAt X x (unframe (bytes inc.val)).1 }) z.1 ⦄ := by
  have rd := hc.round
  rw [w.start] at rd
  unfold keygen.KeyGen.land
  split
  · have n0 : H.l.n = 0 := by scalar_tac
    exact spec_bind (hc.open_spec w.flies w.waits ⟨n0, w.start⟩ (first_flies role hc.group.sound n0 (h0 n0).1).2 ((h0 n0).2.session X) inc)
      fun ⟨r, c⟩ q => (spec_ok _).2 ⟨c, rfl, ⟨q.2.1, fun e _ u => by rw [show c.round = _ from q.2.2 e] at u; omega⟩, q.1⟩
  · exact spec_bind (hc.take_spec w.flies w.waits (by scalar_tac) inc) fun ⟨r, c⟩ q => (spec_ok _).2 ⟨c, rfl, ⟨q.2.1, fun e a u =>
      (a (q.2.2.1 e ▸ u)).congr q.2.2.2.2.1 q.2.2.2.2.2⟩, q.1⟩
theorem takes_of {z good r x} (h : Takes X role H z good r) (hr : role ≠ .replay) (p : Passes X role H z x) :
    ∃ d, r = .Ok d ∧ LandedIs role H.l d x z.1 ∧ good x := by
  cases role with
  | replay => exact absurd rfl hr
  | live => rw [Passes, if_pos rfl] at p; simpa only [Takes, p] using h
  | follower =>
    obtain ⟨p1, q, p2⟩ := (if_neg (by decide)).mp p
    obtain ⟨d, e, u⟩ := (if_pos ⟨((cut_isSome ..).1 (by rw [p2]; rfl)).1, p1⟩).mp h
    exact ⟨d, e, u q x p2⟩
theorem land_ended (h : Ended s) (inc : Slice U8) : keygen.KeyGen.land (X := X.ext) s inc ⦃ z => z.1 = .Err .OutOfTurn ∧ Ended z.2 ⦄ := by
  unfold keygen.KeyGen.land
  split
  · exact spec_bind (h.1.open_spec _ inc) fun ⟨r, c⟩ ⟨q, u⟩ => (spec_ok _).2 ⟨q, by obtain rfl : c = _ := u; exact ⟨h.1, fun a => (h.2 a).congr rfl rfl⟩⟩
  · exact spec_bind (h.1.take_spec inc) fun ⟨r, c⟩ ⟨q, u⟩ => (spec_ok _).2 ⟨q, by obtain rfl : c = _ := u; exact ⟨h.1, fun a => (h.2 a).congr rfl rfl⟩⟩
/-- A round in which the channel refuses the reply. -/
theorem round_refused (inc : Slice U8) (seed) {P : Abort → Prop}
    (h : keygen.KeyGen.land (X := X.ext) s inc ⦃ z => (∃ a, z.1 = .Err a ∧ P a) ∧ Ended z.2 ⦄) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => (∃ a, r.1 = .Err a ∧ P a) ∧ Ended r.2 ⦄ := by
  unfold keygen.KeyGen.round
  refine spec_bind h ?_
  rintro ⟨_, s1⟩ ⟨⟨a, rfl, p⟩, q⟩
  simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨a, rfl, p⟩, q⟩
theorem sends {m : Message} {At : keygen.KeyGen → Prop} (hc : ChannelIs role e 0 s.ch H) (hm : MessageIs X role H H.l.last m) (f : Staged X role H)
    (st : H.l.start = 0) (a : ∀ fs ls, At { s with ch := { s.ch with fields := fs, listed := ls } }) :
    channel.Channel.send (X := X.ext) s.ch m ⦃ z => Sends X role H H.l.last At (.Ok (.Send z.1), { s with ch := z.2 }) ⦄ := by
  refine spec_mono (hc.send_spec f.flies (fun _ => f.sized) hm) ?_
  rintro ⟨v, _⟩ ⟨q, rfl⟩
  exact ⟨v, rfl, q, f.more, a .., ⟨hm, f.fields⟩, f.flies, f.back, st⟩
/-- From a call that forms a message to the round's result. -/
theorem EarlyGoes.send {c f m s1} (h : EarlyGoes X role kem C ρ y c H f (.Ok m, s1)) :
    channel.Channel.send (X := X.ext) s1.ch m ⦃ z => EarlyTurn X role kem C ρ y H f (.Ok (.Send z.1), { s1 with ch := z.2 }) ⦄ := by
  obtain ⟨-, -, q⟩ := h
  cases f with
  | send S k =>
    obtain ⟨_, ⟨⟩, a, b, c, d⟩ := q
    exact spec_mono (sends d.ch b c d.start d.sent) fun z u => ⟨a, u⟩
  | fail => cases q.1
  | _ => exact q.elim
theorem EarlyGoes.stop {c f a s1} (h : EarlyGoes X role kem C ρ y c H f (.Err a, s1)) (hc : Closed c) (rd : c.round.val = H.l.n + 1) :
    EarlyTurn X role kem C ρ y H f (.Err a, s1) := by
  obtain ⟨fs, r1, q⟩ := h
  cases f with
  | send S k => obtain ⟨_, ⟨⟩, -⟩ := q
  | fail => obtain rfl : a = _ := core.result.Result.Err.inj q.1
            exact ⟨rfl, by rw [Closed, fs]; exact hc, fun u => q.2 (by rw [r1] at u; omega)⟩
  | _ => exact q.elim
theorem LateGoes.send {sid keep s0 f m s1} (h : LateGoes X role ρ y sid keep s0 H f (.Ok m, s1)) (st : H.l.start = 0) :
    channel.Channel.send (X := X.ext) s1.ch m ⦃ z => LateTurn X role ρ y sid keep H f (.Ok (.Send z.1), { s1 with ch := z.2 }) ⦄ := by
  obtain ⟨-, q⟩ := h
  cases f with
  | send S k =>
    obtain ⟨_, ⟨⟩, a, b, c, d⟩ := q
    exact spec_mono (sends d.ch b c st d.sent) fun z u => ⟨a, u⟩
  | fail => cases q
  | _ => exact q.elim
theorem LateGoes.stop {sid keep s0 f a s1} (h : LateGoes X role ρ y sid keep s0 H f (.Err a, s1)) (hc : Closed s0.ch)
    (rd : s0.ch.round.val ≠ 23) : LateTurn X role ρ y sid keep H f (.Err a, s1) := by
  obtain ⟨fs, q⟩ := h
  cases f with
  | send S k => obtain ⟨_, ⟨⟩, -⟩ := q
  | fail => obtain rfl : a = _ := core.result.Result.Err.inj q
            exact ⟨rfl, (show s1.ch = s0.ch from fs) ▸ hc, fun u => absurd ((show s1.ch = s0.ch from fs) ▸ u) rd⟩
  | _ => exact q.elim
theorem keepAt_of (κ : PrepResult G) (H : Here G) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) : keepAt κ H x = κ.out H.l.party H.own x := by
  simp [keepAt, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

section parts
variable {k} (h : EarlyAt X role kem C ρ y s H k) {d : wire.Landed} {x : Cut G} {z : Bytes} (hd : LandedIs role H.l d x z) (o : Host) {c : channel.Channel}
include h
theorem EarlyAt.le : H.l.n ≤ 22 := by
  cases h.stage with
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
theorem greeted_iff (j : Party G) : j ∈ greeted H.l.task H.l.party ↔ j ∈ partyList H.l.task ∧ j ≠ H.l.party := by
  have := h.ch.group.sound.nodup
  rw [h.task] at this ⊢
  simp only [greeted, partyList, Task.receiverList, Task.receivers, sort_empty, List.append_nil] at this ⊢
  rw [this.mem_erase_iff, and_comm]
theorem EarlyAt.greeting (n0 : H.l.n = 0) (r : role = .live) : GreetingIs s.greeting kem H := by
  cases h.stage with
  | greet _ _ _ gr => exact (gr r).1
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
include hd
/-- Round 2. -/
theorem deal_goes (n0 : H.l.n = 0) (hc : ChannelIs role true 0 c (H.afterAt X o x z)) (g1 r lst) :
    engine.Engine.deal (X := X.ext) s.engine c ⦃ u => EarlyGoes X role kem C ρ y c (H.afterAt X o x z) (k r lst)
      (.Ok u.1, { s with ch := c, greeting := g1, engine := u.2 }) ⦄ := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := after_link (X := X) (H := H) o x z
  have snd : Sound H.l.task := h.ch.group.sound
  have gt := greeted_iff h
  cases h.stage with
  | greet _ un ts gr =>
    obtain ⟨pv, hx, -⟩ := hd.cut
    have E : Early X role ρ y s (H.afterAt X o x z) := ⟨h.runs, h.laid, e1 ▸ h.task, e4 ▸ h.attempts, e5 ▸ h.start, e1 ▸ e6 ▸ h.taskIs, h.committee,
      fun _ => h.extra (by omega), h.weights, h.idle, fun _ _ => named_first snd n0 o, fun r _ => by
        rw [e1, e2]
        have kf := keys_first X snd h.ch.member n0 h.attempts hx o
        exact ⟨((if_neg fun u => ((gt _).1 u).2 rfl).mp (kf H.l.party)).trans ((gr r).2 _), fun j a b => (if_pos ((gt j).2 ⟨a, b⟩)).mp (kf j)⟩,
      by rw [e8, e3, List.length_cons, h.past], fun _ => by
        rw [e7, rid_first x z n0, Here.reply, e8, List.length_eq_zero_iff.1 (h.past.trans n0)]; rfl,
      by rw [(took_afterAt X H o x z).link]; exact h.long⟩
    have af : afterFirst H.l.task H.l.party = .send { body := fun o => { deal := fun b => H.l.task.plan.entry H.l.task H.l.party o b } }
        fun _ _ => H.l.task.plan.engine H.l.task H.l.party := by rw [h.task]; rfl
    generalize H.afterAt X o x z = H' at *
    have fl : H'.l.fields = [.deal false, .deal true] := by rw [E.fields, e3, n0]; rfl
    refine spec_mono (engine_deal hc (E.named (by omega)) (E.task ▸ small_make ρ) (e1 ▸ un)) ?_
    rintro ⟨m, g⟩ ⟨u1, u2, u3⟩
    rw [af, ← e1, ← e2]
    refine ⟨rfl, rfl, m, rfl, (if_neg (by omega)).symm, PartIs.message X (by rw [E.sent_fields, fl]; exact u3 _ _ rfl rfl rfl rfl),
      E.staged hc (by omega) _ rfl (by simp [fl]) (by simp [fl]), (E.sent _).code rfl rfl rfl rfl h.idle, ?_, .deal (e3.trans (by omega)) u1 ts u2, rfl⟩
    rw [show keyed (Here.sent' H' _).l.n = true from decide_eq_true (show H'.l.n ≠ 0 ∧ H'.l.n ≠ 22 by omega)]
    exact hc.sending ..
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
/-- Round 3. -/
theorem squares_goes (n1 : H.l.n = 1) (hc : ChannelIs role true 0 c (H.afterAt X o x z)) (rd : c.round.val = 3) (r lst) :
    engine.Engine.squares (X := X.ext) s.engine c d ⦃ u => EarlyGoes X role kem C ρ y c (H.afterAt X o x z) (k r lst)
      (.Ok u.1, { s with ch := c, engine := u.2 }) ⦄ := by
  obtain ⟨e1, e2, e3, -⟩ := after_link (X := X) (H := H) o x z
  cases h.stage with
  | deal _ un ts ow =>
    have E := h.toEarly.after o x z (by omega)
    have T := took_afterAt X H o x z
    have hh : ∀ b, ∀ j ≠ H.l.party, (H.afterAt X o x z).handed b j = H.l.received x b j := fun b j hj => by
      rw [T.handed, Task.receives, if_pos (by rw [h.task]; rfl), if_pos n1]; rfl
    obtain ⟨p1, p2, o1, o2, o3⟩ := ow
    have nm := (T.kept (by omega)).1
    generalize H.afterAt X o x z = H' at *
    have fl : H'.l.fields = [.sum H'.l.task.dealers [(false, H'.l.task.plan.signs)], .echo "dealt" H'.l.task.partyList H'.l.task.partyList [] []] := by
      rw [E.fields, e3, n1, E.task]; rfl
    refine spec_mono (engine_squares hc (E.named (by omega)) (E.task ▸ small_make ρ) rd (e1 ▸ un) ⟨p1, p2, o1, o2.congr e1 e2 nm, o3.congr e1 e2 nm⟩
      hd e1.symm e2.symm (by rw [h.fields, n1]; exact ⟨rfl, rfl⟩) hh) ?_
    rintro ⟨m, g⟩ ⟨u1, u3⟩
    rw [engine_eq, ← e1, ← e2]
    refine ⟨rfl, rfl, m, rfl, (if_neg (by omega)).symm, PartIs.message X (by rw [E.sent_fields, fl]; exact u3 _ _ rfl rfl rfl rfl),
      E.staged hc (by omega) _ rfl (by simp [fl]) (by simp [fl]), (E.sent _).code rfl rfl rfl rfl h.idle, ?_, .square (e3.trans (by omega)) ts u1, rfl⟩
    rw [show keyed (Here.sent' H' _).l.n = true from decide_eq_true (show H'.l.n ≠ 0 ∧ H'.l.n ≠ 22 by omega)]
    exact hc.sending ..
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
omit h hd in
theorem wide_after (ht : H.l.task = .keygen ρ) (hn : H.l.n = 22) :
    (H.afterAt X o x z).wide = wideOf fun j : Fin 4 => X.gOf "draw" [(o.source X).read 0 64, text "wide", le 2 j] := by
  have e : (H.landingAt X x z).n = 22 := hn
  simp only [Here.afterAt, Here.tailAt, e, Here.linkAt, ht, and_self, if_true, show ¬ (22 : ℕ) = 0 by decide, if_false]
omit hd in
/-- Round 24. -/
theorem move_goes (n22 : H.l.n = 22) (hc : ChannelIs role false 0 c (H.afterAt X o x z)) (seed : Array U8 64#usize)
    (ho : role = .live → o.source X = X.gOf "source" [bytes seed.val, [], le 8 3])
    (hm : role = .live → ∀ keep, KeptIs role s keep → MoreIs s keep) (r lst) :
    keygen.KeyGen.move_key (X := X.ext) { s with ch := c } seed ⦃ m => channel.Channel.send (X := X.ext) c m ⦃ u =>
      EarlyTurn X role kem C ρ y (H.afterAt X o x z) (k r lst) (.Ok (.Send u.1), { s with ch := u.2 }) ⦄ ⦄ := by
  obtain ⟨e1, e2, e3, -⟩ := after_link (X := X) (H := H) o x z
  cases h.stage with
  | lock r3 out _ hK =>
    have E := h.toEarly.after o x z (by omega)
    have ow := after_own (X := X) o x z (by rw [h.task]; rfl) (by omega)
    have wd := wide_after (X := X) (x := x) (z := z) o h.task n22
    generalize H.afterAt X o x z = H' at *
    have kk := (hK.congr (s' := { s with ch := c }) e1 e2 ow rfl rfl rfl rfl rfl rfl).1
    rw [← e1]
    have z1 : (keptOf H'.l.task r3 out).out H'.l.party H'.own .pad = 0 := funext fun j => by simp only [keptOf, hK.2.1]; rfl
    have z2 : (keptOf H'.l.task r3 out).out H'.l.party H'.own .wideMask = 0 := funext fun j => by simp only [keptOf, hK.2.2]; rfl
    generalize keptOf H'.l.task r3 out = κ at *
    have o1 := @keepAt_of _ κ H'
    have La : Lately role ρ y (H'.reply 1).sid (keepAt κ H') { s with ch := c } (passed H') :=
      ⟨h.runs, h.laid, hc.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl, E.task, E.attempts, by show H'.l.n ≠ 0; omega, E.rid (by omega), h.committee,
        ⟨by rw [@o1 .key nofun nofun, @o1 .quotient nofun nofun]; exact kk.tied, by rw [@o1 .key nofun nofun]; exact kk.gram,
          by rw [@o1 .testBits nofun nofun]; exact kk.bits, by rw [@o1 .tieMask nofun nofun, @o1 .seedCoin nofun nofun]; exact kk.masks,
          by rw [@o1 .tieMask nofun nofun]; exact kk.masksQ, by rw [@o1 .seedCoin nofun nofun]; exact kk.seeds,
          by rw [@o1 .macKeys nofun nofun, @o1 .tagTest nofun nofun]; exact kk.extra⟩, fun r => E.keys r (by omega)⟩
    have p1 : keepAt κ H' .pad = padOver H'.l.party H'.l.task.parties H'.own.streams .online := by simp [keepAt, z1]
    have p2 : keepAt κ H' .wideMask = H'.wide := by simp [keepAt, z2]
    exact spec_mono (move_key_spec La (show H'.l.n = 23 by omega) E.long h.weights seed (fun r =>
      ⟨(E.named (by omega) (by simp [r])).congr rfl rfl rfl rfl rfl rfl, p1, by rw [p2, wd, ho r]⟩) fun r => hm r _ La.kept.congr) fun m u =>
        spec_mono (u.send E.start) fun v q => ⟨E.task, E.rid (by omega), q.2⟩
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
end parts
/-- A round up to the commit point, on a reply that passes the channel's tests. o is the caller's side. -/
theorem early_turn (K : Checks X role C) {k} (h : EarlyAt X role kem C ρ y s H k) (w : Waiting' X role s H) (inc : Slice U8) (seed : Array U8 64#usize) {x}
    (p : Passes X role H (unframe (bytes inc.val)) x) (o : Host)
    (ho : role = .live → o.seed = kem ∧ o.source X = X.gOf "source" [bytes seed.val, [], le 8 3])
    (hm : H.l.n = 22 → role = .live → ∀ keep, KeptIs role s keep → MoreIs s keep) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ let z := (unframe (bytes inc.val)).1
      EarlyTurn X role kem C ρ y (H.afterAt X o x z) (k (H.landingAt X x z).r (H.landingAt X x z).lst) ⦄ := by
  have L := land_spec h.ch w (fun _ => ⟨h.attempts, h.taskIs⟩) inc
  generalize unframe (bytes inc.val) = z at p L ⊢
  obtain ⟨z, z'⟩ := z
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, ⟨cl, -⟩, T⟩
  obtain ⟨d, rfl, hd, hc⟩ := takes_of T h.runs p
  have e3 := (after_link (X := X) (H := H) o x z).2.2.1
  have rd : c.round.val = H.l.n + 2 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := h.start; omega
  have hn := h.le
  have hc' : H.l.n ≠ 0 → H.l.n ≠ 22 → ChannelIs role true 0 c (H.afterAt X o x z) := fun a b => by
    rw [show keyed H.l.n = true from decide_eq_true ⟨a, b⟩] at hc; exact hc.afterAt a o
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split
  · have n0 : H.l.n = 0 := by omega
    rw [show keyed H.l.n = false by rw [n0]; rfl] at hc
    obtain ⟨g0, eg⟩ : ∃ g, pairs.Greeting.Insts.CoreDefaultDefault.default = ok g := ⟨_, by
      simp only [pairs.Greeting.Insts.CoreDefaultDefault.default, Moulin.secret_new, empty_eq, bind_tc_ok]; rfl⟩
    refine spec_bind (core.mem.take_spec _ _ _ eg) ?_
    rintro _ rfl
    refine spec_bind (greeting_finish X h.runs h.taskIs (by rw [h.task]; rfl) n0 h.attempts (h := o) (fun r => (ho r).1 ▸ h.greeting n0 r)
      (fun _ j a b u => absurd ((greeted_iff h j).2 ⟨a, b⟩) u) hc hd) ?_
    rintro ⟨_, c1⟩ ⟨rfl, q1, -⟩
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
    exact spec_bind (deal_goes h hd o n0 q1 g0 _ _) fun ⟨m, g⟩ u => spec_bind u.send fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · exact spec_bind (squares_goes h hd o (by omega) (hc' (by omega) (by omega)) (by omega) _ _) fun ⟨m, g⟩ u => spec_bind u.send fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · exact spec_bind (keep_spec K h hd (hc' (by omega) (by omega)) (by omega) _) fun ⟨m, s1⟩ u =>
      spec_bind u.send fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · have n22 : H.l.n = 22 := by omega
    rw [show keyed H.l.n = false by rw [n22]; rfl] at hc
    exact spec_bind (move_goes h o n22 (hc.afterAt (by omega) o) seed (fun r => (ho r).2) (hm n22) _ _) fun m u => spec_bind u fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · omega
  · omega
  · omega
  · omega
  · have : c.round.val ≠ 2 ∧ c.round.val ≠ 3 ∧ c.round.val ≠ 17 ∧ c.round.val ≠ 24 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    by_cases a : H.l.n ≤ 14
    · rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (program_spec h hd (hc' (by omega) (by omega)) (by omega) a (H.landingAt X x z).lst) ?_
      rintro ⟨_ | _, s1⟩ u
      · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]; exact spec_bind u.send fun ⟨v, c2⟩ q => (spec_ok _).2 q
      · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (u.stop cl (rd.trans (by rw [e3])))
    · rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (check_spec K h hd (hc' (by omega) (by omega)) (by omega) (by omega)) ?_
      rintro ⟨_ | _, s1⟩ u
      · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]; exact spec_bind u.send fun ⟨v, c2⟩ q => (spec_ok _).2 q
      · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (u.stop cl (rd.trans (by rw [e3])))
end Refine.Helped.Key

import Refine.MoulinHelped.Proof.Prepare.Late
import Refine.MoulinHelped.Proof.Prepare.Send
open Refine.Moulin MoulinMajority MoulinHelped
/-! # One round of a batch, for a party, a replay and a follower -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
variable {G : Setup} (X : Tables) (role : Role) {P : Type} (key : KeyInfo) (share : Vals)

/-- The key and the share, which a party alone holds. -/
structure Core (s : prepare.Prepare P) : Prop where
  key : PublicKeyIs s.key key.rho (X.ora (.a key.rho)) key.t
  share : if role = .live then HoldsP (show alloc.vec.Vec U64 from s.share).val 2944 share ∧ HoldsQ (show alloc.vec.Vec U32 from s.share_q).val 1280 share
    else (show alloc.vec.Vec U64 from s.share).val = [] ∧ (show alloc.vec.Vec U32 from s.share_q).val = []
  draw : (show alloc.vec.Vec U8 from s.draw).val = []
/-- The batch waits before the commit point, and goes on as k. -/
def EarlyAt (At : P → Here G → EarlyRest G → Prop) (s : prepare.Prepare P) (H : Here G) (k : EarlyRest G) : Prop :=
  Core X role key share s ∧ Waiting' X role key s.early H ∧ ∃ p, s.stage = .Early p ∧ At p H k
/-- The batch waits for the echo of the commit point, and keeps κ. -/
structure LockedAt (s : prepare.Prepare P) (H : Here G) (κ : PrepResult G) : Prop where
  core : Core X role key share s
  batch : IsBatch H.l.task key
  link : H.l.n = lockAt H.l.task ∧ H.l.start = 0 ∧ H.l.attempts = 0 ∧ H.past.length = H.l.n
  fields : H.l.fields = [.echo "locked" H.l.task.partyList (H.l.task.holders.sort (· ≤ ·))]
  keeper : H.l.party ∈ H.l.task.holders
  ch : ChannelIs role false 0 s.early.ch H
  (waits : Waits X role s.early.ch H) (flies : Flies role H) (quiet : H.lists = false)
  keyed : role = .live → H.Keyed
  params : ClassReads s.early.params (G.params H.l.task.committee)
  named : H.Named X
  parts : owned s.early.task.parts.val = H.l.parts
  outputs : ∃ o, s.stage = .Committed o ∧ OutputsAre role o H.l.task.attempts H.l.task.macCount (κ.out H.l.party H.own) H.images κ.revealed
variable {X role key share} {inst : prepare.Program P} {At : P → Here G → EarlyRest G → Prop} {s s' : prepare.Prepare P} {H : Here G} {x : Cut G}
theorem Core.same (h : Core X role key share s) (e : Same s s') : Core X role key share s' :=
  ⟨e.key ▸ h.key, by rw [e.share, e.shareQ]; exact h.share, e.draw ▸ h.draw⟩
/-- What a round before the commit point gives, in the state H' after the reply, where the model goes on as f. -/
def EarlyTurn (X : Tables) (role : Role) (key : KeyInfo) (share : Vals) (At : P → Here G → EarlyRest G → Prop) (s : prepare.Prepare P) (H' : Here G)
    (f : PreCommit G (PrepResult G)) (r : core.result.Result (moulin_majority.Step (Option sign.Batch)) Abort × prepare.Prepare P) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H'.why) ∧ r.2.stage = .Ended
  | .send m k => ∃ v, bytes v.val = sentAt X role (H'.sent' m) (m.body H'.own) ∧ if m.step matches .commit then r.2.early.audit = s.early.audit ∧
      H'.l.fields = [.echo "locked" H'.l.task.partyList (H'.l.task.holders.sort (· ≤ ·))] ∧
      if role ≠ .follower ∧ H'.l.party ∉ H'.l.task.holders then r.1 = .Ok (.Done none v) ∧ r.2.stage = .Ended
      else r.1 = .Ok (.Send v) ∧ (H'.l.party ∈ H'.l.task.holders → ∃ κ, (∀ c l, k c l = .done κ) ∧ LockedAt X role key share r.2 (H'.sent' m) κ)
    else r.1 = .Ok (.Send v) ∧ (H'.sent' m).Sized X ∧ ¬ (H'.sent' m).IsLast ∧ EarlyAt X role key share At r.2 (H'.sent' m) k
  | _ => False
theorem early_step {t : MoulinHelped.Task G} (hP : Programs X role t inst.new inst.step inst.outputs At) (hB : ∀ p H k, At p H k → H.l.n < lockAt t) {k}
    (h : EarlyAt X role key share At s H k) {y : Slice U8} (hl : Lands X role H (unframe (bytes y.val)) x) (o : Host) :
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => ((∃ a, r.1 = .Err a) → H.l.n ≠ 0 → r.2.early.ch.session = s.early.ch.session) ∧
      if H.SpentAt X x then r.1 = .Err .Spent ∧ r.2.stage = .Ended else
      EarlyTurn X role key share At s (nextAt X role H o x (unframe (bytes y.val)).1)
        (k (H.landingAt X x (unframe (bytes y.val)).1).r (H.landingAt X x (unframe (bytes y.val)).1).lst) r ⦄ := by
  obtain ⟨hc, hw, p, hs, ha⟩ := h
  unfold prepare.Prepare.step
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair]
  refine spec_bind (land_spec (s := { s with stage := .Ended }) hw hc.draw y fun _ => ⟨x, hl⟩) fun ⟨r, s1⟩ ⟨q1, q2, q3, _, q5⟩ => ?_
  have q := q5 x o hl
  dsimp only at q1 q2 q3 q
  have T := took_next (X := X) role H o x (unframe (bytes y.val)).1
  generalize (unframe (bytes y.val)).1 = common at *
  generalize nextAt X role H o x common = H' at *
  have sm : Same s s1 := by rw [q1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have st : s1.stage = .Ended := by rw [q1]
  have c1 := hc.same sm
  by_cases sp : H.SpentAt X x
  · rw [if_pos sp] at q; subst q
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => q2, (if_pos sp).mpr ⟨rfl, st⟩⟩
  rw [if_neg sp] at q
  obtain ⟨d, rfl, hd, he⟩ := q
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, if_neg sp]
  refine spec_bind (hP.step p H k s1.early d x common H' ha hd T he) fun ⟨r1, p1⟩ g => ?_
  have hb : IsBatch H'.l.task key := T.t ▸ hw.batch
  have n0 : H'.l.n ≠ 0 := by rw [T.n]; omega
  have et : H'.l.task = t := T.t.trans (hP.bound p H k ha).1
  cases ef : k (H.landingAt X x common).r (H.landingAt X x common).lst with
  | done => rw [ef] at g; exact g.elim
  | ask y => exact y.elim
  | fail =>
    rw [ef] at g
    obtain rfl : r1 = _ := g
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => q2, rfl, st⟩
  | send m k' =>
    rw [ef] at g
    unfold Goes at g
    dsimp only at g
    by_cases lk : (m.step matches .commit) = true
    · obtain ⟨e, f1, f2, f3, f4, f5, f6⟩ := (if_pos lk).mp g
      obtain rfl : r1 = _ := e
      have nl : H'.l.n = lockAt H'.l.task := by
        unfold lockAt; split
        · next z => exact f5 z
        · next z => exact f4 z
      have n2 : H.l.n ≠ 2 := by have := T.n; unfold lockAt at nl; split at nl <;> omega
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      refine spec_bind f6 fun out ho => spec_bind (commit_spec he hb n0 lk f1 f2 (fun c => (ho c).1) out)
        fun ⟨z, s2⟩ ⟨u1, u2, u3, u4, v, u5, u6⟩ => (spec_ok _).2 ⟨fun ⟨_, e⟩ => (by cases e), v, u5, (if_pos lk).mpr ⟨u2.trans (q3 n2), f1, ?_⟩⟩
      split_ifs at u6 ⊢
      · exact ⟨congrArg _ u6.1, u6.2.trans st⟩
      · obtain ⟨v1, v2, v3, v4, v5⟩ := u6
        refine ⟨congrArg _ v1, fun c => (ho c).2.imp fun κ ⟨a, b⟩ => ⟨a, c1.same u1, hb, ⟨nl, he.early.1, he.early.2.1, he.early.2.2.2⟩, ?_, c, v3, v4, v5,
          f2, he.keyed, u4 ▸ he.params, he.named n0, u3 ▸ he.task.parts, out, v2, b⟩⟩
        obtain ⟨_, _, _, _, step⟩ := m
        cases step <;> simp at lk
        exact f1
    · obtain ⟨m', e, f1, f2, f3, f4, f5, f6, f7⟩ := (if_neg lk).mp g
      obtain rfl : r1 = _ := e
      have nb : H'.l.n < lockAt H'.l.task := by have := hB _ _ _ f7; rwa [(Plain.sent_l H' f1).2.2.1, ← et] at this
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      exact spec_bind (send_spec (s := { s1 with stage := .Early p1 }) he hb n0 nb f1 f2 f3 f5 f6) fun ⟨v, s2⟩ ⟨u1, u2, u3, _, u5⟩ =>
        (spec_ok _).2 ⟨fun ⟨_, e⟩ => (by cases e), v, u1, (if_neg lk).mpr ⟨rfl, sized_sent he hb n0 nb f1, f4,
          Core.same (s := { s1 with stage := .Early p1 }) ⟨c1.key, c1.share, c1.draw⟩ u2, u5, p1, u3, f7⟩⟩
theorem keepOf_eq (H : Here G) (κ : PrepResult G) (share : Vals) {n : Output} (h1 : n ≠ .key) (h2 : n ≠ .pad) : keepOf H κ share n = κ.out H.l.party H.own n := by
  rw [keepOf, Function.update_of_ne h1, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero]
/-- The echo of the commit point has come: the key less its mask is spread. H₁ is the state among the holders. -/
theorem locked_step (hr : role ≠ .replay) {κ} (h : LockedAt X role key share s H κ) {y : Slice U8} (hl : Lands X role H (unframe (bytes y.val)) x)
    (u : Host) {H₁ : Here G} (e1 : H₁.l = (passedAt (H.afterAt X u x (unframe (bytes y.val)).1)).l) (e2 : H₁.keys = H.keys)
    (e3 : role = .live → H₁.named = H.named) :
    let keep := keepOf (H.afterAt X u x (unframe (bytes y.val)).1) κ share; let H₂ := sentL H₁ keep (loadSent H₁.l.task)
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.early.audit = s.early.audit ∧ ∃ v o own, r.1 = .Ok (.Send v) ∧
      bytes v.val = sentAt X role H₂ ((loadSent H₁.l.task).body keep) ∧ r.2.stage = .Spread o own ∧ Lately X role key keep H.images κ.revealed r.2 o H₂ 17 ∧
      Holding X role r.2.early.ch H₂ ∧ OwnSymbols role own H₂ ⦄ := by
  dsimp only
  obtain ⟨o, hs, ho⟩ := h.outputs
  have nl := h.link.1
  have n16 : 16 ≤ H.l.n := by rw [nl]; unfold lockAt; split <;> omega
  obtain ⟨d, c, et, hd, hc⟩ := take_lands h.ch h.waits h.flies (by omega) hl
  have T := took_afterAt X H u x (unframe (bytes y.val)).1
  have hc' := hc.afterAt (by omega) u
  generalize (unframe (bytes y.val)).1 = common at *
  have ow : (H.afterAt X u x common).own = H.own := by
    simp only [Here.own, (T.kept (by omega)).1, T.handed, hands_late _ (show 11 ≤ H.l.n by omega), T.dith (by omega)]
  have ks := (T.kept (by omega)).2.1
  have lk := T.link; have tt := T.t; have ts := T.party; have tn := T.n
  generalize H.afterAt X u x common = H' at *
  obtain ⟨a1, a2, a3, a4, a5⟩ := after_facts h.batch
  have l1 : H₁.l = { H'.l with runBelow := .inr 0, task := H.l.task.afterCommit, n := 17 } := by
    rw [e1, passedAt]; split
    · next z => have z' := tt ▸ z; rw [a5 z', ← tt, show 17 = H'.l.n by rw [tn, nl, lockAt, if_pos z']]
    · rw [tt]
  have t1 : H₁.l.task = H.l.task.afterCommit := by rw [l1]
  have s1 : H₁.l.party = H.l.party := by rw [l1]; exact ts
  have sk : 17 + (if H.l.task.slots = 0 then 0 else 1) = H'.l.n := by rw [tn, nl, lockAt]; split <;> rfl
  obtain ⟨c1, ec, hc1, -⟩ := spec_imp_exists (hc'.narrow_spec (H' := H₁) (skew := if H.l.task.slots = 0 then 0 else 1) (fun _ => tt ▸ ts ▸ h.keeper) (tt ▸ t1)
    (mem_partiesOf.2 (.inl (by rw [t1, a3, s1]; exact h.keeper))) (fun _ => s1.trans ts.symm) (by rw [l1]; exact sk) (by rw [l1]; simp) (by split <;> omega)
    (by rw [l1]) (by rw [l1]) (by rw [l1]) (e2.trans ks.symm) (tt ▸ h.batch.new))
  have kp : ∀ n, n ≠ .key → n ≠ .pad → keepOf H' κ share n = κ.out H.l.party H.own n := fun n b c => by rw [← ow, ← ts]; exact keepOf_eq _ _ _ b c
  have kk : keepOf H' κ share .key = cut (2944, 1280) share := Function.update_self ..
  have kd : keepOf H' κ share .pad = padOver H.l.party H.l.task.holders H.own.streams .online := by
    rw [keepOf, Function.update_of_ne (by simp), Pi.add_apply, Pi.single_eq_same, ow, ts, tt, ho.pad, zero_add, Task.side_of_new h.batch.new]
  have sub : ∀ j ∈ partyList H₁.l.task, j ∈ partyList H.l.task := fun j hj => by
    rw [t1] at hj
    rcases mem_partiesOf.1 hj with m | m
    · rw [a3] at m; exact mem_partiesOf.2 (.inl (Task.holders_subset _ m))
    · obtain ⟨S, K, T, e⟩ := h.batch.after h.ch.group.sound; rw [e] at m; simp [Task.receivers] at m
  have pt : H₁.l.task.part = H.l.task.part := by
    obtain ⟨S, ⟨K, _ | k, w, T⟩, e⟩ := h.batch <;> rw [t1, e] <;> rfl
  have rd : H₁.l.sid = H.l.sid := by rw [l1, lk]; exact if_neg (by omega)
  generalize keepOf H' κ share = keep at *
  have sh := h.core.share
  unfold prepare.Prepare.step
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok, try_ok]
  refine spec_bind (load_spec (s := { s with early := { s.early with ch := c }, stage := .Ended }) (key := key) (word := H.images) (told := κ.revealed) hr ec
    ⟨t1 ▸ h.batch.after h.ch.group.sound, by rw [l1, lk]; exact ⟨rfl, h.link.2.1, h.link.2.2.1, by simp⟩, ⟨_, hc1⟩, fun r j hj hn => ?_, h.core.key,
      by rw [t1, a1]; exact h.params, ?_, ?_, ⟨by rw [t1, a2]; exact ho.count, by rw [t1, a2]; exact ho.beyond, fun τ hτ => ?_⟩,
      by rw [l1, lk]; exact h.parts, ?_, ?_, fun τ v => ?_, fun r => ⟨?_, fun j hj n => ?_⟩⟩
    (kp .keyMask (by simp) (by simp) ▸ ho.mask)) fun ⟨v, s2⟩ ⟨b1, b2, o', own, b3⟩ => (spec_ok _).2 ⟨b2, v, o', own, rfl, b1, b3⟩
  · rw [e2]
    exact h.keyed r j (sub j hj) (s1 ▸ hn)
  · rw [kk]; cases role
    exacts [holdsIn_p.1 ((holdsIn_p.2 sh.1).congr fun k hk => by rw [half_cut, if_pos (by simpa using hk)]), absurd rfl hr, sh.1]
  · rw [kk]; cases role
    exacts [holdsIn_q.1 ((holdsIn_q.2 sh.2).congr fun k hk => by rw [half_cut, if_pos (by simpa using hk)]), absurd rfl hr, sh.2]
  · have := ho.attempts τ hτ
    generalize κ.revealed τ = w at this
    generalize o.attempts.val[τ] = b at this
    cases this with
    | none => exact .none
    | some q => exact .some ⟨q.image, q.told, kp (.nonce τ) (by simp) (by simp) ▸ q.nonce, kp (.cross τ) (by simp) (by simp) ▸ q.correlation,
        kp (.noise τ) (by simp) (by simp) ▸ q.coin, kp (.nonce τ) (by simp) (by simp) ▸ q.mask⟩
  · rw [t1, Task.after_guards, kp .macKeys (by simp) (by simp)]; exact ho.extraP
  · rw [t1, Task.after_guards, kp .macKeys (by simp) (by simp)]; exact ho.extraQ
  · rw [kp (.nonce τ) (by simp) (by simp), kp (.cross τ) (by simp) (by simp), kp (.noise τ) (by simp) (by simp)]; exact ho.void τ v
  · rw [kd, s1, t1, a3]; simp only [Here.own, e3 r]
  · have T₁ : Sound H₁.l.task := t1 ▸ h.ch.group.sound.after
    have m := T₁.nodup.mem_erase_iff.1 hj
    have := h.named j (h.ch.group.sound.nodup.mem_erase_iff.2 ⟨s1 ▸ m.1, sub j m.2⟩) .online n
    simpa only [Here.own, e3 r, Here.arcAt, if_true, e2, rd, pt, s1] using this
/-- A party refuses a reply that fails a test of the channel. -/
theorem late_refused {early skew} (hc : ChannelIs .live early skew s.early.ch H) (hw : Waits X .live s.early.ch H) (hf : Flies .live H) (hn : H.l.n ≠ 0)
    (hs : ¬ (s.stage matches .Early _ | .Ended)) (y : Slice U8) {a w} (e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 = .error (a, w)) :
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.stage = .Ended ∧
      ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) }) ⦄ := by
  obtain ⟨⟨r, c⟩, et, q, -⟩ := spec_imp_exists (hc.take_spec hf hw hn y)
  simp only [Takes, e] at q
  obtain ⟨b, rfl, q⟩ := q
  unfold prepare.Prepare.step
  cases es : s.stage <;> simp only [es] at hs <;> first | exact absurd trivial hs | skip
  all_goals
    simp only [core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok, try_err, residual_eq]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
theorem early_refused {k} (h : EarlyAt X .live key share At s H k) (y : Slice U8) {a w}
    (e : H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 = .error (a, w)) :
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.stage = .Ended ∧
      ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) }) ⦄ := by
  obtain ⟨hc, hw, p, hs, -⟩ := h
  unfold prepare.Prepare.step
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair]
  refine spec_bind (land_spec (s := { s with stage := .Ended }) hw hc.draw y nofun) fun ⟨r, s1⟩ ⟨q1, _, _, q4, _⟩ => ?_
  obtain ⟨b, rfl, q⟩ := q4 a w rfl e
  simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
  exact (spec_ok _).2 ⟨by rw [show s1 = _ from q1], b, rfl, q⟩
/-- A round is a step, after which an ended batch wipes its secrets. -/
theorem round_of_step {y : Slice U8} {Q} (h : prepare.Prepare.step (X := X.ext) inst s y ⦃ Q ⦄) : prepare.Prepare.round (X := X.ext) inst s y ⦃ r =>
    ∃ s1, Q (r.1, s1) ∧ r.2.stage = s1.stage ∧ r.2.early.audit = s1.early.audit ∧ r.2.early.ch.session = s1.early.ch.session ∧
      (s1.stage ≠ .Ended → r.2 = s1) ∧ r.2.early.task = s1.early.task ⦄ := by
  unfold prepare.Prepare.round
  refine spec_bind h fun ⟨r, s1⟩ q => ?_
  obtain ⟨_, _, _, _, _, _, stage⟩ := s1
  cases stage <;> simp only [Std.uncurry_apply_pair, bind_tc_ok, erase_eq, empty_eq, Moulin.secret_new, if_true, Bool.false_eq_true, if_false] <;>
    exact (spec_ok _).2 ⟨_, q, rfl, rfl, rfl, fun c => by first | rfl | exact absurd rfl c, rfl⟩
theorem ended_round (hs : s.stage = .Ended) (y : Slice U8) :
    prepare.Prepare.round (X := X.ext) inst s y ⦃ r => r.1 = .Err .OutOfTurn ∧ r.2.stage = .Ended ⦄ :=
  spec_mono (round_of_step (Q := fun r => r.1 = .Err .OutOfTurn ∧ r.2.stage = .Ended) (by
    unfold prepare.Prepare.step
    simp only [hs, core.mem.replace, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, rfl⟩)) fun _ ⟨_, q, e, _⟩ => ⟨q.1, e.trans q.2⟩
end Refine.Helped.Prep

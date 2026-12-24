import Refine.MoulinHelped.Proof.Short.Round
import Refine.MoulinHelped.Proof.Sign.Long
import Refine.MoulinHelped.Proof.Led
open Refine.Helped.Sign MoulinHelped
/-! # The claims on the online phases -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (Loaded ReadyIn Same Wraps Erased Admits req_true req_false try_ok try_err try_back)
open Common
variable {G : Setup} (X : Tables)

/-- A holder's batch after its deposit. A signer holds its additive shares, and a helper holds none. -/
def Ready (b : deposit.Ready) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop := let o := additiveShares H.l.task H.l.party keep
  ∃ pub, ReadyIn .live pub (GuardIs H.l.task o) b H keep p ∧ if H.l.party ∈ H.l.task.signers then Signer .live b H keep o p ∧ b.guards.val ≠ [] else
    NoGuards b ∧ b.batch.ch.listed.val = [] ∧ nats b.signers.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·))
/-- How the session program ends a short phase. -/
def ending (e : Last Unit) : Run G (Last Bool) := pure (match e with | .done _ => .done false | .last m => .last m)
/-- A signer's phase on the batch that ended in H0 stands at a stage of the session program. -/
def Shorts (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (s : short.Short) : Stage G (Last Bool) → Prop
  | .waits k => H0.l.party ∈ H0.l.task.signers ∧ ∃ pub ts mu r w H kf, 3 ≤ H0.l.n ∧
      ShortAt X .live pub H0 keep (additiveShares H0.l.task H0.l.party keep) p ts mu r w s H kf ∧ k = shortK X H keep kf ending
  | .confirms _ => False
  | .ended => H0.l.party ∈ H0.l.task.signers ∧ Belongs .live H0 s ∧ Closed s.ch
variable {X} {H0 H : Here G} {keep o : OutputShares} {p : ReadyBatch} {s : short.Short} {l : Line} {b : deposit.Ready} {role : Role}
theorem Shorts.belongs {k} (h : Shorts X H0 keep p s k) : H0.l.party ∈ H0.l.task.signers ∧ Belongs .live H0 s := by
  cases k with
  | waits k => obtain ⟨m, _, _, _, _, _, _, _, n, h, -⟩ := h; exact ⟨m, h.phase.belongs n h.ch⟩
  | confirms => exact h.elim
  | ended => exact ⟨h.1, h.2.1⟩
theorem Signer.same {b' p'} (h : Signer role b H keep o p) (e : Same b' b) (hl : Loaded role b'.batch H keep p') (d : b'.dropped = false) :
    Signer role b' H keep o p' := ⟨hl, e.1 ▸ h.signers, h.some, h.kind, h.shares, e.2.1 ▸ h.keys, e.2.2.1 ▸ h.products, d⟩
theorem wraps : Wraps (G := G) Ready := fun b H keep p ⟨pub, h, k⟩ => ⟨pub, _, h, by split_ifs at k; exacts [k.1.signers, k.2.2], fun b' ts h' e => ⟨pub, h', by
  split_ifs at k ⊢
  · exact ⟨k.1.same e h'.batch.toLoaded h'.live, fun u => k.2 (e.2.2.2.1.1 u)⟩
  · exact ⟨⟨e.2.1 ▸ k.1.1, e.2.1 ▸ k.1.2.1, e.2.2.1 ▸ k.1.2.2.1, e.2.2.2.1.2 k.1.2.2.2.1, h'.extra rfl⟩, e.2.2.2.2.2.1 ▸ k.2.1, e.1 ▸ k.2.2⟩⟩⟩
/-- The reading of a batch does not look at the names from its task. -/
theorem Ready.named (h : Ready b H keep p) (v) : Ready { b with named := v } H keep p := by
  obtain ⟨pub, h, k⟩ := h
  refine ⟨pub, ⟨h.batch, h.live, h.guards, h.extra⟩, ?_⟩
  split_ifs at k ⊢
  exacts [⟨k.1.same ⟨rfl, rfl, rfl, .rfl, rfl, rfl, rfl⟩ k.1.toLoaded h.live, k.2⟩, k]
/-- sign_short spends the attempts of an admitted request and sends the first shares. -/
theorem opening_spec {pub} (h : ReadyIn role pub (GuardIs H.l.task o) b H keep p) (hb : Signer role b H keep o p) (hg : b.guards.val ≠ [])
    (request m : Slice U8) (hr : request.val.length < 2 ^ 60) (hm : m.val.length < 2 ^ 60) :
    deposit.Ready.opening (X := X.ext) b request m ⦃ r => if (bytes m.val).take 1 = [255] then r = (.Err .Task, b) else
      (∀ ts, Admits H p (bytes request.val) (bytes m.val) 1 ts → let H' := sentAs X role o (Sign.opened X H p.maskedKey ts (bytes m.val) 1) (first p ts)
        ∃ s v, r.1 = .Ok (s, v) ∧ bytes v.val = sentAt X role H' H'.l.last ∧ ReadyIn role pub (GuardIs H.l.task o) r.2 H keep (Sign.less p ts) ∧ Same r.2 b ∧
          ShortAt X role pub H keep o p ts (Sign.muAt X p (bytes m.val)) 0 0 s H' (after1 H.l.task (placeAs role H) p ts (Sign.muAt X p (bytes m.val)))) ∧
      ((∀ ts, ¬ Admits H p (bytes request.val) (bytes m.val) 1 ts) → r = (.Err .Task, b)) ⦄ := by
  unfold deposit.Ready.opening
  have one : byte deposit.SHORT = 1 := by unfold deposit.SHORT; rfl
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff, hg, not_false_eq_true, decide_true, req_true, try_ok]
  refine spec_bind (Sign.spend_ready (X := X) h request m hr hm deposit.SHORT) ?_
  rintro ⟨r, b'⟩ hs
  rw [one] at hs
  have err (e : (r, b') = (.Err .Task, b)) {Q} (q : Q (core.result.Result.Err .Task, b)) : (do
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf1 with
      | .Continue u => do let p ← short.Short.start (X := X.ext) b' u.1 u.2 m; ok (core.result.Result.Ok p, b')
      | .Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (short.Short × alloc.vec.Vec U8)
          (core.convert.FromSame Abort) residual
        ok (r2, b')) ⦃ Q ⦄ := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only [try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 q
  simp only [unc]
  split at hs <;> rename_i first
  · exact err hs (if_pos first ▸ rfl)
  by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) 1 ts
  · obtain ⟨ts, a⟩ := c
    obtain ⟨z, gs, e1, e2, e3, e4, e5, e7, -, e6, -⟩ := hs.1 ts a
    obtain rfl : r = .Ok (z, gs) := e1
    simp only [try_ok, bind_tc_ok]
    refine spec_bind (start_spec (p := p) (H := Sign.opened X H p.maskedKey ts (bytes m.val) 1) (hb.same e3 (e2.batch.toLoaded.of_eq rfl rfl rfl) e2.live) (a.asked h.batch)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl⟩ e5 e4 (e6 hg) e7 (Sign.counted_back ts (a.asked h.batch).low) rfl m) fun e he => (spec_ok _).2 ?_
    rw [if_neg first]
    refine ⟨fun ts' a' => ?_, fun no => absurd a (no ts)⟩
    obtain rfl := a.unique a' h.batch (by rw [bytes_length]; omega)
    exact ⟨_, _, rfl, he.1, e2, e3, he.2⟩
  · exact err (hs.2 fun ts a => c ⟨ts, a⟩) (by rw [if_neg first]; exact ⟨fun ts a => absurd ⟨ts, a⟩ c, fun _ => rfl⟩)
theorem answered_next (f : PostCommit G Unit) : next X ((lateShort X.K keep (serve keep) f >>= ending).run H).run l =
    next X ((lateShort X.K keep (serve keep) (answered X f) >>= ending).run H).run l := by
  unfold answered
  split
  · exact short_ask X H l keep _ _ _ (Sign.serve_picks ..)
  · rfl
/-- What Goes says of a round is the step of the session program. -/
theorem steps_of_goes {pub ts mu r w f e} (m : H0.l.party ∈ H0.l.task.signers) (n : 3 ≤ H0.l.n) (ph : InShort H0 ts r H) (hl : l.stored = none)
    (h : Goes X .live pub H0 keep (additiveShares H0.l.task H0.l.party keep) p ts mu r w H f e) :
    Steps (Shorts X H0 keep p) (fun _ _ => False) (fun y m e H => e = .last m ∧ y = H.passed ∨ e = .done false ∧ m = [] ∧ y = true)
      (next X ((lateShort X.K keep (serve keep) f >>= ending).run H).run l) e := by
  cases f with
  | fail =>
    obtain ⟨⟨v, e1, e2⟩, h1, h2, -⟩ := h
    exact ⟨_, v, e1, .inr ⟨rfl, by rw [e2]; rfl, rfl⟩, ⟨m, h1, h2⟩, hl⟩
  | done => exact h.elim
  | ask => exact h.elim
  | send z k =>
    obtain ⟨v, ev, h⟩ := h
    rw [show sentAs X .live (additiveShares H0.l.task H0.l.party keep) H z = H.briefing X z keep by rw [← ph.t, ← ph.party, sentAs_live]] at ev h
    rw [short_send]
    dsimp only
    split <;> rename_i u
    · rw [if_pos u] at h
      exact ⟨_, v, h.1, .inl ⟨by rw [ev]; rfl, rfl⟩, ⟨m, h.2.1, (by simpa using h.2.2 : _ ∧ _).1⟩, hl⟩
    · rw [if_neg u] at h
      simp only [Steps, hl]
      exact ⟨v, h.1, by rw [Here.message_getD, ev]; rfl, m, _, _, _, _, _, _, _, n, h.2, rfl⟩
/-- round is step, and then the erasure at the end or after a failed test. -/
theorem short_round {pub Gd} (h : ReadyIn .live pub Gd b H keep p) (y : Slice U8) {Q Q'} (hq : short.Short.step (X := X.ext) s b y ⦃ Q ⦄)
    (k : ∀ r e, Q r → (if Keeps r.1 then e = b else Sign.Erased G e) → Q' (r.1, stepped r.1 r.2 (emptied r.2), e)) :
    short.Short.round (X := X.ext) s b y ⦃ Q' ⦄ := by
  have own : short.Short.spends s b = _ := of_batch s.ch b
  obtain ⟨⟨r, s'⟩, es, u⟩ := spec_imp_exists hq
  unfold short.Short.round
  rw [own, es, bind_tc_ok, bind_tc_ok]
  refine spec_bind (Sign.after_spec h.batch.toLoaded (h.extra rfl) r) ?_
  rintro ⟨r', e⟩ ⟨rfl, w⟩
  have q := k _ e u w
  dsimp only at q w
  split at w <;> rename_i c
  · subst w
    rcases r' with (_ | _) | a
    · simp only [uncurry_apply_pair, h.live, Bool.false_eq_true, if_false, ite_self, bind_tc_ok]; exact (spec_ok _).2 q
    · simp only [uncurry_apply_pair, if_true, short_erase, bind_tc_ok]; exact (spec_ok _).2 q
    · rw [stepped_keeps (by cases a <;> first | rfl | simp [Keeps] at c)] at q
      simp only [uncurry_apply_pair, h.live, Bool.false_eq_true, if_false, ite_self, bind_tc_ok]; exact (spec_ok _).2 q
  · have mine : OfBatch s.ch b := by_contra fun n => c (by
      unfold short.Short.step short.Short.belongs at es
      simp only [own, n, h.live, decide_false, Bool.false_eq_true, if_false, req_false, try_err, try_back, bind_tc_ok] at es
      cases Result.ok_injective es; rfl)
    rw [stepped_fails (stays_iff.2 (.inr c))] at q
    rcases r' with _ | a
    · exact absurd rfl c
    simp only [uncurry_apply_pair, w.1, mine, decide_true, Bool.false_eq_true, if_true, if_false, short_erase, bind_tc_ok]
    exact (spec_ok _).2 q
/-- The steps of a signer's short phase are those of the session program. -/
theorem steps (hb : H0.l.party ∈ H0.l.task.signers → Signer .live b H0 keep (additiveShares H0.l.task H0.l.party keep) p) :
    Rounds X none (Shorts X H0 keep p) (fun _ _ => False) (fun y m e H => e = .last m ∧ y = H.passed ∨ e = .done false ∧ m = [] ∧ y = true)
      fun s y _ => short.Short.step (X := X.ext) s b y := by
  refine ⟨?_, fun s y _ ⟨m, h1, h2⟩ => ?_, fun _ _ _ _ _ h => h.elim⟩
  · rintro s _ y _ l ⟨m, pub, ts, mu, r, w, H, kf, n, hs, rfl⟩ hl
    have hb := hb m
    have ne := hs.phase.ne n
    obtain ⟨⟨z, c⟩, et, tk, cl, -, a1, a2, -⟩ := spec_imp_exists (hs.ch.take_spec hs.flies hs.waits ne y)
    rw [show some (unframe (bytes y.val)) = some ((unframe (bytes y.val)).1, (unframe (bytes y.val)).2) from rfl,
      shortK_reply X H l keep kf ending (back_of_quiet X hs.quiet) _ _ ne]
    simp only [Takes] at tk
    generalize H.testAt X _ _ = T at tk ⊢
    obtain ⟨u, w⟩ | x := T
    · obtain ⟨a, rfl, na⟩ := tk
      have bl := hs.phase.belongs n hs.ch
      rw [step_refused hb bl et]
      exact (spec_ok _).2 ⟨a, rfl, na l, ⟨m, ⟨a1 ▸ bl.1, a2 ▸ bl.2⟩, cl⟩, by cases w <;> exact hl.2.1⟩
    · obtain ⟨d, rfl, hd, hc⟩ := tk
      dsimp only
      rw [if_neg fun u => by have := u.1; rw [hs.phase.n] at this; omega, Here.lineAfter,
        if_neg fun u => hb.plain.2.2.2.2 (hs.phase.t ▸ u.2), answered_next]
      exact spec_mono (step_took hs hb ⟨et, hd, hc.afterAt ne l.host, cl⟩) fun e he => steps_of_goes m n (hs.phase.after n ..).1 hl.2.1 he
  · obtain ⟨⟨z, c⟩, et, rfl, rfl⟩ := spec_imp_exists (h2.take_spec (X := X) y)
    rw [step_refused (hb m) h1 et]
    exact (spec_ok _).2 ⟨rfl, m, h1, h2⟩

/-- led on a batch of this crate in any role. Such a batch has more than f + 1 holders. -/
theorem led_of {role} {b : deposit.Ready} {H : Here G} {keep p} (h : Loaded role b.batch H keep p) (set : Slice U8) :
    b.led set ⦃ r => (r ↔ role = .follower ∧ nats set.val = nats b.set.val) ⦄ := by
  have g : GroupIs b.batch.ch.group H.l.task := h.ch.group
  have a1 := g.sound.olds_le; have a2 := g.sound.olds_pos.2; have a3 := g.sound.olds_ge h.plain.2.1; have a4 := g.f
  have len : b.batch.ch.group.old.val.length = H.l.task.partyList.length := by simpa [nats] using congrArg List.length g.old
  refine spec_mono (Plan.led_spec b set h.ch.is_party (by omega)) fun r hr => hr.trans (and_congr (by simp) ?_)
  rw [or_iff_left (by omega)]
  exact ⟨congrArg _, fun e => List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e⟩
/-- Where led fails, both starts of the coordinator refuse. -/
theorem unled {role} {b : deposit.Ready} {H : Here G} {keep p} (h : Loaded role b.batch H keep p) (set ts m : Slice U8)
    (no : ¬ (role = .follower ∧ nats set.val = nats b.set.val)) :
    moulin_helped.coordinator.long (X := X.ext) b set ts m ⦃ r => r = (.Err .Task, b) ⦄ ∧
    moulin_helped.coordinator.FourRounds.start (X := X.ext) b set ts m ⦃ r => r = (.Err .Task, b) ⦄ := by
  unfold moulin_helped.coordinator.long moulin_helped.coordinator.FourRounds.start
  constructor <;> refine spec_bind (led_of h set) fun r hr => ?_ <;> obtain rfl : r = false := Bool.eq_false_iff.2 (mt hr.1 no) <;>
    simp only [req_false, try_err, try_back, bind_tc_ok] <;> exact (spec_ok _).2 rfl
/-- The step of a signer's phase returns. -/
theorem step_total (hb : H0.l.party ∈ H0.l.task.signers → Signer .live b H0 keep (additiveShares H0.l.task H0.l.party keep) p) {st}
    (a : Shorts X H0 keep p s st) (y : Slice U8) : short.Short.step (X := X.ext) s b y ⦃ _ => True ⦄ := by
  have R := steps (X := X) hb
  cases st with
  | waits k => exact spec_mono (R.waits s k y (arr 64#usize 0) { host := ⟨0, 3, fun _ => Rust.fixed 64 (arr 64#usize 0).val⟩ } a
      ⟨rfl, rfl, nofun, rfl, fun n u => by obtain rfl : n = 0 := by simpa using u
                                           rfl⟩) fun _ _ => trivial
  | confirms => exact a.elim
  | ended => exact spec_mono (R.ended s y (arr 64#usize 0) a) fun _ _ => trivial
/-- The code's online phases take the steps of the session program. -/
theorem online (X : Tables) : Online (G := G) X Ready (Sign.Erased G) (Sign.Signs X) (Shorts X) where
  left _ _ _ _ h := wraps.left h
  low _ _ _ _ h _ e := let ⟨_, h, _⟩ := h; ⟨(h.batch.low e).2, h.batch.count ▸ (h.batch.low e).1⟩
  helper _ _ _ _ h m := let ⟨_, _, k⟩ := h; by rw [if_neg m] at k; exact ⟨k.1, k.2.1⟩
  long _ _ _ _ request m l signer h _ h1 h2 := wraps.long h request m l signer h1 h2
  short b H keep p request m l h _ h1 h2 := by
    obtain ⟨pub, h, k⟩ := h
    have hr : (bytes request.val).length < 2 ^ 60 := by rwa [bytes_length]
    unfold deposit.Ready.sign_short
    simp only [h.batch.toLoaded.party, req_true, try_ok, bind_tc_ok]
    by_cases mem : H.l.party ∈ H.l.task.signers
    swap
    · rw [if_neg mem] at k
      unfold deposit.Ready.opening
      simp only [alloc.vec.Vec.is_empty, bind_tc_ok, k.1.2.2.2.1, List.isEmpty_nil, not_true_eq_false, decide_false, req_false, try_err, try_back]
      exact (spec_ok _).2 (by rw [if_neg fun a => mem a.2])
    rw [if_pos mem] at k
    refine spec_mono (opening_spec (X := X) h k.1 k.2 request m h1 h2) fun r hs => ?_
    split at hs <;> rename_i first
    · rw [if_neg fun a => a.1.2.2 first]; exact hs
    obtain ⟨yes, no⟩ := hs
    split <;> rename_i e
    swap
    · exact no fun ts a => e ⟨⟨by rw [a.decode hr]; rfl, show ((decodeParts _).getD []).getD 3 [] = _ by rw [a.decode hr]; rfl, first⟩, mem⟩
    by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) 1 ts
    · obtain ⟨ts, a⟩ := c
      obtain ⟨s, v, e1, e2, e3, e4, e5⟩ := yes ts a
      rw [show sentAs X .live (additiveShares H.l.task H.l.party keep) (Sign.opened X H p.maskedKey ts (bytes m.val) 1) (Short.first p ts) = _ from
        sentAs_live X keep (Sign.opened X H p.maskedKey ts (bytes m.val) 1) _] at e2 e5
      rw [online_opens a (a.asked h.batch) hr (.inr ⟨rfl, mem⟩), if_pos rfl, short_eq, map_eq_pure_bind, e1]
      erw [short_ask X _ l keep _ _ ending (Sign.lift_next (Sign.digest_gives ..)), short_send]
      dsimp only
      rw [if_neg fun u => absurd ((e5.phase.last e5.fields).1 u) (by decide)]
      refine ⟨⟨s, v, rfl, by rw [Here.message_getD, e2]; rfl, mem, _, _, _, _, _, _, _, h.batch.past, e5, rfl⟩, ?_⟩
      rw [if_pos rfl, show spent p (bytes request.val) = Sign.less p ts by
        simp only [spent, a.decode hr, Sign.less]
        rw [show ((some [H.l.sid, counted ts, bytes m.val, [1]]).getD []).getD 1 [] = counted ts from rfl, Sign.counted_back ts (a.asked h.batch).low]]
      exact ⟨pub, e3, by rw [if_pos mem]; exact ⟨k.1.same e4 e3.batch.toLoaded e3.live, fun u => k.2 (e4.2.2.2.1.1 u)⟩⟩
    · rw [online_refused e.1.1 e.1.2.1 fun ts a => c ⟨ts, a⟩, no fun ts a => c ⟨ts, a⟩]
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  longRounds _ _ _ _ _ h e1 e2 e3 := let ⟨a, c⟩ := wraps.longRounds h e1 e2 e3; ⟨a, fun s k y u => spec_mono (c s k y u) fun _ v => v.1⟩
  shortRounds b H keep p p' h e1 e2 e3 := by
    obtain ⟨pub, h', k⟩ := h
    have hb (m : H.l.party ∈ H.l.task.signers) : Signer .live b H keep (additiveShares H.l.task H.l.party keep) p := by
      rw [if_pos m] at k; exact k.1.same ⟨rfl, rfl, rfl, .rfl, rfl, rfl, rfl⟩ (h'.batch.toLoaded.of_eq e1 e2 e3) h'.live
    have R := steps (X := X) hb
    have map (s y) {Q Q'} (hq : short.Short.step (X := X.ext) s b y ⦃ Q ⦄) (c : ∀ r, Q r → Q' (r.1, stepped r.1 r.2 (emptied r.2))) :
        (fun r => (r.1, r.2.1)) <$> short.Short.round (X := X.ext) s b y ⦃ Q' ⦄ := by
      obtain ⟨r, e, u⟩ := spec_imp_exists (short_round h' y (Q' := fun r => Q' (r.1, r.2.1)) hq fun _ _ u _ => c _ u)
      rw [e, ← bind_pure_comp, bind_tc_ok]; exact (spec_ok _).2 u
    exact ⟨⟨fun s k y z l a c => map s y (R.waits s k y z l a c) fun _ u => steps_stepped u fun z => ⟨z.1, z.2.1, rfl⟩,
      fun s y z a => map s y (R.ended s y z a) fun _ u => ⟨u.1, by rw [stepped_keeps (u.1 ▸ rfl)]; exact u.2⟩, fun _ _ _ _ _ a => a.elim⟩,
      fun s st y a => short_round h' y (step_total hb a y) fun r e _ u => u⟩
  bare b H keep p p' y h e1 e2 e3 := by
    refine ⟨fun s k a => spec_mono ((wraps.longRounds h e1 e2 e3).2 s k y a) fun r u c => ?_, fun s k a => ?_⟩
    · obtain ⟨s', e⟩ := u.2 (stays_iff.2 c)
      rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨pub, h', c⟩ := h
    refine short_round h' y (step_total (fun m => ?_) a y) fun r _ _ _ u => ?_
    · rw [if_pos m] at c; exact c.1.same ⟨rfl, rfl, rfl, .rfl, rfl, rfl, rfl⟩ (h'.batch.toLoaded.of_eq e1 e2 e3) h'.live
    · dsimp only at u ⊢
      rw [stepped_fails (stays_iff.2 u)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  wiped _ h := h.2.1
  erased _ h := Sign.erased_spec h
  other _ _ _ _ _ _ _ _ _ _ y h h' hs ne := wraps.other y h h' hs ne
  otherShort b H keep p b' H' keep' p' s k y h h' hs ne := by
    obtain ⟨_, h, -⟩ := h; obtain ⟨_, h', -⟩ := h'
    have bl := hs.belongs.2
    have place {b H keep p} (h : Loaded (G := G) .live b H keep p) : placeOf H.l.task H.l.party = H.l.task.partyList.idxOf H.l.party := by
      rw [placeOf, partyList, Task.receiverList, h.plain.2.1, Finset.sort_empty, List.append_nil]
    have : short.Short.belongs s b' = ok false := by
      unfold short.Short.belongs short.Short.spends
      rw [h'.live, if_neg nofun, Rust.array_eq, bind_tc_ok]
      split <;> rename_i u
      · have e := h'.batch.toLoaded.rid.symm.trans ((congrArg (bytes ·.val) (of_decide_eq_true u)).trans bl.1)
        have m := ne.resolve_left (not_not.2 e)
        rw [← place h.batch.toLoaded, ← place h'.batch.toLoaded] at m
        rw [decide_eq_false fun v => m ((h'.batch.ch.me.symm.trans (congrArg (·.val) v)).trans bl.2)]
      · rfl
    refine short_round h' y (Q := fun r => r = (.Err .Task, s)) ?_ ?_
    · unfold short.Short.step
      simp only [this, req_false, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rintro _ e rfl u
      rw [if_pos (by simp [Keeps])] at u
      exact ⟨rfl, u ▸ rfl⟩
  foreign b H keep p y h := by
    obtain ⟨_, h, -⟩ := h
    refine ⟨fun s n => long_round h s y (Q := fun r => r = (.Err .Task, s)) ?_ ?_, fun s n => short_round h y (Q := fun r => r = (.Err .Task, s)) ?_ ?_⟩
    · have : sign.Signing.belongs s b.batch = ok false := (of_batch (sign.Signing.ch s) b).trans (congrArg ok (decide_eq_false n))
      simp only [sign.Signing.round, this, req_false, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rintro _ e rfl u
      rw [if_pos (by simp [Keeps])] at u
      exact u ▸ rfl
    · have : short.Short.spends s b = ok false := (of_batch s.ch b).trans (congrArg ok (decide_eq_false n))
      simp only [short.Short.step, short.Short.belongs, this, ite_self, req_false, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rintro _ e rfl u
      rw [if_pos (by simp [Keeps])] at u
      exact u ▸ rfl
  own _ _ _ _ set ts m h := let ⟨_, h, _⟩ := h; unled h.batch.toLoaded set ts m nofun
  few b x m hf h := by
    unfold deposit.Ready.signing
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    step as ⟨i, e⟩
    have : decide (b.batch.ch.group.old.len > i) = false := by simp only [decide_eq_false_iff_not]; scalar_tac
    simp only [this, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 rfl
end Refine.Helped.Short

import Refine.MoulinMajority.Proof.Channel.Take
import Refine.MoulinMajority.Proof.OraclesFips
import Refine.MoulinMajority.Proof.Sign.Round
import Refine.MoulinMajority.Proof.Sign.Spend
import Refine.MoulinMajority.Statement.Online
import Shared.Games.Base.Mean
open MoulinMajority
/-! # The claims on the online phase -/
noncomputable section
namespace Refine.Moulin.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Common Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- A party's phase on the batch that ended in H0 stands at a stage of the session program. -/
def Signs (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (s : sign.Signing) : Stage G (Last Bool) → Prop
  | .waits k => ∃ pub ts mu r wt H kf, 3 ≤ H0.l.n ∧ SignAt X .live pub H0 keep p ts mu r wt s H kf ∧ k = lateK X H keep kf false pure
  | .confirms _ => False
  | .ended => Belongs .live H0 s ∧ Closed s.ch
variable {X} {H0 H : Here G} {keep : OutputShares} {p : ReadyBatch} {s : sign.Signing} {l : Line}
theorem Signs.belongs {k} (h : Signs X H0 keep p s k) : Belongs .live H0 s := by
  cases k with
  | waits k => obtain ⟨_, _, _, _, _, _, _, n, h, -⟩ := h; exact h.phase.belongs n h.ch
  | confirms => exact h.elim
  | ended => exact h.1
theorem digest_gives (pk : PK) (m : Bytes) :
    GivesOn X l (digest (fun y => query (.ora (.h y))) pk m) (.ok (Fips.muOf X.core.H pk m)) := by
  rw [X.core_H_fun]; exact Ev.bind' (Ev.ora' _) (Ev.bind' (Ev.ora' _) (Ev.pure' _))
theorem steer_gives (r A mu wt) :
    GivesOn X l (pickOffset r (fun y => query (.ora (.h y))) A mu wt) (.ok (Steer.steerOf r X.core.H A mu wt)) := by
  rw [X.core_H_fun]
  exact Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.pure' _))
theorem lift_next {α : Type} {q : Prg α} {a} (h : GivesOn X l q (.ok a)) : next X ((lift q : Run G α).run H).run l = .done (.ok (a, H)) l :=
  Ev.bind' h (Ev.pure' _)
theorem serve_picks (r A mu wt) : next X ((serve keep (.offsets r A mu wt)).run H).run l = .done (.ok (pickAt X r A mu wt, H)) l := by
  refine lift_next ?_
  have := Ev.map' (X := X) (l := l) (fun (v : Fin 32 → Option Pick) τ => if h : τ < 32 then v ⟨τ, h⟩ else none)
    (Ev.each' 32 (f := fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
      (fun τ => (wt τ).elim none (Steer.steerOf r X.core.H A mu)) fun τ => by
        cases wt τ
        exacts [Ev.pure' _, steer_gives ..])
  convert this using 2
  exact funext fun τ => (dite_eq_ite ..).symm
theorem answered_next (f : PostCommit G Bool) : next X ((late X.K keep (serve keep) f >>= (pure : _ → Run G _)).run H).run l =
    next X ((late X.K keep (serve keep) (answered X f) >>= (pure : _ → Run G _)).run H).run l := by
  unfold answered
  split
  · exact late_ask X H l keep _ _ _ (serve_picks ..)
  · rfl
/-- What Goes says of a round is the step of the session program. -/
theorem steps_of_goes {pub ts mu r wt taken f e} (n : 3 ≤ H0.l.n) (ha : Asked ts) (ph : InPhase H0 ts r H) (hl : l.stored = none)
    (h : Goes X .live pub H0 keep p ts mu r wt taken H f e) :
    Steps (Signs X H0 keep p) (fun _ _ => False) (fun _ m e _ => e = .last m ∨ e = .done false ∧ m = [])
      (next X ((late X.K keep (serve keep) f >>= (pure : _ → Run G _)).run H).run l) e := by
  cases f with
  | fail =>
    rw [late_fail, show H.why = .inconsistent from if_pos (ph.attempts ▸ ha.pos)]
    exact ⟨_, h.1, rfl, h.2, hl⟩
  | done b =>
    obtain ⟨rfl, ⟨v, e1, e2⟩, h1, h2, -⟩ := h
    exact ⟨_, v, e1, .inr ⟨rfl, by rw [e2]; rfl⟩, ⟨h1, h2⟩, hl⟩
  | ask => exact h.elim
  | send m k =>
    obtain ⟨v, ev, lock, h⟩ := h
    rw [late_send]
    dsimp only at h ⊢
    split <;> rename_i u
    · rw [if_pos u] at h
      exact ⟨_, v, h.1, .inl (by rw [ev]; rfl), ⟨h.2.1, by simpa using h.2.2⟩, hl⟩
    · rw [if_neg u] at h
      simp only [Steps, hl]
      exact ⟨v, h.1, by rw [Here.message_getD, ev]; rfl, _, _, _, _, _, _, _, n, h.2,
        congrArg (lateK X _ keep k · pure) (Bool.eq_false_iff.2 lock)⟩
/-- The start of a phase in the session program. -/
theorem online_next (request : Bytes) (hr : request.length < 2 ^ 60) : let m := ((decodeParts request).getD []).getD 2 []
    (∀ ts, Admits H p request m ts → Asked ts → H.l.party ∈ H.l.task.parties → next X ((onlineRun X.K keep p request).run H).run l =
      .wait (if (firstSent X H ts m).Sends then some ((firstSent X H ts m).messageAt X {}) else none)
        (lateK X (firstSent X H ts m) keep (after1 H.l.task H.l.party p ts (muAt X p m)) false pure) l) ∧
    ((∀ ts, ¬ Admits H p request m ts) → next X ((onlineRun X.K keep p request).run H).run l = .done (.error .refused) l) := by
  intro m
  refine ⟨fun ts a ha old => ?_, fun no => ?_⟩
  · have e : decodeParts request = some [H.l.sid, counted ts, m] := by
      have := Code.decodeParts_encode (p := [H.l.sid, counted ts, m]) (a.1 ▸ by omega)
      rwa [← a.1] at this
    clear_value m
    have back := counted_back ts ha.low
    have ln : (counted ts).tail.length = ts.length := by rw [← List.length_map (·.val), back]
    unfold onlineRun
    rw [Ev.get_bind]
    simp only [e, back, ln]
    rw [Ev.run_bind, lift_next (Ev.need_of ⟨trivial, trivial, a.2⟩)]
    dsimp only
    rw [Ev.run_bind, lift_next (Ev.hash' ..)]
    dsimp only
    rw [Ev.set_bind, signingHere_eq, ← bind_pure (late X.K keep (serve keep) _ : Run G _), late_ask X _ l keep _ _ _ (lift_next (digest_gives ..)), late_send]
    have ph := (Admits.phase (X := X) (H := H) (ts := ts) m).sending {} H.l.task.parties false false .other
    have : ¬ (firstSent X H ts m).IsLast := by
      have fs : (firstSent X H ts m).l.fields = [.echo "sign" H.l.task.partyList H.l.task.partyList] := ph.fields ha
      simp [Here.IsLast, fs, show (firstSent X H ts m).l.party = H.l.party from rfl, mem_olds.2 old]
    exact if_neg this
  · unfold onlineRun
    rw [Ev.get_bind]
    split
    · rename_i sid ts msg e
      rw [Ev.run_bind, show next X ((lift _ : Run G Unit).run H).run l = .done (.error .refused) l from Ev.bind_err (Ev.need_not fun u => ?_)]
      refine no (ts.tail.map (·.val)) ⟨?_, u.2.2⟩
      have : encode [sid, ts, msg] = request := by
        rw [decodeParts] at e
        split at e
        · next c => rw [← Option.some.inj e]; exact c.choose_spec
        · cases e
      rw [← u.2.1, ← u.1, show m = msg by simp only [m, e]; rfl, this]
    · rfl

/-- The code's online phase takes the steps of the session program. -/
theorem online (X : Tables) : Online (G := G) X Ready (Signs X) where
  left b H keep p h := let ⟨_, h⟩ := h; left_spec h
  request b H keep p ts m h h1 h2 := let ⟨_, h⟩ := h; request_spec h.toLoaded ts m h2 (by omega) (by simp)
  sign b H keep p request m l h hl h1 h2 := by
    obtain ⟨pub, h⟩ := h
    refine spec_mono (sign_spec (X := X) h request m h1 h2) fun r hs => ?_
    split at hs <;> rename_i first
    · rw [if_neg fun a => a.2 first]; exact hs
    obtain ⟨yes, no⟩ := hs
    have dec {ts} (a : Admits H p (bytes request.val) (bytes m.val) ts) :
        decodeParts (bytes request.val) = some [H.l.sid, counted ts, bytes m.val] := by
      have := Code.decodeParts_encode (p := [H.l.sid, counted ts, bytes m.val]) (a.1 ▸ by rw [bytes_length]; omega)
      rwa [← a.1] at this
    have w := online_next (X := X) (H := H) (keep := keep) (p := p) (l := l) (bytes request.val) (by rwa [bytes_length])
    split <;> rename_i e
    swap
    · exact no fun ts a => e ⟨by rw [dec a]; rfl, first⟩
    rw [e.1] at w
    by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) ts
    · obtain ⟨ts, a⟩ := c
      obtain ⟨s, v, e1, e2, e3, e4⟩ := yes ts a
      rw [w.1 ts a (a.asked h) h.toLoaded.old, e1]
      refine ⟨⟨s, v, rfl, by rw [Here.message_getD, e2]; rfl, _, _, _, _, _, _, _, h.past, e4, rfl⟩, ?_⟩
      rw [if_pos rfl]
      refine ⟨pub, ?_⟩
      have : spent p (bytes request.val) = less p ts := by
        simp only [spent, dec a, less]; rw [show ((some [H.l.sid, counted ts, bytes m.val]).getD []).getD 1 [] = counted ts from rfl,
          counted_back ts (a.asked h).low]
      rwa [this]
    · rw [w.2 fun ts a => c ⟨ts, a⟩, no fun ts a => c ⟨ts, a⟩]
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  rounds b H0 keep p p' h e1 e2 e3 := by
    obtain ⟨_, h⟩ := h
    have hb := h.toLoaded.of_eq e1 e2 e3
    refine ⟨?_, fun s y _ ⟨h1, h2⟩ => ?_, fun _ _ _ _ _ h => h.elim⟩
    · rintro s _ y _ l ⟨pub, ts, mu, r, wt, H, kf, n, hs, rfl⟩ hl
      obtain ⟨⟨z, c⟩, et, tk, cl, -, a1, a2, -⟩ := spec_imp_exists (hs.ch.take_spec hs.flies hs.waits (hs.ne hb) y)
      rw [show some (unframe (bytes y.val)) = some ((unframe (bytes y.val)).1, (unframe (bytes y.val)).2) from rfl,
        lateK_reply X H l keep kf false pure (hs.back rfl) _ _ (hs.ne hb)]
      simp only [Takes] at tk
      generalize H.testAt X _ _ = T at tk ⊢
      obtain ⟨u, w⟩ | x := T
      · obtain ⟨a, rfl, na⟩ := tk
        have bl := hs.phase.belongs n hs.ch
        rw [round_refused bl hb et]
        exact (spec_ok _).2 ⟨a, rfl, na l, ⟨⟨a1 ▸ bl.1, a2 ▸ bl.2⟩, cl⟩, by cases w <;> exact hl.2.1⟩
      · obtain ⟨d, rfl, hd, hc⟩ := tk
        dsimp only
        rw [if_neg fun u => by have := u.1; rw [hs.phase.n] at this; omega, Here.lineAfter,
          if_neg fun u => hb.plain.2.2.2.2 (hs.phase.t ▸ u.2), answered_next]
        exact spec_mono (round_took hs hb ⟨et, hd, hc.afterAt (hs.ne hb) l.host, cl⟩ (by simp)) fun e he =>
          steps_of_goes n hs.asked (hs.after hb ..) hl.2.1 he
    · obtain ⟨⟨z, c⟩, et, rfl, rfl⟩ := spec_imp_exists (h2.take_spec (X := X) y)
      rw [round_refused h1 hb et]
      exact (spec_ok _).2 ⟨rfl, h1, h2⟩
  other b H keep p b' H' keep' p' s k y h h' hs ne := by
    obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'
    have bl := hs.belongs
    have place {b H keep p} (h : Loaded (G := G) .live b H keep p) : placeOf H.l.task H.l.party = H.l.task.partyList.idxOf H.l.party := by
      rw [placeOf, partyList, Task.receiverList, h.plain.2.1, Finset.sort_empty, List.append_nil]
    have : sign.Signing.belongs s b' = ok false := by
      unfold sign.Signing.belongs
      rw [Rust.array_eq, bind_tc_ok]
      split <;> rename_i u
      · have e := h'.toLoaded.rid.symm.trans ((congrArg (bytes ·.val) (of_decide_eq_true u)).trans bl.1)
        have m := ne.resolve_left (not_not.2 e)
        rw [← place h.toLoaded, ← place h'.toLoaded] at m
        rw [decide_eq_false fun v => m ((h'.ch.me.symm.trans (congrArg (·.val) v)).trans bl.2)]
      · rfl
    unfold sign.Signing.round
    simp only [this, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 rfl
end Refine.Moulin.Sign

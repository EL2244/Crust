import Refine.MoulinHelped.Proof.Channel.Take
import Refine.MoulinHelped.Proof.OraclesFips
import Refine.MoulinHelped.Proof.Sign.Round
import Refine.MoulinHelped.Proof.Sign.Spend
import Refine.MoulinHelped.Statement.Agree
import Shared.Games.Base.Mean
open MoulinHelped
/-! # The claims on the online phase -/
noncomputable section
namespace Refine.Helped.Sign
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
    GivesOn X l (digest (fun y => query (.ora (.h y))) pk m) (.ok (Moulin.Fips.muOf X.core.H pk m)) := by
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
theorem Admits.decode {request m k ts} (a : Admits H p request m k ts) (hr : request.length < 2 ^ 60) :
    decodeParts request = some [H.l.sid, counted ts, m, [k]] := by
  have := Code.decodeParts_encode (p := [H.l.sid, counted ts, m, [k]]) (a.1 ▸ by omega)
  rwa [← a.1] at this
/-- The session program refuses a request that is not admitted. -/
theorem online_refused {request m : Bytes} {k : Fin 256} (em : ((decodeParts request).getD []).getD 2 [] = m)
    (ek : ((decodeParts request).getD []).getD 3 [] = [k]) (no : ∀ ts, ¬ Admits H p request m k ts) :
    next X ((onlineRun X.K keep p request).run H).run l = .done (.error .refused) l := by
  unfold onlineRun
  rw [Ev.get_bind]
  split
  · rename_i sid ts msg kind e
    rw [Ev.run_bind, show next X ((lift _ : Run G Unit).run H).run l = .done (.error .refused) l from Ev.bind_err (Ev.need_not fun u => ?_)]
    refine no (ts.tail.map (·.val)) ⟨?_, fun c => by simpa [c] using u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1⟩
    have : encode [sid, ts, msg, [kind]] = request := by
      rw [decodeParts] at e
      split at e
      · next c => rw [← Option.some.inj e]; exact c.choose_spec
      · cases e
    rw [e] at em ek
    rw [← u.2.1, ← u.1, ← em, ← ek, ← this]; rfl
  · rfl
/-- An admitted request opens its phase. -/
theorem online_opens {request m : Bytes} {k : Fin 256} {ts} (a : Admits H p request m k ts) (ha : Asked ts) (hr : request.length < 2 ^ 60)
    (hk : k = 2 ∨ k = 1 ∧ H.l.party ∈ H.l.task.signers) : next X ((onlineRun X.K keep p request).run H).run l =
      next X (((if k = 1 then (fun | Last.done _ => .done false | .last m => .last m) <$> lateShort X.K keep (serve keep) (fastSigning H.l.task H.l.party p ts m)
        else late X.K keep (serve keep) (signingHere H.l.task H.l.party p ts m)) : Run G (Last Bool)).run (opened X H p.maskedKey ts m k)).run l := by
  have back := counted_back ts ha.low
  have ln : (counted ts).tail.length = ts.length := by rw [← List.length_map (·.val), back]
  unfold onlineRun
  rw [Ev.get_bind]
  simp only [a.decode hr, back, ln]
  rw [Ev.run_bind, lift_next (Ev.need_of ⟨trivial, trivial, hk.symm.imp_left (·.1), Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero ha.pos, ha.le⟩,
    a.2.2.1, a.2.2.2, fun c => (hk.resolve_left fun e => by simp [e] at c).2⟩)]
  dsimp only
  rw [Ev.run_bind, lift_next (Ev.hash' ..)]
  dsimp only
  rw [Ev.set_bind]
  simp only [decide_eq_true_eq]
  rfl
/-- The start of a long phase in the session program. -/
theorem online_next {request m : Bytes} {ts} (a : Admits H p request m 2 ts) (ha : Asked ts) (hr : request.length < 2 ^ 60) (old : H.l.party ∈ H.l.task.parties) :
    next X ((onlineRun X.K keep p request).run H).run l =
      .wait (if (firstSent X H p.maskedKey ts m).Sends then some ((firstSent X H p.maskedKey ts m).messageAt X {}) else none)
        (lateK X (firstSent X H p.maskedKey ts m) keep (after1 H.l.task H.l.party p ts (muAt X p m)) false pure) l := by
  rw [online_opens a ha hr (.inl rfl), if_neg (by decide), signingHere_eq, ← bind_pure (late X.K keep (serve keep) _ : Run G _),
    late_ask X _ l keep _ _ _ (lift_next (digest_gives ..)), late_send]
  have ph := (Admits.phase (X := X) (H := H) (d := p.maskedKey) (ts := ts) m).sending {} H.l.task.parties false false .other
  have : ¬ (firstSent X H p.maskedKey ts m).IsLast := by
    have fs : (firstSent X H p.maskedKey ts m).l.fields = [.echo "sign" H.l.task.partyList H.l.task.partyList] := ph.fields ha
    simp [Here.IsLast, fs, show (firstSent X H p.maskedKey ts m).l.party = H.l.party from rfl, mem_olds.2 old]
  exact if_neg this

/-- The rounds of a long phase take the steps of the session program. -/
theorem signing_rounds {b : sign.Batch} (hb : Loaded .live b H0 keep p) :
    Rounds X none (Signs X H0 keep p) (fun _ _ => False) (fun _ m e _ => e = .last m ∨ e = .done false ∧ m = [])
      fun s y _ => sign.Signing.round (X := X.ext) s b y := by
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
/-- A batch of another session or place is refused. -/
theorem signing_other {b b' : sign.Batch} {H' : Here G} {keep' p' k} (h : Loaded .live b H keep p) (h' : Loaded .live b' H' keep' p') (hs : Signs X H keep p s k)
    (ne : H'.l.sid ≠ H.l.sid ∨ H'.l.task.partyList.idxOf H'.l.party ≠ H.l.task.partyList.idxOf H.l.party) (y : Slice U8) :
    sign.Signing.round (X := X.ext) s b' y = ok (.Err .Task, s) := by
  have bl := hs.belongs
  have place {b H keep p} (h : Loaded (G := G) .live b H keep p) : placeOf H.l.task H.l.party = H.l.task.partyList.idxOf H.l.party := by
    rw [placeOf, partyList, Task.receiverList, h.plain.2.1, Finset.sort_empty, List.append_nil]
  have : sign.Signing.belongs s b' = ok false := by
    unfold sign.Signing.belongs
    rw [Rust.array_eq, bind_tc_ok]
    split <;> rename_i u
    · have e := h'.rid.symm.trans ((congrArg (bytes ·.val) (of_decide_eq_true u)).trans bl.1)
      have m := ne.resolve_left (not_not.2 e)
      rw [← place h, ← place h'] at m
      rw [decide_eq_false fun v => m ((h'.ch.me.symm.trans (congrArg (·.val) v)).trans bl.2)]
    · rfl
  unfold sign.Signing.round
  simp only [this, req_false, try_err, try_back, bind_tc_ok]
end Refine.Helped.Sign

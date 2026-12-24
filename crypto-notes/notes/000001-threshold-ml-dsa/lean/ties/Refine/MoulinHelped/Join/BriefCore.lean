import Refine.MoulinHelped.Join.BriefPaid
import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.SettleSend
import Refine.MoulinHelped.Join.TakeArc
import Refine.MoulinHelped.Join.TakePre
open Moulin MoulinMajority MoulinHelped
/-! # One round of a short phase, in the game's steps and in the session -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem brief_noDraw (e : ℕ) (x : Vals) (F : PostCommit G Unit) (s : State G) : NoDraw (State.fastSettle bared e x F s) := by
  induction F generalizing s with
  | done | fail => exact .ret _
  | send m k _ => simp only [State.fastSettle]; cases s.runs[e]? <;> exact .ret _
  | ask y k ih =>
    simp only [State.fastSettle]
    cases s.runs[e]? with
    | none => exact .ret _
    | some a => exact (serve_noDraw s a y).bind fun y => ih _ _
theorem brief_head (e : ℕ) (x : Vals) (a : OnlineRun G) (F : PostCommit G Unit) (s : State G) (ha : s.runs[e]? = some a) :
    Tables.valueOf X.ora (State.fastSettle bared e x F s) =
      Tables.valueOf X.ora (State.fastSettle bared e x (lateHead X a F s).1 (lateHead X a F s).2) := by
  induction F generalizing s with
  | done | fail | send => rfl
  | ask y k ih =>
    simp only [State.fastSettle, ha, Option.elim, lateHead]
    rw [ev_bind]
    exact ih _ _ (by show (Tables.valueOf X.ora (s.serve a y)).2.runs[e]? = some a; rw [serve_runs]; exact ha)
/-- Calls for picks leave the game's state and the session's line as they are. -/
theorem brisk_head {n} (K : Kem) (keep : OutputShares) (rest : Last Unit → Run G β) (a : OnlineRun G) {F : PostCommit G Unit} (hF : Brisk n F) (s : State G) :
    (lateHead X a F s).2 = s ∧ Brisk n (lateHead X a F s).1 ∧ ∀ H L, next X (Run.prog (lateShort K keep (serve keep) F >>= rest) H) L =
      next X (Run.prog (lateShort K keep (serve keep) (lateHead X a F s).1 >>= rest) H) L := by
  induction F with
  | done | fail | send => exact ⟨rfl, hF, fun _ _ => rfl⟩
  | ask y k ih =>
    obtain ⟨hy, hk⟩ := hF
    cases y <;> first | cases hy | skip
    rename_i r A mu wt
    have e : (Tables.valueOf X.ora (s.serve a (.offsets r A mu wt))).2 = s := by simp only [State.serve, ev_map']
    have := ih _ (hk (Tables.valueOf X.ora (s.serve a (.offsets r A mu wt))).1)
    simp only [lateHead, e]
    refine ⟨this.1, this.2.1, fun H L => (this.2.2 H L) ▸ ?_⟩
    show next X (Run.prog ((serve keep (.offsets r A mu wt) >>= fun y => lateShort K keep (serve keep) (k y)) >>= rest) H) L = _
    rw [LawfulMonad.bind_assoc (m := StateT (Here G) Prg), next_run_bind, (serve_ends X keep s a _ (fun _ _ h => by cases h) H L).2]
/-- The message that a round shows, and the message in full. -/
def briefShown (m : Outgoing G OutputShares) (full y : Vals) : Vals := if m.holds full then m.shown y else 0
/-- The game's state after a round of run e. -/
def briefStaged (s : State G) (e : ℕ) (a : OnlineRun G) (m : Outgoing G OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit) (y : Vals) : State G :=
  { s with runs := s.runs.set e { a with log := (m, { sum := briefShown m (s.last a) y }) :: a.log }
           fast := { s.fast with waits := (e, kf) :: s.fast.waits
                                 marks := if m.holds (s.last a) then ((a.party, a.transcript), y) :: s.fast.marks else s.fast.marks } }
theorem brief_send (e : ℕ) (x : Vals) (m : Outgoing G OutputShares) (kf) (s : State G) (a : OnlineRun G) (ha : s.runs[e]? = some a) :
    Tables.valueOf X.ora (State.fastSettle bared e x (.send m kf) s) = let y := (m.body (additiveShares a.transcript.task a.party a.own.2)).sum + x
      (.sent { sum := briefShown m (s.last a) y }, briefStaged s e a m kf y) := by
  simp only [State.fastSettle, ha, Option.elim, bared, State.bare, ev_map', ev_pure', briefShown, briefStaged]
  split <;> rfl
theorem pads_alike {b : GameState G × Safe G × KemState G} {f : Feed} {L : Line} {l : Link G} {H : Here G} (ht : l.task = H.l.task) (hs : l.party = H.l.party)
    (hSec : Secrets b.2.1 l H) (hn : 1 ≤ l.n) : AlikeL k X ch b f L (l.pads false) (H.padsOn H.l.task.signers l.digest) := by
  unfold Link.pads Here.padsOn
  simp only [← ht, ← hs, Bool.false_eq_true, not_false_eq_true, true_or, and_true]
  refine (AlikeL.mapM _ fun j hj => ?_).map _
  have hj := (mem_sort _).1 (List.mem_of_mem_filter hj)
  have key := (hSec.keys j (List.mem_append_left _ ((mem_sort _).2 (l.task.keepers_old (mem_of_mem_erase hj)))) (ne_of_mem_erase hj) (.inl hn)).1
  have one (h : Bool) (y : List Bytes) : AlikeL k X ch b f L (safely (.onlinePad (l.keys j) y h))
      (drawnOf h <$> prfAt (H.keys j) "pad" (y ++ [le 8 (modulus h)])) :=
    ⟨drawnOf h (X.fn (.prf (H.keys j) (label "pad") (encode (y ++ [le 8 (modulus h)])))), by rw [runC_safely, safeAt_late, key], endsP_map (endsP_query (ends_fn _ _)) _⟩
  exact ((one false _).map _).seq (one true _)
theorem vault_onward {b : GameState G × Safe G × KemState G} {f : Feed} {l : Link G} {x : Vals} (hx : runC ch (vaultH k X ch) (l.pads false) b f = (x, b, f))
    {e} (he : l.runBelow = .inr e) (hs : l.fast = true) (r q) : vaultAt k X ch (.step l r q) b f =
      (let w := coreAt X ch (.fastNext e r (x + l.extra)) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) := by
  rw [vaultAt_eq]
  simp only [Vault.answer, he, hs, Sum.elim_inr, if_true]
  rw [Msg.runC_bind, hx]; rfl
theorem vault_brief {b : GameState G × Safe G × KemState G} {f : Feed} {l : Link G} {x : Vals} (hx : runC ch (vaultH k X ch) (l.pads false) b f = (x, b, f))
    (e ts msg) : vaultAt k X ch (.fastSign l e ts msg) b f = (let w := coreAt X ch (.fastSign e ts msg x) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) := by
  rw [vaultAt_eq]
  simp only [Vault.answer]
  rw [Msg.runC_bind, hx]; rfl
theorem coreAt_onward (e : ℕ) (r : Broadcast G) (x : Vals) (z : GameState G) (f : Feed) (a : OnlineRun G) (kf) (ha : z.2.runs[e]? = some a)
    (hk : z.2.fast.waits.lookup e = some kf) : coreAt X ch (.fastNext e r x) z f =
      (let g := Tables.valueOf X.ora (State.fastSettle bared e x (kf r 0) { z.2 with
        runs := z.2.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := z.2.fast.waits.filter (·.1 ≠ e) })
       (g.1, (z.1, g.2), f)) := by
  obtain ⟨w, s⟩ := z
  simp only at ha hk
  simp only [coreAt, StepCall.answer, State.answer, ha, hk]
  rw [runC_map_ev ch X.ora (brief_noDraw ..)]
/-- The step that the steps send next. -/
def stepOf : PostCommit G Unit → Step | .send m _ => m.step | _ => .other
theorem peek_noDraw (a : OnlineRun G) (s : State G) (F : PostCommit G Unit) : NoDraw (State.peek realHooks a s F) := by
  induction F with
  | ask z k ih => exact (serve_noDraw s a z).bind fun y => ih _
  | _ => exact .ret _
theorem peek_head {n} (a a' : OnlineRun G) (s s' : State G) {F : PostCommit G Unit} (h : Brisk n F) :
    Tables.valueOf X.ora (State.peek realHooks a s F) = stepOf (lateHead X a' F s').1 := by
  induction F with
  | ask z k ih =>
    obtain ⟨hz, h⟩ := h
    cases z <;> first | cases hz | skip
    rename_i r A mu wt
    have e (s s' : State G) (a a' : OnlineRun G) : Tables.valueOf X.ora (s.serve a (.offsets r A mu wt)) =
        ((Tables.valueOf X.ora (s'.serve a' (.offsets r A mu wt))).1, s) := by simp only [State.serve, ev_map']
    rw [lateHead, e s' s' a' a', ← ih _ (h _), State.peek, ev_bind]
    erw [e s s' a a']
  | _ => rfl
theorem vaultAt_peek (e : ℕ) (r : Broadcast G) (b : GameState G × Safe G × KemState G) (f : Feed) {a kf} (ha : b.1.2.runs[e]? = some a)
    (hk : b.1.2.fast.waits.lookup e = some kf) :
    vaultAt k X ch (.peek e r) b f = (Tables.valueOf X.ora (State.peek realHooks a b.1.2 (kf r 0)), b, f) := by
  obtain ⟨⟨w, s⟩, b⟩ := b
  show (let y := coreAt X ch (.move (.online (.peek e r))) (w, s) f; (y.1, (y.2.1, b), y.2.2)) = _
  have : (StepCall.move (.online (.peek e r))).answer (w, s) = (fun y => (y, w, s)) <$> State.peek realHooks a s (kf r 0) := by
    show _ <$> (_ <$> State.answer realHooks (.peek e r) s) = _
    simp only at ha hk
    simp only [State.answer, ha, hk, Functor.map_map]
  simp only [coreAt, this]
  rw [runC_map_ev ch X.ora (peek_noDraw ..)]
theorem Paid.head {t i e o keep n m pk u v} (a : OnlineRun G) (s : State G) {F : PostCommit G Unit} (hB : Brisk m F) (h : Paid t i e o keep n pk u v F) :
    Paid t i e o keep n pk u v (lateHead X a F s).1 := by
  induction F generalizing s with
  | ask x k ih =>
    obtain ⟨hx, hB⟩ := hB
    cases x <;> first | cases hx | skip
    exact ih _ _ (hB _) (h _ (served_fair X s a _ _ _ _))
  | _ => exact h
theorem facts_congr {m : Vals} {d : ℕ → Fp} (h : ∀ k < 2816, (m k).1 = d k) (ts w) (y : Step) : factsOf m ts w y = factsOf (ofP d) ts w y := by
  cases y
  case testValue y =>
    have same {n : ℕ} {u v : ℕ → Fp} (h : ∀ i < n, u i = v i) : MoulinHelped.pack [(false, n)] (ofP u) = MoulinHelped.pack [(false, n)] (ofP v) := by
      simp only [MoulinHelped.pack, Bool.false_eq_true, if_false]
      congr 2
      exact Finset.sum_congr rfl fun i hi => congrArg (fun y : Fp => y.val * _) (h i (mem_range.1 hi))
    simp only [factsOf]
    rw [same (n := 2816) (u := fun n => slot (fun k => (m k).1) (n / 256) (n % 256)) (v := fun n => slot (fun k => (ofP d k).1) (n / 256) (n % 256))
      fun n hn => congrArg (ntt · _) (funext fun i => h _ (by have := i.2; omega))]
  all_goals rfl
/-- The context on the last one y, the facts m and the reply. -/
def maskOf (y m common : Bytes) : Bytes := List.ofFn (X.fn (.hash (encode [label "mask", y, m, common])))
theorem mask_ends (y m common : Bytes) (L : Line) : EndsP X (hashAt "mask" [y, m, common]) L (.ok (maskOf X y m common)) L :=
  endsP_map (X := X) (endsP_query (X := X) (ends_fn (X := X) (.hash (encode [label "mask", y, m, common])) L)) List.ofFn
/-- The session's state after a round on the context cx. -/
def Here.briefed (H : Here G) (m : Outgoing G OutputShares) (y : Vals) (cx : Bytes) : Here G := let H1 := H.staged m.step
  { H1 with l := { H1.l with last := { sum := briefShown m H.full y } }, full := if m.holds H.full then y else H.full
            passed := decide (m.holds H.full), echo := m.echo, lists := m.lists, spread := m.spread, context := cx }
theorem short_send_next (K : Kem) (keep : OutputShares) (m : Outgoing G OutputShares) (kf) (H : Here G) (L : Line) {cx : Bytes} (hc : EndsP X (H.padOn m.step) L (.ok cx) L)
    {x : Vals} (hx : EndsP X (H.padsOn H.l.task.signers cx) L (.ok x) L) {msg : Bytes} : let y := (m.body (additiveShares H.l.task H.l.party keep)).sum + x
    exec X ((H.staged m.step).message { sum := briefShown m H.full y }).run L = (.ok (.ok msg), L) →
    next X (Run.prog (lateShort K keep (serve keep) (.send m kf) >>= fun e => pure (briefEnd e)) H) L =
      if lastOf (H.staged m.step).l = true then .done (.ok (.last msg, H.briefed m y cx)) L
      else .wait (if (H.staged m.step).Sends then some msg else none) (Paused.prog ⟨H.briefed m y cx, fun got => briefEnd <$>
        (Here.answer K false got >>= Here.onward fun r l => lateShort K keep (serve keep) (kf r l))⟩) L := by
  intro y hm
  have hmsg (H') : EndsR X (lift ((H.staged m.step).message { sum := briefShown m H.full y }) : Run G Bytes) H' L (.ok (msg, H')) L :=
    endsR_lift (X := X) ⟨hm, next_of_exec X _ L _ _ rfl hm⟩
  have e : next X (Run.prog (Here.sendShort K m keep) H) L = next X (Run.prog ((H.staged m.step).send K msg false) (H.briefed m y cx)) L := by
    unfold Here.sendShort
    rw [next_run_bind_ok X (endsR_get H L), next_run_bind_ok X (endsR_lift hc)]
    erw [next_run_bind_ok X (endsR_lift (p := H.padsOn H.l.task.signers cx) hx)]
    have := hmsg H
    by_cases c : m.holds H.full <;> simp only [briefShown, Here.briefed, c, show (H.staged m.step).full = H.full from rfl, if_true, if_false] at this ⊢ <;>
      erw [next_run_bind_ok X this, next_run_bind_ok X (endsR_set ..)] <;> rfl
  rw [lateShort, next_run_bind, next_run_bind, e, Here.send]
  by_cases c : lastOf (H.staged m.step).l = true
  · rw [if_pos c]; erw [if_pos c]; rfl
  · rw [if_neg c]; erw [if_neg c, next_run_bind, next_trade]
    dsimp only
    congr 1
end Refine.Helped

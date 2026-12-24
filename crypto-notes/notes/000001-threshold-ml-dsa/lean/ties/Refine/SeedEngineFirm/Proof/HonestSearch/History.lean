import Refine.SeedEngineFirm.Proof.HonestSearch.Message
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeLogs
/-! # Each message in the log comes from an earlier state, whose memory has stayed -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Honest (Beside)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {D : Desk} {o : Option Bytes}
variable {s : ℕ} {z : Member}

/-- z is the state before message s of x, and y the state after it. -/
structure Past (aes : Cipher) (k : keys.Keys) (x : Member) (s : ℕ) (z y : Member) : Prop where
  reached : Member.Reached aes z
  fits : z.On k ∧ z.now = .Working ∧ z.done + 1 = s
  round : z.round aes k = .ok (.ok x.sent[s]!, y)
  same : z.plan = x.plan ∧ z.me = x.me ∧ z.rid = x.rid ∧ z.crew = x.crew ∧ z.setup = x.setup ∧ z.views <+: x.views
  tracks : Tracks z
  frozen : Frozen x.plan s x.done y.mem x.mem
  weights : rounds x.plan ≤ s + 1 → y.link.map (·.weights) = x.link.map (·.weights)
  tally : rounds x.plan = s + 1 → (x.sent.length = s + 1 → x.phase = .Working → x.tally.map (·.entry) = y.tally.map (·.entry)) ∧
    (s + 1 < x.sent.length → ∃ t ∈ y.tally, t.entry <:+ x.sent[s + 1]!)
def History (aes : Cipher) (k : keys.Keys) (x : Member) (D : Desk) (o : Option Bytes) : Prop := Live x → Once x.plan →
  (x.phase = .Working → Tracks x) ∧ (∀ s, 1 ≤ s → s ≤ x.done → (D.log.getD s []).getD (Honest.rank x) [] = x.sent[s]!) ∧
  (∀ out ∈ o, x.phase = .Working → x.sent[x.done + 1]! = out) ∧ ∀ s, 1 ≤ s → s < x.sent.length → ∃ z y, Past aes k x s z y
/-- A call that changes the memory between messages. -/
theorem History.later (H : History aes k x D none) (G : Good x) (lt : x.sent.length ≤ x.done + 1) (rd : x.stage = .Ready ∨ x.stage = .Prepared)
    {m : Mem} {w} (p : ∀ w, ¬ Later x.plan x.done w → m.points w = x.mem.points w)
    (u : ∀ p < x.plan.steps.val.length, ∀ u ∈ (step x.plan p).public, m.publics u.val = x.mem.publics u.val) :
    History aes k { x with mem := m, waiting := w } D none := fun L O => by
  obtain ⟨h1, h2, -, h4⟩ := H L O
  have h := G.1.1
  refine ⟨fun ph a ha => ?_, h2, nofun, fun s s1 s2 => ?_⟩
  · obtain ⟨np, A, -⟩ := (G.2 L.1).2.2 ph
    replace A := A (rd.resolve_right np)
    obtain ⟨r, op, -⟩ := A.works.has ha
    obtain ⟨l1, l2⟩ := Works.bounds h A.works ha op.le
    exact (chain_still h L.2.1 r (still_later L.2.1 p u) op l1 l2 fun _ _ => rfl).symm.trans (h1 ph a ha)
  · obtain ⟨z, y, q⟩ := h4 s s1 s2
    have sd : s ≤ x.done := by dsimp only at s2; omega
    refine ⟨z, y, q.reached, q.fits, q.round, q.same, q.tracks, q.frozen.later h L.2.1 sd (fun w n => p w fun t => n ?_) u, q.weights, q.tally⟩
    exact t.imp (fun t => ⟨t.1, t.2.imp sd.trans fun t => ⟨t.1, t.2.imp fun _ t => ⟨t.1, sd.trans t.2⟩⟩⟩) fun t => ⟨t.1, Nat.lt_of_le_of_lt (Nat.succ_le_succ sd) t.2⟩
theorem history_round (R : Member.Reached aes x) (H : History aes k x D none) (fit : x.On k) (n : x.now = .Working) {out}
    (e : x.round aes k = .ok (.ok out, y)) : History aes k y D (some out) := fun L O => by
  have G := reached_good R
  have h := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have b : x.plan.run = false := (round_keeps G n e).1 ▸ L.2.1
  have lx : Live x := ⟨ns, b, .inr (.inl ph)⟩
  obtain ⟨lv, T, s0, st, ls, -⟩ := ((reached_held R).2 ns b).2.1 ph
  obtain ⟨-, qd, -⟩ := reached_settled R lx
  obtain ⟨w1, -⟩ := round_writes G n b T e
  obtain ⟨-, u, v, t', body, rest, e1, e2, e3, eo, ey⟩ := round_parts G n b e
  obtain ⟨rd, hd, -, m, w, o, l, ls', t, ey', -⟩ := round_ok G n b T e
  obtain rfl : s0 = x.done := (st.resolve_right fun c => nomatch rd.symm.trans c.1).2
  obtain ⟨h1, h2, -, h4⟩ := H lx (by rw [ey'] at O; exact O)
  obtain ⟨tr, lk⟩ := round_track G n b qd T (h1 ph) e
  have old {s} (hs : s < x.sent.length) : (x.sent ++ [out])[s]! = x.sent[s]! := bang_snoc hs
  have new : (x.sent ++ [out])[x.done + 1]! = out := by rw [bang (by simp [ls])]; simp [← ls]
  have tl : rounds x.plan = x.done + 1 → ∃ p ∈ x.tally, p.entry <:+ out := fun r => by
    obtain ⟨e1', e2', -⟩ := batch_tally h b
    obtain ⟨m1, w1, o1, st1, l1, rfl, -⟩ := prepare_ok G.1 (((G.2 ns).2.2 ph).2.1 rd) T e1
    obtain ⟨h2, st2, l2, rfl⟩ := vectors_keeps e2
    have c1 : commitIn x.plan (x.done + 1) = none := by
      rw [commitIn, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
      intro c hc
      obtain rfl : c = 0 := by simpa [e1'] using hc
      exact fun t => by have := of_decide_eq_true t; omega
    have c2 : (revealIn x.plan (x.done + 1)).isSome := by
      rw [revealIn, if_neg (by omega), commitIn, List.getLast?_isSome]
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (show 0 < _ by omega), decide_eq_true (by omega)⟩)
    simp only [Member.tail, c1, Option.elim_none, pure_bind, c2, if_true, Member.reveal] at e3
    cases q : x.tally with
    | none => simp only [q] at e3; cases halts_pure.1 e3
    | some p =>
      simp only [q] at e3
      split at e3 <;> cases halts_pure.1 e3
      exact ⟨p, rfl, eo ▸ List.suffix_append ..⟩
  subst ey'
  refine ⟨fun _ => tr, fun s s1 s2 => (h2 s s1 s2).trans (old (by dsimp only at s2; omega)).symm, fun _ e _ => Option.some.inj e ▸ new,
    fun s s1 s2 => ?_⟩
  by_cases c : s < x.sent.length
  · obtain ⟨z, y, q⟩ := h4 s s1 c
    have sd : s ≤ x.done := by omega
    refine ⟨z, y, q.reached, q.fits, (old c).symm ▸ q.round, q.same, q.tracks, q.frozen.later h b sd (fun a na => w1.1 a fun t => na ?_)
      fun _ _ _ _ => congrFun w1.2 _, fun r => (q.weights r).trans lk.symm, fun r => ⟨fun a => by simp at a; omega, fun _ => ?_⟩⟩
    · refine t.elim (fresh_later h qd sd) fun t => .inr ⟨t.2, ?_⟩
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 t.1
      obtain ⟨c1, c2⟩ := List.mem_filter.1 (List.mem_of_getLast? ec)
      obtain ⟨e1', e2', -⟩ := batch_tally h b
      obtain rfl : c = 0 := by simpa [e1'] using c1
      have : (tallies x.plan)[0]!.commit.val = x.done + 1 := of_decide_eq_true c2
      have e2' : (tallies x.plan)[0]!.commit.val + 1 = rounds x.plan := e2'
      show s + 1 < rounds x.plan
      omega
    · replace r : rounds x.plan = s + 1 := r
      obtain rfl : s = x.done := by omega
      obtain ⟨p, hp, sf⟩ := tl r
      have := (q.tally r).1 ls ph
      rw [Option.mem_def.1 hp] at this
      obtain ⟨p', e', ep⟩ := Option.map_eq_some_iff.1 this.symm
      exact ⟨p', e', ep ▸ new.symm ▸ sf⟩
  · obtain rfl : s = x.done + 1 := by simp at s2; omega
    exact ⟨x, _, R, ⟨fit, n, rfl⟩, new.symm ▸ e, ⟨rfl, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, h1 ph, .refl (Nat.lt_succ_self _), fun _ => rfl,
      fun _ => ⟨fun _ _ => rfl, fun a => by simp at a; omega⟩⟩
theorem weigh_keeps {y : Party} (h : FirmOk y.plan) (late : rounds y.plan ≤ y.done + 1) {o} (e : y.weigh = .ok o) : o = y.link := by
  unfold Party.weigh at e
  split at e
  · split at e
    · next t => obtain ⟨l, hl, t⟩ := t; have := late_link h hl; omega
    · exact (halts_pure.1 e).symm
  · first | exact (halts_pure.1 e).symm | exact (halts_pure.1 e).symm.trans (Eq.symm ‹_›)
theorem tail_entry (x : Member) (r : ℕ) (b : Bytes) (w : (x.takeTail r b).2.phase = .Working) (c : revealIn x.plan r = none) :
    (x.takeTail r b).2.tally.map (·.entry) = x.tally.map (·.entry) := by
  have root : (x.takeRoot b).2.tally.map (·.entry) = x.tally.map (·.entry) := by
    unfold Member.takeRoot
    split
    · next p e => split; exacts [by rw [e]; rfl, rfl]
    · rfl
  simp only [Member.takeTail, c, Option.elim_none, ite_self]
  split; exacts [root, rfl]
theorem history_taken (R : Member.Reached aes x) {out} (H : History aes k x D (some out)) (n : x.now = .Working) {reply a D' m}
    (e : x.taken reply = .ok a) (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase) (lg : D'.log = D.log ++ [m]) (ll : D.log.length = x.done + 1)
    (em : m[Honest.rank x]! = out) : History aes k a.2 D' none := fun L O => by
  have G := reached_good R
  have h := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have b : x.plan.run = false := (taken_phase n e).1 ▸ L.2.1
  obtain ⟨lv, T, s0, st, ls, -⟩ := ((reached_held R).2 ns b).2.1 ph
  obtain ⟨sent, ok, len, g, o, t, p, f, l, more, -, ea, -⟩ := taken_ok G n T e go
  obtain rfl : s0 = x.done + 1 := (st.resolve_left fun c => nomatch sent.symm.trans c.1).2
  replace O : Once x.plan := by rw [ea] at O; exact O
  obtain ⟨h1, h2, h3, h4⟩ := H ⟨ns, b, .inr (.inl ph)⟩ O
  obtain ⟨hd, A⟩ := ((G.2 ns).2.2 ph).2.2 sent
  have T1 : Tracks { x with mem := x.afterPlaces reply, views := x.views ++ [g] } := fun u hu => by
    obtain ⟨r, op, -⟩ := A.works.has hu
    obtain ⟨l1, l2⟩ := Works.bounds h A.works hu (Nat.le_of_lt_succ op)
    exact (chain_still h b r (still_taken h O hd ok) op l1 l2 fun r hr => (bang_snoc (by omega)).symm).symm.trans (h1 ph u hu)
  have more' : (f = .Working → Tracks a.2) ∧ (rounds x.plan ≤ x.done + 2 → o = x.link) ∧
      (rounds x.plan = x.done + 2 → f = .Working → t.map (·.entry) = x.tally.map (·.entry)) := by
    unfold Member.taken at e
    dsimp only at e
    rw [if_neg (not_not.2 sent), if_neg (not_not.2 len), if_neg ok] at e
    obtain ⟨o', e1, e⟩ := halts_bind.1 e
    generalize hy : Member.takeTail _ _ _ = q at e
    have tl : q.2.phase = .Working → revealIn x.plan (x.done + 1) = none → q.2.tally.map (·.entry) = x.tally.map (·.entry) := by
      rw [← hy]; exact tail_entry _ (x.done + 1) _
    obtain ⟨t', p', f', eq, -⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
    have none : rounds x.plan = x.done + 2 → revealIn x.plan (x.done + 1) = none := fun r => by
      obtain ⟨e1', e2', -⟩ := batch_tally h b
      rw [revealIn, if_neg (by omega), commitIn, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
      intro c hc
      obtain rfl : c = 0 := by simpa [e1'] using hc
      exact fun t => by have := of_decide_eq_true t; omega
    have wk := fun r => weigh_keeps (y := { x.toParty with mem := x.afterPlaces reply, g := _, done := x.done + 1, stage := .Ready }) h r e1
    split at e
    · next c =>
      cases halts_pure.1 e
      have e' := ea.symm.trans eq
      refine ⟨fun w => absurd (by rw [ea, w, ph]) (go.resolve_left c), fun r => (congrArg (·.link) e').trans (wk r), fun r w => ?_⟩
      exact (congrArg (·.tally.map (·.entry)) ea).symm.trans (tl (by rw [ea]; exact w) (none r))
    obtain ⟨⟨c, l'⟩, e2, e⟩ := halts_bind.1 e
    cases halts_pure.1 e
    have e' : q.2.link = o ∧ q.2.tally = t ∧ q.2.phase = f ∧ q.2.views = x.views ++ [g] :=
      ⟨congrArg (·.link) ea, congrArg (·.tally) ea, congrArg (·.phase) ea, congrArg (·.views) ea⟩
    refine ⟨fun w => ?_, fun r => e'.1.symm.trans ((congrArg (·.link) eq).trans (wk r)), fun r w => e'.2.1 ▸ tl (e'.2.2.1.trans w) (none r)⟩
    obtain rfl : c = true := by by_contra c; simp [c, e'.2.2.1, w, ph] at go
    refine fold_track (x := q.2) ?_ e2
    have v := e'.2.2.2
    rw [eq] at v ⊢
    exact fun u hu => v ▸ T1 u hu
  have t1 := more'.1
  rw [ea] at t1 ⊢
  refine ⟨t1, fun s s1 s2 => ?_, nofun, fun s s1 s2 => ?_⟩
  · change ((D'.log).getD s []).getD (Honest.rank x) [] = _
    by_cases c : s ≤ x.done
    · rw [lg, List.getD_append _ _ _ _ (by omega)]; exact h2 s s1 c
    · obtain rfl : s = x.done + 1 := by dsimp only at s2; omega
      rw [lg, List.getD_append_right _ _ _ _ ll.le, ll, Nat.sub_self, List.getD_cons_zero, h3 out rfl ph, ← em]
      simp [List.getD, List.getElem!_eq_getElem?_getD]; rfl
  · obtain ⟨z, y, q⟩ := h4 s s1 s2
    replace s2 : s < x.sent.length := s2
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q.same
    refine ⟨z, y, q.reached, q.fits, q.round, ⟨q1, q2, q3, q4, q5, q6.trans (List.prefix_append ..)⟩, q.tracks,
      q.frozen.taken h b O hd ok (by omega), fun r => ?_, fun r => ⟨fun c w => ?_, (q.tally r).2⟩⟩
    · replace r : rounds x.plan ≤ s + 1 := r
      exact (q.weights r).trans (congrArg _ (more'.2.1 (by omega)).symm)
    · replace r : rounds x.plan = s + 1 := r
      replace c : x.sent.length = s + 1 := c
      exact (more'.2.2 (by omega) w).trans ((q.tally r).1 c ph)

theorem beside_history (W : Words64) (B : Below) (S : SafeFirm) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
    (h : Beside aes k x D o) : History aes k x D o := by
  have short {x : Member} {D o} (R : Member.Reached aes x) (L : Live x) (p : x.phase = .Joining) {y : Member} (e : y.sent.length = x.sent.length)
      (d : y.done = x.done) (w : y.phase = .Working → y.works = x.works ∧ o = none) : History aes k y D o := fun _ _ => by
    obtain ⟨-, -, d0, -, -, wo, -⟩ := ((reached_good R).2 L.1).1 p
    have l := (((reached_held R).2 L.1 L.2.1).1 p).1
    exact ⟨fun t a ha => by simp [(w t).1, wo] at ha, fun s a b => by omega, fun _ c t => by simp [(w t).2] at c, fun s a b => by omega⟩
  induction h with
  | start c s q held P coins x out h a b e =>
    have R := Member.Reached.start k c s q held P coins x out K h a b e
    have p : x.phase = .Joining := by unfold Member.start at e; split at e <;> cases e; rfl
    exact fun L => short R L p rfl rfl (fun t => nomatch p.symm.trans t) L
  | «open» id coins names P x h e => exact fun L => nomatch (open_run e).symm.trans L.2.1
  | send x D out y r e ih =>
    have R := (Honest.Pair.beside_inv W B S A al K r).1
    intro L
    unfold Member.send at e
    split at e
    · cases halts_pure.1 e
    rename_i fit
    split at e
    · next c => cases halts_pure.1 e; have := (now_eq (p := .Locked) c.1 nofun).2; simp [Live, this] at L
    split at e
    · next c =>
      obtain ⟨ns, ph⟩ := now_eq c nofun
      obtain ⟨t, q⟩ := Safe.reveal_keeps x
      generalize x.reveal = r at e q
      obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
      exact short R ⟨ns, L.2.1, .inl ph⟩ ph (by simp) rfl (fun t => nomatch ph.symm.trans t) L
    split at e
    swap
    · cases halts_pure.1 e
    rename_i n
    cases q : x.round aes k <;> rw [q] at e
    · cases e
    rename_i z
    obtain ⟨_ | o, z⟩ := z <;> cases e
    exact history_round R ih (not_not.1 fit) n q L
  | reply x D out m c replies D' a r em ea e ih =>
    obtain ⟨R, nt, fit, po⟩ := Honest.Pair.beside_inv W B S A al K r
    intro L
    have b : x.plan.run = false := take_plan e ▸ L.2.1
    have join (n : x.now = .Joining) : History aes k a.2 D' none := by
      obtain ⟨ns, ph⟩ := now_eq n nofun
      rw [Member.take, if_pos ⟨fit, .inl n⟩, if_pos n] at e
      obtain ⟨z, q, rfl⟩ := halts_map.1 e
      have : z.2.sent = x.sent ∧ z.2.done = x.done ∧ z.2.works = x.works := by
        unfold Member.joining at q
        split at q
        · obtain ⟨t, e'⟩ := takeRoot_keeps x replies[Honest.rank x]!
          cases halts_pure.1 q; rw [e']; exact ⟨rfl, rfl, rfl⟩
        split at q
        · cases halts_pure.1 (need_bind.1 q).2; exact ⟨rfl, rfl, rfl⟩
        · cases halts_pure.1 q; exact ⟨rfl, rfl, rfl⟩
      have e' : (if z.2.phase = x.phase then Member.ends z else z).2 = z.2 := by
        split
        · next t => rw [if_pos t] at L; exact (live_ends L).2
        · rfl
      rw [e']
      exact short R ⟨ns, b, .inl ph⟩ ph (congrArg _ this.1) this.2.1 fun _ => ⟨this.2.2, rfl⟩
    cases po with
    | commit _ n => exact join n L
    | reveal n => exact join n L
    | lock n =>
      rw [Member.take, if_neg (by simp [n])] at e
      cases halts_pure.1 e
      have := (now_eq (p := .Locked) n nofun).2
      simp [Live, this] at L
    | round h =>
      have ph := h.phase.2
      rw [if_neg fun c => (batch_of (beside_good r).1.1 b).alone.1 c.2] at ph
      have n : x.now = .Working := by simp [Member.now, h.phase.1, ph]
      rw [Member.take, if_pos ⟨fit, .inr n⟩, if_neg (by simp [n])] at e
      obtain ⟨z, q, rfl⟩ := halts_map.1 e
      obtain ⟨go, e'⟩ : (z.1 = .ok () ∨ z.2.phase ≠ x.phase) ∧ (if z.2.phase = x.phase then Member.ends z else z).2 = z.2 := by
        split at L
        · obtain ⟨⟨_, u⟩, e'⟩ := live_ends L; exact ⟨.inl u, by rw [if_pos ‹_›, e']⟩
        · exact ⟨.inr ‹_›, by rw [if_neg ‹_›]⟩
      rw [e'] at L ⊢
      have F := beside_filed r b
      obtain ⟨more, ea⟩ := Honest.Pair.answer_ok ea
      obtain ⟨-, D0, nx, st, rfl, -⟩ := Honest.Pair.step_ok (D := { D with more := more }) h.even.1 ea
      have ne : D.views ≠ [] := fun v => by
        rcases F.join with ⟨n0, -⟩ | ⟨ne, -⟩
        exacts [by have := h.even.1 0 n0; omega, ne v]
      have lv : D.views = x.views := (if_neg ne).symm.trans h.even.2.2
      have ll : D.log.length = x.done + 1 := by
        rw [F.length.1, lv]; exact (S W X aes A al x R).2.1.elim fun _ k => k.logs.1
      refine history_taken R ih n q go ?_ ll em L
      rw [Honest.Pair.stepOf, if_neg (by omega), if_pos (show x.done + 1 ≤ _ from h.round), Honest.Pair.entered, if_neg (by exact ne)] at st
      obtain ⟨_, c⟩ | ⟨-, -, c⟩ := Desk.round_cases (P := x.plan) (x := { D with more := more, passed := none }) (m := m) (r := x.done + 1) <;>
        rw [c] at st
      · cases st
      obtain ⟨_, c⟩ | ⟨o, b, c, -⟩ := Desk.ending_cases (P := x.plan) (x := { D with more := more, passed := none }) (m := m) (r := x.done + 1) <;>
        rw [c] at st <;> cases st
      rfl
  | grow x D P y _ h e ih => exact fun L => nomatch (grow_run e).symm.trans L.2.1
  | settle x D r ih =>
    have R := (Honest.Pair.beside_inv W B S A al K r).1
    obtain ⟨c, ac⟩ := (S W X aes A al x R).2.1
    unfold Member.settle
    split
    swap
    · exact fun L => absurd rfl L.1
    rename_i s
    intro L
    obtain ⟨w1, -⟩ := form_writes x.toParty
    exact ih.later (reached_good R) (ac.logs.2.2.2.2.2.1 (.inl s)) (.inl s) (fun w n => w1.1 w fun t => n
      (fresh_later (reached_good R).1.1 (reached_settled R L).2.1 le_rfl (.inl t))) (fun _ _ _ _ => congrFun w1.2 _) L
  | gift x D y r g _ ih =>
    have R := (Honest.Pair.beside_inv W B S A al K r).1
    have G := reached_good R
    obtain ⟨c, ac⟩ := (S W X aes A al x R).2.1
    have lt := ac.logs.2.2.2.2.2.1
    have pub {i v} (gv : (shown x.plan i).given = true) (p) (hp : p < x.plan.steps.val.length) (u) (hu : u ∈ (step x.plan p).public) :
        update x.mem.publics i v u.val = x.mem.publics u.val := update_of_ne (fun e => by simp [← e, (G.1.1.fresh p hp u hu).1] at gv) ..
    cases g with
    | give w _ _ _ v a => exact ih.later G (lt a.2.2.1) a.2.2.1 (fun u n => update_of_ne (fun e : u = w => n (e ▸ .inl ⟨.inr a.2.1, .inl a.2.2.2⟩)) ..) fun _ _ _ _ => rfl
    | «show» _ _ _ _ a => exact ih.later G (lt a.2.2.1) a.2.2.1 (fun _ _ => rfl) (pub a.2.1)
    | picks _ _ a => exact ih.later G (lt a.2.2.2.1) a.2.2.2.1 (fun _ _ => rfl) (pub a.2.1.1)
    | enter w _ _ _ _ a =>
      have u : x.stage = .Ready ∨ x.stage = .Prepared := by
        have := a.2.2
        split at this
        exacts [this.1, this.1, this.2.1, this.elim]
      exact ih.later G (lt u) u (fun _ _ => rfl) fun _ _ _ _ => rfl
    | hand _ _ _ _ _ a => exact ih.later G (lt a.2.2.2.1.1) a.2.2.2.1.1 (fun _ _ => rfl) fun _ _ _ _ => rfl
    | factors _ _ a => exact (no_factors G.1.1 a).elim
  | pour x D t Q s u y r _ _ e ih => exact fun L => absurd (pour_audit e).1 (batch_of (beside_good r).1.1 ((pour_audit e).2 ▸ L.2.1)).alone.1
  | given x D o i v _ g ih => exact ih

end Refine.SeedEngineFirm.Proof.Bridge

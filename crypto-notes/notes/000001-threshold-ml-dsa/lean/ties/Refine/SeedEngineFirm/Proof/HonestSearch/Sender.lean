import Refine.SeedEngineFirm.Proof.HonestSearch.History
import Refine.SeedEngineFirm.Proof.HonestSearch.Posted
import Refine.SeedEngineFirm.Proof.HonestSearch.Stood
/-! # The state that sent each message in the log -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe SeedEngineFirm.Proof
open Honest (Beside)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {E : Desk} {x : Member}

/-- x stood beside the desk E after the last reply, and d is this party after it has opened its batch. -/
structure Ended (aes : Cipher) (d : Dying) (E : Desk) (x : Member) : Prop where
  reached : Member.Reached aes x
  same : d.b.P = x.plan ∧ d.b.x.points = x.mem.points ∧ d.b.x.publics = x.mem.publics ∧ d.x.me = x.me ∧ d.x.setup = x.setup ∧ d.x.crew = x.crew ∧
    d.x.link = x.link ∧ d.x.views = x.views ∧ d.x.rid = x.rid
  done : x.done = rounds x.plan ∧ x.plan.run = false ∧ x.crew.isSome
  sent : rounds x.plan < x.sent.length
  views : ∀ r ≤ rounds x.plan, d.b.views r = x.views[r]! ∧ Slots.view d.views r = x.views[r]!
  log : ∀ s, 1 ≤ s → s ≤ rounds x.plan → (E.log.getD s []).getD (rank x.plan x.me) [] = x.sent[s]! ∧ ∃ z y, Past aes d.k x s z y
theorem ended_of (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either d.k) (f : Failed aes d E) (o : Owed d) (w : OwnWires d.b.P) :
    ∃ x, Ended aes d E x := by
  obtain ⟨y, r, b, -, full, e, s⟩ := f
  obtain ⟨e1, e2, -, e4, e5, -⟩ := o.seen
  have R := (Honest.Pair.beside_inv W below safeFirm_holds A al K r).1
  have G := reached_good R
  obtain ⟨ns, ph⟩ := now_eq s.2.1 nofun
  have k : d.x.plan = y.plan ∧ d.x.mem.points = y.mem.points ∧ d.x.mem.publics = y.mem.publics ∧ d.x.me = y.me ∧ d.x.setup = y.setup ∧
      d.x.crew = y.crew ∧ d.x.link = y.link ∧ d.x.views = y.views ∧ d.x.rid = y.rid ∧ d.x.sent = y.sent ∧ Live y := by
    rw [e] at ns ph ⊢
    unfold Member.openBatch at ns ph ⊢
    split at ph
    · next c =>
      rw [if_pos c] at ns ⊢
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ns, b, c.2.elim (fun t => .inr (.inl (now_eq (p := .Working) t nofun).2))
        fun t => .inr (.inr (.inl (now_eq (p := .Closed) t nofun).2))⟩
    · next c => rw [if_neg c] at ns ⊢; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ns, b, .inr (.inr (.inr ph))⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, L⟩ := k
  obtain ⟨c, ac⟩ := (safeFirm_holds W X aes A al y R).2.1
  obtain ⟨v, -⟩ := beside_agree W below safeFirm_holds A al K r b
  rw [seen_of rfl (List.ne_nil_of_length_pos (by omega))] at v
  have dn : y.done = rounds y.plan := by have := ac.logs.1; rw [← v] at this; omega
  obtain ⟨-, h2, -, h4⟩ := beside_history W below safeFirm_holds A al K r L (once_of G.1.1 (k1 ▸ e1 ▸ w))
  have long : rounds y.plan < y.sent.length := by
    by_contra c; exact s.2.2.2.1 (by rw [k1, k10]; exact List.getD_eq_default _ _ (not_lt.1 c))
  have lv : d.views.val.length = rounds y.plan + 1 := by rw [← List.length_map (bytes ·.val), e4, k8, ← v, full]
  have at' (n) (hn : n ≤ rounds y.plan) : Slots.view d.views n = y.views[n]! := by
    rw [← k8, ← e4, Slots.view, Batch.Proof.Safe.bang (by simp; omega), Batch.Proof.Safe.bang (by simp; omega)]; simp
  refine ⟨y, R, ⟨e1.trans k1, e2 ▸ k2, e2 ▸ k3, k4, k5, k6, k7, k8, k9⟩, ⟨dn, b, (reached_settled R L).1⟩, long,
    fun n hn => ⟨(e5 n (by omega)).trans (at' n hn), at' n hn⟩, fun n n1 n2 => ⟨?_, h4 n n1 (by omega)⟩⟩
  rw [← h2 n n1 (dn ▸ n2), show rank y.plan y.me = Honest.rank y by
    have := Bridge.rank_at y.plan (Honest.Pair.rank_lt G.1); exact (congrArg _ (List.getElem_idxOf _).symm).trans this]
/-- What the state u holds when it forms the vectors of a message. -/
structure Forming (x u : Member) : Prop where
  same : u.plan = x.plan ∧ u.me = x.me ∧ ∀ r ≤ u.done, u.views[r]! = x.views[r]!
  tracks : Tracks u
  hands : ∀ w ∈ u.works, ∀ p y, Hands u u.mem w p y → u.mem.handed p = y
  works : Safe.Works u.plan u.works u.done (Safe.Open u.plan (u.done + 1) u.done)
theorem past_parts {k s z y} (q : Past aes k x s z y) (b : x.plan.run = false) : z.stage = .Ready ∧ ∃ u v t body rest,
    z.prepare = .ok (.ok (), u) ∧ u.vectors (z.words aes k s) = .ok (.ok body, v) ∧ v.tail aes k s (z.words aes k s) = .ok (.ok rest, t) ∧
      x.sent[s]! = body ++ rest ∧ y.mem = t.mem ∧ y.link = t.link ∧ y.tally = t.tally ∧ Forming x u ∧
      u.done = z.done ∧ u.crew = z.crew ∧ u.setup = z.setup ∧ u.g = z.g := by
  obtain ⟨fit, n, rfl⟩ := q.fits
  obtain ⟨q1, q2, -, -, -, q6⟩ := q.same
  have G := reached_good q.reached
  obtain ⟨ns, ph⟩ := now_eq n nofun
  replace b : z.plan.run = false := q1 ▸ b
  obtain ⟨lv, ty, -⟩ := ((reached_held q.reached).2 ns b).2.1 ph
  obtain ⟨s, u, v, t, body, rest, e1, e2, e3, eo, rfl⟩ := round_parts G n b q.round
  obtain ⟨T1, H, D, -⟩ := prepare_track G n b s (reached_settled q.reached ⟨ns, b, .inr (.inl ph)⟩).2.1 q.tracks e1
  obtain ⟨m, w, o, st, l, rfl, -⟩ := prepare_ok G.1 (((G.2 ns).2.2 ph).2.1 s) ty e1
  exact ⟨s, _, v, t, body, rest, e1, e2, e3, eo, rfl, rfl, rfl, ⟨⟨q1, q2, fun r hr => (pre q6 (by dsimp only at hr ⊢; omega)).symm⟩, T1, H, D⟩,
    rfl, rfl, rfl, rfl⟩
theorem mask_out {P : Plan} (h : FirmOk P) {p} (hp : p < P.steps.val.length) {a} (ha : a ∈ (step P p).mask) : ∃ o, (step P p).out = some o := by
  have n := (h.places _ (step_mem hp)).2.2.1
  have v := (h.places _ (step_mem hp)).2.1
  have S := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  replace ha := Option.mem_def.1 ha
  revert S n
  cases (step P p).kind <;> intro n S <;> first | exact (n _ rfl).elim | (dsimp only at S; simp only [ha] at S; aesop)
theorem posted_at (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either d.k) (h : Ended aes d E x) {s} (s1 : 1 ≤ s)
    (s2 : s + 1 < rounds x.plan) {o : Own R} (om : o.me = x.me) (os : o.setup = x.setup) (oc : ∀ c ∈ x.crew, c.preparers.val = preparers d.b.P ∧
      (∀ l, (keyList c.pairs)[l]! = o.pairs l) ∧ o.covers = (nats c.sets.val).zip (keyList c.covers) ∧ c.covers.val.length = c.sets.val.length) :
    ∃ u, u.done + 1 = s ∧ Forming x u ∧ Posted d.b o (fun r j => (E.log.getD r []).getD j []) u := by
  obtain ⟨lg, z, y, q⟩ := h.log s s1 (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h.same
  obtain ⟨dn, b, cr⟩ := h.done
  obtain ⟨st, u, v, t, body, rest, e1, e2, e3, eo, ym, -, -, F, u1, u2, u3, u4⟩ := past_parts q b
  obtain ⟨fit, n, rfl⟩ := q.fits
  obtain ⟨q1, q2, -, q4, q5, -⟩ := q.same
  obtain ⟨f1, f2, f3⟩ := F.same
  obtain ⟨fo, ⟨r, R⟩, -⟩ := safeFirm_holds W X aes A al z q.reached
  obtain ⟨⟨a, r1⟩, -, E1⟩ := spec_imp_exists (prepare_spec Batch.Proof.others below W fo R e1)
  have R1 : Acts r1 u := by cases a; exacts [E1.2, E1.elim]
  have hd : z.done < rounds z.plan := by rw [q1]; omega
  have en := word_val (n := z.done + 1) (by have := fo.kind.2.2.2.2.2; omega)
  obtain ⟨dw, -, H⟩ := spec_imp_exists (Proof.words_spec below W A fo R K fit (Build.word (z.done + 1)) (by omega) (by omega) (worded_pos W fo (by omega)))
  rw [en] at H
  replace H : HoldWords z.plan (z.done + 1) dw.val (z.words aes d.k (z.done + 1)) := fun i hi =>
    have li : i < dw.val.length := by rw [H.1, asks, List.length_append]; omega
    ⟨li, by simpa [getElem!_pos dw.val i li] using H.2.2.1 i hi⟩
  generalize z.words aes d.k (z.done + 1) = ws at H e2 e3
  have up : u.plan = z.plan := f1.trans q1.symm
  have fu : FirmOk u.plan := by rw [up]; exact fo
  have hu : u.done < rounds u.plan := by rw [up, u1]; exact hd
  obtain ⟨-, -, cut⟩ := Honest.Pair.vectors_are W below fu R1 hu (by rw [up, u1]; exact H) e2 rest
  obtain ⟨hh, ss, ls, rfl⟩ := Bridge.vectors_keeps e2
  have g := tail_writes (x := { u with mem.handed := hh, mem.stars := ss, lists := ls }) (f1 ▸ b) e3
  simp only [Member.vectors] at e2
  obtain ⟨⟨need, lt⟩, e2⟩ := need_bind.1 e2
  have owed : ∀ p ∈ places u.plan (u.done + 1), u.Owed p := fun p hp => by_contra fun c => by
    rw [if_pos ⟨p, hp, c⟩] at e2; cases halts_pure.1 e2
  have same : y.mem.points = u.mem.points := by
    rw [ym]
    refine funext fun w => g.1 w fun t => ?_
    obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 t.1
    obtain ⟨c1, c2⟩ := List.mem_filter.1 (List.mem_of_getLast? ec)
    obtain ⟨a1, a2, -⟩ := batch_tally fu (f1 ▸ b)
    obtain rfl : c = 0 := by simpa [a1] using c1
    have : (tallies u.plan)[0]!.commit.val = z.done + 1 := of_decide_eq_true c2
    rw [f1] at this a2; omega
  have pub : y.mem.publics = u.mem.publics := ym ▸ g.2
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 cr
  have bp : d.b.P = u.plan := h1.trans f1.symm
  have me : o.me = u.me := om.trans f2.symm
  refine ⟨u, by rw [u1], F, ⟨bp.symm, me.symm, (u3.trans q5).trans os.symm, ?_, by rw [bp]; exact hu⟩, ⟨c, (u2.trans q4).trans ec, oc c ec⟩,
    ⟨ws, ?_⟩, fun p hp nn => ?_, ⟨r1.store, by rw [bp]; exact R1.store⟩, fun p hp => ?_, x.done, by omega, ?_⟩
  · rw [(h.views _ (by omega)).1, ← f3 _ le_rfl]; exact R1.logs.2.2.1.symm
  · rw [← f1, ← f2, eo, ← u1] at lg
    simp only [bp, me, lg]
    exact fun j hj sd => (cut j hj sd).1
  · rw [bp] at nn ⊢
    refine Honest.Pair.part_told W below fu R1 hu need lt owed hp fun j e => absurd e (nn j)
  · rw [bp] at hp
    simp only [bp, me]
    intro sd
    refine ⟨(need p hp sd).2, fun a ha => ?_⟩
    have G := reached_good q.reached
    obtain ⟨ns, ph⟩ := now_eq n nofun
    have At' := ((prepare_fine G.1 ((G.2 ns).2.2 ph).2.1).2 _ e1).2 rfl
    obtain ⟨lp, ro⟩ := (fu.mem_places (by omega) hu).1 hp
    obtain ⟨c, ec⟩ := mask_out fu lp ha
    rw [← u1] at At'
    exact masks_there At'.mems At'.waits fu ⟨p, lp, ro, (a, c), mem_moves.2 (.inl ⟨ha, ec⟩), rfl⟩
  · have f := q.frozen
    rw [h1, u1]
    refine ⟨fun w a b c => ?_, fun p a b u c => ?_, fun r => by omega, fun p a b c e u g => ?_⟩
    exacts [by rw [h2, ← same]; exact f.points w a b c, by rw [h3, ← pub]; exact f.publics p a b u c,
      by rw [h2, h3, ← same]; exact f.masks p a b c e u g]
theorem posted_of (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either d.k) (h : Ended aes d E x) (o : Owed d) {s} (s1 : 1 ≤ s)
    (s2 : s + 1 < rounds x.plan) (C : Dead R T) (carried i) : ∃ u, u.done + 1 = s ∧ Forming x u ∧
      Posted d.b (ownIn C aes d carried i) (fun r j => (E.log.getD r []).getD j []) u := by
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := h.same
  refine posted_at W A al K h s1 s2 h4 h5 fun c ec => ?_
  have e : d.x.crew = some c := h6.trans ec
  have kc := o.keys c e
  exact ⟨kc.names.1, fun l => by simp only [ownIn, e, Option.elim_some], by simp only [ownIn, e, Option.elim_some],
    by simpa [keyList, nats] using congrArg List.length kc.covers⟩

end Refine.SeedEngineFirm.Dispute

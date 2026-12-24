import Refine.SeedEngineFirm.Proof.Honest.Gap.Link
import Refine.SeedEngineFirm.Proof.Honest.Whole.Steady
import Refine.SeedEngineFirm.Proof.Honest.Batch.Steps
/-! # The steps of one party of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Blind wrapped)
variable {aes : Cipher} {k : keys.Keys} {x y z : Member} {P : Plan} {T : Table} {m m' : Mem} {reply out : Bytes} {j w : ℕ}

/-! ## Join and replies -/
theorem join_pass (n : x.now = .Joining) (e : x.take aes k reply = .ok (.ok (), y)) :
    y.now = .Joining ∧ y.mem = x.mem ∨ y.now = .Working ∧ y.stage = .Ready ∧ y.waiting = x.waiting ∧
      let m := Batch.drawn aes x.plan k .Mask x.rid (Batch.drawn aes x.plan k .Source x.rid x.mem)
      (∃ h, y.mem = { (if x.plan.link.isSome then linkStart x.plan x.me m else m) with handed := h }) ∧
      (x.plan.link.isSome → StartNeeds x.plan x.me m ∧ y.link = some (.start x.plan)) := by
  have fit := (Whole.take_now e).1
  unfold Member.take at e
  rw [if_pos ⟨fit, .inl n⟩, if_pos n] at e
  replace e := halts_map.1 e
  obtain ⟨a, e, q⟩ := e
  obtain ⟨w1, -, w3⟩ := wrapped x.phase a
  rw [q] at w1 w3
  obtain rfl := w3 w1.symm
  unfold Member.joining at e
  split at e
  · rw [show y = (x.takeRoot reply).2 from congrArg (·.2) (halts_pure.1 e).symm, root_keeps]
    exact .inl ⟨n, rfl⟩
  split at e
  swap
  · cases halts_pure.1 e
  obtain ⟨nd, e⟩ := need_bind.1 e
  cases halts_pure.1 e
  exact .inr ⟨by simp [Member.now], rfl, rfl, ⟨_, rfl⟩, fun c => ⟨nd c, if_pos c⟩⟩
theorem took (n : x.now = .Working) (e : x.take aes k reply = .ok (.ok (), y)) :
    (¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) ∧ y.mem = x.afterPlaces reply ∧ y.waiting = x.waiting ∧
    y.now ≠ .Joining ∧ ∃ u : Party, u.plan = x.plan ∧ u.rid = x.rid ∧ u.done = x.done + 1 ∧ u.link = x.link ∧ u.mem = y.mem ∧
      u.weigh = .ok y.link := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have fit := (Whole.take_now e).1
  unfold Member.take at e
  rw [if_pos ⟨fit, .inr n⟩, if_neg (by rw [n]; nofun)] at e
  replace e := halts_map.1 e
  obtain ⟨a, e, q⟩ := e
  obtain ⟨w1, -, w3⟩ := wrapped x.phase a
  rw [q] at w1 w3
  obtain rfl := w3 w1.symm
  simp only [Member.taken] at e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e
  refine ⟨‹_›, ?_⟩
  generalize digest _ _ = g at e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  replace e := halts_bind.1 e
  obtain ⟨o, e1, e⟩ := e
  generalize hz : Member.takeTail _ _ _ = b at e
  obtain ⟨t, p, f, eb, hf⟩ := hz ▸ Safe.takeTail_keeps _ (x.done + 1) _
  split at e
  · rename_i c; rw [halts_pure.1 e] at c; exact absurd rfl c
  obtain ⟨r, -, e⟩ := halts_bind.1 e
  rw [← (Prod.mk.inj (halts_pure.1 e)).2, eb]
  refine ⟨rfl, rfl, ?_, { x.toParty with mem := x.afterPlaces reply, g, done := x.done + 1, stage := .Ready }, rfl, rfl, rfl, rfl, rfl, e1⟩
  rcases hf with c | c | c
  exacts [by simp [Member.now, c, ph], by simp [Member.now, c.1], by simp [Member.now, c.1]]

/-! ## Messages -/
theorem round_of (n : x.now = .Working) (e : x.send aes k = .ok (.ok out, y)) : x.On k ∧ x.round aes k = .ok (.ok out, y) := by
  unfold Member.send at e
  simp only [n, reduceCtorEq, false_and, if_false, if_true] at e
  split at e
  · cases halts_pure.1 e
  obtain ⟨a, e, f⟩ := halts_map.1 e
  exact ⟨not_not.1 ‹_›, Pair.ends_ok f ▸ e⟩
/-- prepare is form, the step of the link, and changes of what is handed in for the check. -/
theorem prepare_link (G : Good x) (n : x.now = .Working) (e : x.prepare = .ok (.ok (), z)) : ∃ u : Party,
    x.toParty.form.linkStep = .ok (.ok (), u) ∧ z.link = u.link ∧ z.mem.points = u.mem.points ∧ z.mem.values = u.mem.values ∧
    z.mem.publics = u.mem.publics ∧ ∀ p j, (step x.plan p).kind = .Note j → z.mem.handed p = u.mem.handed p := by
  have W := (Whole.prepared G n e).after.works
  have hp := (Round.prepare_same e).1
  simp only [Member.prepare] at e
  obtain ⟨⟨o, b⟩, g, e⟩ := halts_bind.1 e
  split at e
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 e)).1 c
  obtain rfl : o = .ok () := not_not.1 ‹_›
  obtain ⟨v, e2, e⟩ := halts_bind.1 e
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨l, rfl⟩ : ∃ l, v = { x with toParty := b, works := l } :=
    Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := b, works := l }) (fun _ _ _ e i =>
      Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := b, works := l }) (fun _ _ b e ⟨_, i⟩ => ⟨b.works, by rw [weigh_keeps e, i]⟩) _ e i)
      _ e2 ⟨_, rfl⟩
  obtain ⟨hd, rfl, H⟩ := Rows.hands_run e3
  suffices ∃ u : Party, x.toParty.form.linkStep = .ok (.ok (), u) ∧ b.link = u.link ∧ b.mem = u.mem by
    obtain ⟨u, a1, a2, a3⟩ := this
    refine ⟨u, a1, a2, a3 ▸ rfl, a3 ▸ rfl, a3 ▸ rfl, fun p j c => a3 ▸ (H p).resolve_right ?_⟩
    rintro ⟨u, hu, h⟩
    have R := ((W.has hu).1.test (hp ▸ G.1.1))
    replace hp : b.plan = x.plan := hp
    rw [← hp] at c
    rcases h with ⟨-, lt, rfl, -⟩ | ⟨a, ha, rfl, -⟩
    · exact nomatch c.symm.trans (R.levels _ ((Safe.test_facts R).2.1 ▸ lt)).1.1.2.1
    · exact nomatch c.symm.trans (R.lasts a ha).1.1.2.1
  simp only [Party.prepare, ite_bind] at g
  split at g
  · cases halts_pure.1 g
  split at g
  · cases halts_pure.1 g
  obtain ⟨⟨e1, u⟩, g1, g⟩ := halts_bind.1 g
  have s := Batch.Proof.Whole.link_stays g1
  split at g
  · rename_i c; cases halts_pure.1 g; exact absurd rfl c
  obtain rfl : e1 = .ok () := not_not.1 ‹_›
  split at g
  · cases halts_pure.1 g
  obtain ⟨w, g2, g⟩ := halts_bind.1 g
  have wu : w.mem = u.mem ∧ w.link = u.link ∧ w.plan = u.plan := by
    split at g2
    · rcases Batch.Proof.Whole.weigh_parts g2 with ⟨-, e⟩ | ⟨t, i, a, -, -, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩
    · rw [← halts_pure.1 g2]; exact ⟨rfl, rfl, rfl⟩
  rw [if_pos (show x.toParty.form.Prepares from G.1.2.1)] at g1
  rw [← (Prod.mk.inj (halts_pure.1 (need_bind.1 g).2)).2, show w.plan.folds.val = [] from (wu.2.2.trans s.1.plan) ▸ G.1.1.kind.2.2.2.1]
  exact ⟨u, g1, wu.2.1, wu.1⟩
theorem drawn_values {rid D} (h : ∀ G i, (node P w).op = .Drawn G i → ¬ D G.val) : (drawnOn aes P k rid D m).values w = m.values w := by
  simp only [drawnOn]
  split
  exacts [if_neg fun c => h _ _ ‹_› c.1, rfl]
theorem tail_values {r ws a} (e : x.tail aes k r ws = .ok a) (n : ¬ Blind x.plan w) : a.2.mem.values w = x.mem.values w := by
  unfold Member.tail at e
  obtain ⟨⟨s, u⟩, e1, e⟩ := halts_bind.1 e
  have : u.mem.values w = x.mem.values w := by
    cases q : commitIn x.plan r <;> rw [q] at e1
    · cases halts_pure.1 e1; rfl
    · obtain ⟨⟨s, z⟩, e2, e1⟩ := halts_bind.1 e1
      cases halts_pure.1 e1
      obtain rfl := (Whole.sums_is e2).1
      simp only [Member.commit, Whole.blinded, Batch.drawn]
      split
      exacts [drawn_values fun G i e d => n (.inr ⟨G, i, .inl e, d.2.2.1⟩), drawn_values fun G i e d => n (.inl ⟨G, i, .inl e, d⟩)]
  cases halts_pure.1 e
  split
  · obtain ⟨t', e'⟩ := Safe.reveal_keeps u
    dsimp only; rw [e']; exact this
  · exact this
/-- The table holds all but the blinds. -/
structure Cover (T : Table) (P : Plan) (j : ℕ) (m : Mem) : Prop where
  points : ∀ w, ¬ Blind P w → (m.points w).There → m.points w = T.points j w
  values : ∀ w, ¬ Blind P w → (m.values w).There → m.values w = T.values w
  publics : ∀ u, (m.publics u).There → m.publics u = T.publics u
theorem Cover.shown (h : Cover T P j m) {p} (t : (replyAt P m p).There) : replyAt P m p = replyAt P T.mem p := by
  unfold replyAt at *
  cases e : (step P p).public with
  | none => rfl
  | some u => rw [e] at t; exact h.publics _ t
theorem cover_before (G : Good x) (n : x.now = .Working) (p : x.prepare = .ok (.ok (), z)) (e : x.send aes k = .ok (.ok out, y))
    (c : T.Covers j y.mem) : Cover T x.plan j z.mem := by
  obtain ⟨-, z', p', q⟩ := Whole.sent_is G n e
  obtain rfl : z = z' := (Prod.mk.inj (Except.ok.inj (p.symm.trans p'))).2
  have hp := (Round.prepare_same p).1
  refine ⟨fun w b => q.mem.2 w (hp ▸ b) ▸ c.points w, fun w b => ?_, q.mem.1 ▸ c.publics⟩
  suffices y.mem.values w = z.mem.values w from this ▸ c.values w
  replace e := (round_of n e).2
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  rw [ite_bind, if_neg ((G.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).1, p] at e
  obtain ⟨_, c, e⟩ := halts_bind.1 e
  cases c
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨-, ey⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨-, -, li, st, ev⟩ := Rows.vectors_run e2
  dsimp only at ev e3 ey
  have : t.mem.values w = z.mem.values w := (tail_values e3 (w := w) (by rw [ev]; exact hp ▸ b)).trans (by rw [ev])
  rw [← ey]
  split
  · rcases Rows.close_eq { t with stage := .Sent, sent := t.sent ++ [body ++ rest] } with c | c <;> rw [c] <;> exact this
  · exact this
/-- After the vectors, only blinds are drawn. -/
theorem sent_mem (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (p : x.prepare = .ok (.ok (), z)) (e : x.send aes k = .ok (.ok out, y)) :
    ∃ hd st, let m := { z.mem with handed := hd, stars := st }; y.mem = m ∨ y.mem = Batch.drawn aes x.plan k .Blind x.rid m := by
  obtain ⟨a, -⟩ := Pair.prepared G n p
  replace e := (round_of n e).2
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  rw [ite_bind, if_neg ((G.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).1, p] at e
  replace e := halts_bind.1 e
  obtain ⟨_, c, e⟩ := e
  cases c
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := e
  · cases halts_pure.1 e
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := e
  · cases halts_pure.1 e
  obtain ⟨-, ey⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨-, -, li, st, ev⟩ := Rows.vectors_run e2
  clear e e2
  dsimp only at ev e3 ey
  have : y.mem = t.mem := by
    rw [← ey]
    split
    · rcases Rows.close_eq { t with stage := .Sent, sent := t.sent ++ [body ++ rest] } with c | c <;> rw [c]
    · rfl
  refine ⟨fun p => if p ∈ z.parted then .none else z.mem.handed p, st, ?_⟩
  rw [this, ← a.1, ← a.2.2.1]
  suffices t.mem = v.mem ∨ t.mem = Batch.drawn aes v.plan k .Blind v.rid v.mem by rwa [ev] at this
  replace b : v.plan.run = false := by rw [ev]; exact a.1 ▸ b
  clear ev ey this
  unfold Member.tail at e3
  obtain ⟨⟨s, u⟩, e1, e⟩ := halts_bind.1 e3
  have : u.mem = v.mem ∨ u.mem = Batch.drawn aes v.plan k .Blind v.rid v.mem := by
    cases q : commitIn v.plan (x.done + 1) <;> rw [q] at e1
    · cases halts_pure.1 e1; exact .inl rfl
    · obtain ⟨⟨s, z⟩, e2, e1⟩ := halts_bind.1 e1
      cases halts_pure.1 e1
      obtain rfl := (Whole.sums_is e2).1
      exact .inr (if_neg (by simp [b]))
  replace e := congrArg (·.2) (halts_pure.1 e)
  dsimp only at e
  rw [← e]
  split
  · obtain ⟨t', e'⟩ := Safe.reveal_keeps u
    dsimp only; rw [e']; exact this
  · exact this
/-- The state before the vectors is one that the code holds, and its vectors have their lengths. -/
theorem vector_length (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Either k) (R : Member.Reached aes x) (n : x.now = .Working)
    (p : x.prepare = .ok (.ok (), z)) (e : x.send aes k = .ok (.ok out, y)) : (∃ r, Acts r z) ∧ let all := loads x.plan (x.done + 1)
      ∀ i < all.length, all[i]!.senders.testBit x.me → (z.vector (x.words aes k (x.done + 1)) all i).length = all[i]!.bytes := by
  obtain ⟨h, ⟨r, R0⟩, -⟩ := safeFirm_holds W X aes A L x R
  have G := Safe.reached_good R
  obtain ⟨fit, e'⟩ := round_of n e
  clear e
  simp only [Member.round] at e'
  split at e'
  · cases halts_pure.1 e'
  have hd : x.done < rounds x.plan := by omega
  rw [ite_bind, if_neg ((G.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).1] at e'
  replace e' := halts_bind.1 e'
  obtain ⟨⟨_ | _, u⟩, e1, e⟩ := e'
  · cases halts_pure.1 e
  obtain rfl : z = u := (Prod.mk.inj (Except.ok.inj (p.symm.trans e1))).2
  obtain ⟨⟨o, r1⟩, -, E1⟩ := WP.spec_imp_exists (prepare_spec others Rows.below W h R0 p)
  have R1 : Acts r1 z := by cases o; exacts [E1.2, E1.elim]
  clear E1
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := e
  · cases halts_pure.1 e
  clear e
  dsimp only at e2
  have small := h.kind.2.2.2.2.2
  have en := word_val (n := x.done + 1) (by omega)
  obtain ⟨d, -, H⟩ := WP.spec_imp_exists (words_spec Rows.below W A h R0 K fit (Build.word (x.done + 1)) (by omega) (by omega) (worded_pos W h (by omega)))
  rw [en] at H
  replace H : HoldWords x.plan (x.done + 1) d.val (x.words aes k (x.done + 1)) := fun i hi =>
    have li : i < d.val.length := by rw [H.1, asks, List.length_append]; omega
    ⟨li, by simpa [getElem!_pos d.val i li] using H.2.2.1 i hi⟩
  generalize x.words aes k (x.done + 1) = ws at *
  obtain ⟨a1, a5, a2, -⟩ := Round.prepare_same p
  obtain ⟨-, -, cut⟩ := Pair.vectors_are W Rows.below (a1 ▸ h) R1 (a1 ▸ a5 ▸ hd) (a1 ▸ a5 ▸ H) e2 []
  rw [a1, a2, a5] at cut
  exact ⟨⟨_, R1⟩, fun i hi s => (cut i hi s).2.1⟩

end Refine.SeedEngineFirm.Honest.Gap

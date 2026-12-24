import Refine.SeedEngineFirm.Proof.Honest.Gap.Party
/-! # The course of all preparers of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends stands inv someone started send_cases take_now alone_keeps sent_is reply_reads rank_at)
open Refine.SeedEngineFirm.Honest.Pair (Idle InRound)
open Refine.SeedEngineFirm.Desk (shownAt)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x y z w : ℕ → Member} {D D' : Desk} {d : ℕ} {m : ℕ → Bytes}

theorem within {j a} (h : T.Covers j a) : Within a (pointsOf T j) := ⟨fun w t => (h.points w t).symm, fun u t => (h.publics u t).symm⟩
theorem together {o} (h : Course aes k T P x D o) : Together aes k T P x D o := by
  induction h with
  | start c s q held coins x m F lq e => exact .start P c s q held coins x m F lq e
  | send x D m y _ e ih => exact .send _ _ _ _ _ ih fun j hj => ⟨(e j hj).1, within (e j hj).2⟩
  | reply x D m b replies D' y _ a e ih => exact .reply _ _ _ _ b replies _ _ ih a fun j hj => ⟨(e j hj).1, within (e j hj).2⟩
  | alone x D j y _ hj a _ ih => exact .alone _ _ _ _ _ ih hj a
  | given x D o i v _ g ih => exact .given _ _ _ _ _ _ ih g
theorem in_a_batch {o} (h : Course aes k T P x D o) : P.run = false := by
  induction h with
  | start c s q held coins x m F lq e =>
    obtain ⟨j, hj⟩ := someone F
    have e := (e j hj).2
    unfold Member.start at e
    split at e
    · next c => exact c.2.2.2.2.2.2.1
    · cases e
  | _ => assumption
/-- All take the replies to the messages m of round d + 1. -/
def Gets (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (d : ℕ) (y w : ℕ → Member) (m : ℕ → Bytes) : Prop :=
  ∀ j ∈ members (preparers P), (y j).now = .Working ∧ T.Covers j (w j).mem ∧ ∃ reply, (y j).take aes (k j) reply = .ok (.ok (), w j) ∧
    ∀ i (hi : i < (places P (d + 1)).length), let p := (places P (d + 1))[i]
      ∃ e, decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) (d + 1) p) = some e ∧
        (y j).openedAt reply i = some (e, .none)
def bare : Mem := ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
/-- The states between messages after Join, with the number of rounds that are past. -/
inductive Paced (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) : (ℕ → Member) → ℕ → Prop
  | first x y : Joint aes k P x → Joint aes k P y → (∀ j ∈ members (preparers P), (x j).now = .Joining ∧ (x j).mem = bare ∧ (y j).now ≠ .Joining ∧
      T.Covers j (y j).mem ∧ ∃ reply, (x j).take aes (k j) reply = .ok (.ok (), y j)) → Paced aes k T P y 0
  | round x d z y m w : Paced aes k T P x d → Sends aes k T P d x z y m → (∀ j ∈ members (preparers P), T.Covers j (y j).mem) →
      Gets aes k T P d y w m → Joint aes k P w → Paced aes k T P w (d + 1)
  | alone x d j y : Paced aes k T P x d → j ∈ members (preparers P) → Alone (x j) y → T.Covers j y.mem → Joint aes k P (update x j y) →
      Paced aes k T P (update x j y) d
theorem Paced.common (h : Paced aes k T P x d) : Joint aes k P x := by cases h <;> assumption
theorem take_done {k : keys.Keys} {x y : Member} {reply} (n : x.now = .Working) (e : x.take aes k reply = .ok (.ok (), y)) : y.done = x.done + 1 ∧ Whole.Keeps x y := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  unfold Member.take at e
  rw [if_pos ⟨(take_now (by rwa [Member.take])).1, .inr n⟩, if_neg (by rw [n]; nofun)] at e
  obtain ⟨a, e, q⟩ := halts_map.1 e
  obtain ⟨w1, -, w3⟩ := Whole.wrapped x.phase a
  rw [q] at w1 w3
  obtain rfl := w3 w1.symm
  have e' := e
  simp only [Member.taken] at e'
  split at e'
  · cases halts_pure.1 e'
  split at e'
  · cases halts_pure.1 e'
  split at e'
  · cases halts_pure.1 e'
  rename_i c1 c2 c3
  clear e'
  obtain ⟨more, link, -, l, q⟩ := Pair.taken_is (not_not.1 c1) (not_not.1 c2) (fun i hi c => c3 ⟨i, hi, c⟩) e
  dsimp only at q
  generalize hz : Member.takeTail _ _ _ = b at q
  obtain ⟨t, p, f, eb, -⟩ := hz ▸ Safe.takeTail_keeps _ (x.done + 1) _
  rw [q, eb]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Paced.each (h : Paced aes k T P x d) : ∀ j ∈ members (preparers P), (x j).done = d ∧ (x j).now ≠ .Joining ∧ T.Covers j (x j).mem := by
  induction h with
  | first x y C _ e =>
    intro j hj
    obtain ⟨n, -, a, b, _, t⟩ := e j hj
    exact ⟨(Whole.join_take n t).2.1.trans (((C.good hj).2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.2.1, a, b⟩
  | round x d z y m w s S _ K _ ih =>
    intro j hj
    obtain ⟨n, c, _, t, -⟩ := K j hj
    exact ⟨by rw [(take_done n t).1, (send_cases (s.common.good hj) (S.each j hj).1).2.1, (ih j hj).1], (took n t).2.2.2.1, c⟩
  | alone x d j y s hj a c _ ih =>
    intro l hl
    by_cases q : l = j
    · subst q
      have := (alone_keeps (s.common.good hl).1.1 a).2
      rw [update_self]
      exact ⟨this.1.trans (ih l hl).1, this.2.2.2.2 ▸ (ih l hl).2.1, c⟩
    · rw [update_of_ne q]; exact ih l hl
theorem send_idle {k : keys.Keys} {x y : Member} {out} (n : x.now ≠ .Working) (e : x.send aes k = .ok (.ok out, y)) :
    y.mem = x.mem ∧ y.link = x.link ∧ y.now = x.now := by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e
  split at e
  · next c =>
    cases halts_pure.1 e
    exact ⟨rfl, rfl, by simp [Member.now, (now_eq c.1 nofun).2, c.2]⟩
  split at e
  · replace e := Pair.ends_ok (halts_pure.1 e)
    obtain ⟨t, q⟩ := Safe.reveal_keeps x
    generalize x.reveal = a at e q
    obtain ⟨_ | o, u⟩ := a <;> cases e
    cases q
    exact ⟨rfl, rfl, rfl⟩
  · cases halts_pure.1 e
theorem not_alone {x y : Member} (G : Good x) (n : x.now = .Joining) (a : Alone x y) : False := by
  have s := ((G.2 (now_eq n nofun).1).1 (now_eq n nofun).2).1
  have no {r} (u : x.Until r) : False := by rcases u.1 with c | c <;> cases s.symm.trans c
  cases a with
  | settle _ e => rw [Member.settle, if_neg (by rw [s]; nofun)] at e; cases e
  | gift y g _ =>
    cases g with
    | give w ring c d v h => exact no h.2.2
    | «show» p c d v h => exact no h.2.2
    | picks p l h => exact no h.2.2.2
    | enter w ring c d v h => have h := h.2.2; split at h; exacts [no h, no h, no h.2, h]
    | hand p ring c d v h => exact no h.2.2.2.1
    | factors i l h => exact no h.1
  | pour t Q _ u _ _ _ e => rw [Member.pour, if_neg fun c => no c.1] at e; cases e
/-- Where the preparers stand: in Join, between rounds, or after the messages of the lock or of a round. -/
def Stage (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (x : ℕ → Member) (o : Option (ℕ → Bytes)) : Prop :=
  (∀ j ∈ members (preparers P), (x j).now = .Joining ∧ (x j).mem = bare) ∨ ∃ d, o.elim (Paced aes k T P x d) fun m =>
    ∃ u, Paced aes k T P u d ∧ (∀ j ∈ members (preparers P), (x j).done = d) ∧
      ((∀ j ∈ members (preparers P), (x j).link = (u j).link ∧ (x j).now = .Locked ∧ d = rounds P) ∨
        ∃ z, Sends aes k T P d u z x m ∧ ∀ j ∈ members (preparers P), T.Covers j (x j).mem)
theorem stage (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Keys k P) {o} (h : Course aes k T P x D o) : Stage aes k T P x o := by
  induction h with
  | start c s q held coins x m F lq e =>
    refine .inl fun j hj => ⟨(started (e j hj).2).2.2.2.2.2, ?_⟩
    have e := (e j hj).2
    generalize x j = u at e ⊢
    generalize m j = out at e
    unfold Member.start at e
    split at e <;> cases e
    rfl
  | send x D m y t e ih =>
    obtain ⟨C, B, -⟩ := stands W A L (together t) K
    have I j (hj : j ∈ members (preparers P)) : Idle (x j) D := (inv W A L (K.2 j hj) (B j hj)).2.2
    have R j (hj : j ∈ members (preparers P)) := (inv W A L (K.2 j hj) (.send _ _ _ _ (B j hj) (e j hj).1)).1
    have S j hj := send_cases (C.good hj) (e j hj).1
    refine ih.imp (fun J j hj => ?_) fun ⟨d, s⟩ => ⟨d, x, s, fun j hj => (S j hj).2.1.trans (s.each j hj).1, ?_⟩
    · obtain ⟨a, -, b⟩ := send_idle (by rw [(J j hj).1]; nofun) (e j hj).1
      exact ⟨b.trans (J j hj).1, a.trans (J j hj).2⟩
    by_cases n : d = rounds P
    · refine .inl fun j hj => ?_
      rcases (S j hj).2.2 with c | c | c
      · obtain ⟨-, a, b⟩ := send_idle (by rw [c.1]; nofun) (e j hj).1
        exact ⟨a, b.trans c.1, n⟩
      · exact absurd c.1 (s.each j hj).2.1
      · have := (sent_is (C.good hj) c (e j hj).1).1
        rw [(s.each j hj).1, (C.each j hj).2.1] at this
        omega
    have work j (hj : j ∈ members (preparers P)) : (x j).now = .Working := by
      rcases (S j hj).2.2 with c | c | c
      · exact absurd (((I j hj).locked c.1 c.2).2.2.1.symm.trans (s.each j hj).1).symm ((C.each j hj).2.1 ▸ n)
      · exact absurd c.1 (s.each j hj).2.1
      · exact c
    have : Nonempty Member := ⟨x 0⟩
    choose! z hz using fun j hj => (sent_is (C.good hj) (work j hj) (e j hj).1).2
    refine .inr ⟨z, ⟨⟨C.firm, K.1, C.crews, fun j hj => ⟨(C.each j hj).2.1, by rw [(s.each j hj).1], work j hj, fun l hl => ?_⟩,
      fun j hj => ⟨(hz j hj).1, _, (e j hj).1⟩⟩, fun j hj => ⟨(e j hj).1, within (e j hj).2, R j hj⟩⟩, fun j hj => (e j hj).2⟩
    obtain ⟨-, a1, a2⟩ := ((I j hj).working (work j hj)).1
    obtain ⟨-, b1, b2⟩ := ((I l hl).working (work l hl)).1
    exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  | reply x D m b replies D' y t a e ih =>
    obtain ⟨C, B, -⟩ := stands W A L (together t) K
    obtain ⟨C', B', h'⟩ := stands W A L (together (.reply x D m b replies D' y t a e)) K
    rcases ih with J | ⟨d, u, s, hd, h⟩
    · have S j hj := join_pass (J j hj).1 (e j hj).1
      rcases h' with ⟨-, n⟩ | ⟨r, n, -⟩
      · exact .inl fun j hj => ⟨n j hj, ((S j hj).resolve_right fun c => nomatch (n j hj).symm.trans c.1).2.trans (J j hj).2⟩
      · refine .inr ⟨0, .first x y C C' fun j hj => ⟨(J j hj).1, (J j hj).2, fun c => ?_, (e j hj).2, _, (e j hj).1⟩⟩
        have I : Idle (y j) D' := (inv W A L (K.2 j hj) (B' j hj)).2.2
        cases (I.joining c).2.1.1 _ n
    obtain ⟨j0, h0⟩ := someone C.firm
    obtain ⟨z, S, cov⟩ := h.resolve_left fun c => by
      rcases (take_now (e j0 h0).1).2 with q | q <;> cases (c j0 h0).2.1.symm.trans q
    refine .inr ⟨d + 1, .round u d z x m y s S cov (fun j hj => ?_) C'⟩
    have sent : (x j).stage = .Sent := (Parts.along_round (s.common.good hj).1.1 ((s.common.each j hj).2.1 ▸ in_a_batch t)
      (round_of (S.all.state j hj).2.2.1 (S.each j hj).1).2).2 _ rfl
    have now : (x j).now = .Working := (take_now (e j hj).1).2.resolve_left fun c =>
      nomatch sent.symm.trans (((C.good hj).2 (now_eq c nofun).1).1 (now_eq c nofun).2).1
    have R : InRound (x j) D (m j) := by
      cases (inv W A L (K.2 j hj) (B j hj)).2.2.2 with
      | commit _ c => exact nomatch now.symm.trans c
      | reveal c => exact nomatch now.symm.trans c
      | round R => exact R
      | lock c => exact nomatch now.symm.trans c
    have := (reply_reads (C.good hj).1 R (rank_at (m := m) (C.good hj).1 (C.each j hj).2.1 (C.each j hj).2.2) (by rwa [(C.each j hj).2.1])).2.1
    rw [hd j hj, (C.each j hj).2.1] at this
    exact ⟨now, (e j hj).2, _, (e j hj).1, this⟩
  | alone x D j y t hj a c ih =>
    rcases ih with J | ⟨d, s⟩
    · exact (not_alone ((stands W A L (together t) K).1.good hj) (J j hj).1 a).elim
    · exact .inr ⟨d, .alone x d j y s hj a c (stands W A L (together (.alone x D j y t hj a c)) K).1⟩
  | given _ _ _ _ _ _ _ ih => exact ih

end Refine.SeedEngineFirm.Honest.Gap

import Refine.Graupel.Proof.GameRel
import Refine.Graupel.Proof.Signer
/-! # The machine's step against the model's: preprocessing, refusals, and the steps that the relay answers -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (O : Table')
/-- Commands other than requests, and messages in the phases of preprocessing. -/
def BCase (ph : Phase) : Command types ⊕ Option Bytes → Prop
  | .inl (.sign _) => False
  | .inl _ => True
  | .inr _ => match ph with | .committed _ | .opened _ | .bound _ _ => True | _ => False
namespace GameStepB
variable {D O}
theorem idle_of_phase {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) {r : ℕ} (h : ph r = .idle) : m.run r = .idle := by
  by_cases hi : p.id.val < D.N
  · have := hr.runs r hi
    rw [h] at this
    cases hm : m.run r <;> simp_all [HeldRel]
  · exact ((hr.outside (not_lt.1 hi)).1 r).1
theorem started_of_phase {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) {r : ℕ} (h : ph r ≠ .idle) : started r :=
  Classical.byContradiction fun hs => h (hr.fresh r hs).2.2

/-- A run that holds no session ends, and its batch, if any, stays away. -/
theorem idle_update {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) {r : ℕ} (hs : started r)
    (hn : (ph r).session = none) :
    D.PartyRel O p { m with run := update m.run r .idle } s (update ph r .idle) rd started where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' h' := by
    have hne : r' ≠ r := fun e => h' (e ▸ hs)
    simpa [update, hne] using hr.fresh r' h'
  runs r' hi := by
    by_cases e : r' = r
    · subst e; simp [update, HeldRel]
    · simpa [update, e] using hr.runs r' hi
  outside hN := by
    refine ⟨fun r' => ?_, (hr.outside hN).2⟩
    by_cases e : r' = r
    · subst e; simp [update]
    · simpa [update, e] using (hr.outside hN).1 r'
  seen := hr.seen
  ready := hr.ready
  task := hr.task
  held r' rid h' := by
    by_cases e : r' = r
    · subst e; simp [update, Phase.holds] at h'
    · exact hr.held r' rid (by simpa [update, e] using h')
  away rid h1 h2 := by
    obtain ⟨r', h'⟩ := hr.away rid h1 h2
    have e : r' ≠ r := fun e => by subst e; rw [hn] at h'; exact absurd h' (by simp)
    exact ⟨r', by simpa [update, e] using h'⟩
  unique r1 r2 rid h1 h2 := by
    by_cases e1 : r1 = r
    · subst e1; simp [update, Phase.holds] at h1
    by_cases e2 : r2 = r
    · subst e2; simp [update, Phase.holds] at h2
    exact hr.unique r1 r2 rid (by simpa [update, e1] using h1) (by simpa [update, e2] using h2)
theorem holds_of_session {ph : Phase} {rid : Digest} (h : ph.session = some rid) : ph.holds = some rid := by
  cases ph <;> simp_all [Phase.session, Phase.holds]

/-- A session ends, and its batch is free again. -/
theorem free_update {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) {r : ℕ} (hs : started r) {t : Task} {rid : Digest}
    (hses : (ph r).session = some rid) (hi : p.id.val < D.N) (b : party.Batch D.Eng D.Blk D.Att) (hb : dig b.id = rid)
    (hready : ∃ view bodies kept, s.batch rid = some (.ready t view bodies kept))
    (hR : (D.setting O p hr.dealt hi).Ready b (s.batch rid)) :
    D.PartyRel O p { m with run := update m.run r .idle, batch := update m.batch rid (some (some b)) } s
      (update ph r .idle) (update rd rid (some t)) started where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' h' := by
    have hne : r' ≠ r := fun e => h' (e ▸ hs)
    simpa [update, hne] using hr.fresh r' h'
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simp [update, HeldRel]
    · simpa [update, e] using hr.runs r' hi'
  outside hN := absurd hi (not_lt.2 hN)
  seen rid' := by
    by_cases e : rid' = rid
    · subst e; obtain ⟨v, x, k, h⟩ := hready; simp [update, h]
    · simpa [update, e] using hr.seen rid'
  ready rid' b' h' := by
    by_cases e : rid' = rid
    · subst e
      have h'' : b = b' := by simpa [update] using h'
      subst h''
      obtain ⟨v, x, k, h⟩ := hready
      exact ⟨hi, t, v, x, k, by simp [update], hb, h, hR⟩
    · simpa [update, e] using hr.ready rid' b' (by simpa [update, e] using h')
  task rid' t' h' := by
    by_cases e : rid' = rid
    · subst e; exact ⟨b, by simp [update]⟩
    · simpa [update, e] using hr.task rid' t' (by simpa [update, e] using h')
  held r' rid' h' := by
    by_cases e : r' = r
    · subst e; simp [update, Phase.holds] at h'
    have h'' : (ph r').holds = some rid' := by simpa [update, e] using h'
    by_cases e' : rid' = rid
    · subst e'; exact absurd (hr.unique r' r rid' h'' (holds_of_session hses)) e
    · simpa [update, e'] using hr.held r' rid' h''
  away rid' h1 h2 := by
    by_cases e' : rid' = rid
    · subst e'; simp [update] at h1
    obtain ⟨r', h'⟩ := hr.away rid' (by simpa [update, e'] using h1) h2
    have e : r' ≠ r := fun e => by subst e; rw [hses] at h'; exact e' (Option.some.inj h').symm
    exact ⟨r', by simpa [update, e] using h'⟩
  unique r1 r2 rid' h1 h2 := by
    by_cases e1 : r1 = r
    · subst e1; simp [update, Phase.holds] at h1
    by_cases e2 : r2 = r
    · subst e2; simp [update, Phase.holds] at h2
    exact hr.unique r1 r2 rid' (by simpa [update, e1] using h1) (by simpa [update, e2] using h2)
theorem after_ok {α ε : Type} {y : α} {f : α → D.Outcome} {e : D.Outcome} :
    after (.ok (core.result.Result.Ok (E := ε) y)) f e = f y := by
  have p : ∃ y', (Result.ok (core.result.Result.Ok (E := ε) y) : Result _) = .ok (core.result.Result.Ok y') := ⟨y, rfl⟩
  rw [after, dif_pos p]
  have hs := p.choose_spec
  rw [Result.ok.injEq, core.result.Result.Ok.injEq] at hs
  exact congrArg f hs.symm
theorem map_ok_unit {T : Type} (b : T) :
    (core.result.Result.Ok (E := Unit) <$> (Result.ok b : Result T)) = Result.ok (core.result.Result.Ok b) := by
  rw [← bind_pure_comp, bind_tc_ok]; rfl
/-! ## What the model's preprocessing steps change -/
@[simp] theorem value_draw_seed {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (s : Seed) (k : Seed → Prog Q R α) :
    value g s (Prog.draw (unif Seed) k) = value g s (k s) := by simp [value]
@[simp] theorem value_ask' {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (s : Seed) (x : Q) (k : R x → Prog Q R α) :
    value g s (Prog.ask x k) = value g s (k (g x)) := rfl
@[simp] theorem value_ret' {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (s : Seed) (a : α) :
    value g s (Prog.ret a : Prog Q R α) = a := rfl
section Frames
variable {E : Evaluator} (g : (x : Call E) → x.Ans) (seed : Seed) (s : State E) (r : ℕ)
/-- B1 refuses, or commits to a piece of the coin. -/
theorem frame_B1 (t : Task) (h : s.run r = .idle) :
    value g seed (_root_.Graupel.step s r (.start t)) = (.refused, s) ∨ s.secrets.id.val < s.secrets.N ∧
      ∃ string tid o c, value g seed (_root_.Graupel.step s r (.start t)) =
        (.coinCommitment c, s.put r (.coinCommitted t string tid o c)) := by
  unfold _root_.Graupel.step
  simp only [h]
  split_ifs with hc
  · simp only [value_bind, value_pure]; exact .inr ⟨hc.2.2 _ hc.1, _, _, _, _, rfl⟩
  · exact .inl rfl
/-- B2 stops, or opens the piece. -/
theorem frame_B2 (L : ByParty Digest) {t : Task} {string : Seed} {tid c : Digest} {o : Opener}
    (h : s.run r = .coinCommitted t string tid o c) :
    value g seed (_root_.Graupel.step s r (.coinCommitments L)) = (.dropped, s.put r .idle) ∨ On (· ∈ t.signers) L ∧
      value g seed (_root_.Graupel.step s r (.coinCommitments L)) =
        (.coinOpener o, s.put r (.coinOpened t string tid o L)) := by
  unfold _root_.Graupel.step
  simp only [h]
  split_ifs with hc
  · exact .inr ⟨hc.1, rfl⟩
  · exact .inl rfl
/-- B3 stops, or commits to a batch under a new identifier. -/
theorem frame_B3 (o : ByParty Opener) {t : Task} {string : Seed} {tid : Digest} {own : Opener} {L : ByParty Digest}
    (h : s.run r = .coinOpened t string tid own L) :
    value g seed (_root_.Graupel.step s r (.coinOpeners o)) = (.dropped, s.put r .idle) ∨ On (· ∈ t.signers) o ∧
      ∃ rid y kept, s.batch rid = none ∧ value g seed (_root_.Graupel.step s r (.coinOpeners o)) =
        (.commitments rid y, (s.put r (.bound rid)).store rid (.committed t kept)) := by
  unfold _root_.Graupel.step
  simp only [h]
  split_ifs with hc
  · rw [value_bind]
    generalize value g seed (openAll _ _ _ _) = z
    cases z with
    | none => exact .inl rfl
    | some pieces =>
      simp only [value_bind, value_ite, value_pure]
      split_ifs with hb
      · exact .inr ⟨hc.1, _, _, _, hb.2, rfl⟩
      · exact .inl rfl
  · exact .inl rfl
/-- B4 drops the batch, or makes it ready. -/
theorem frame_B4 (bx : Bodies) {rid : Digest} {t : Task} {kept : ByAttempt (Kept E × Digest)} (h : s.run r = .bound rid)
    (hb : s.batch rid = some (.committed t kept)) :
    value g seed (_root_.Graupel.step s r (.bodies bx)) = (.dropped, (s.put r .idle).store rid .dropped) ∨
      (∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (bx a).2) ∧ ∃ view kept', value g seed (_root_.Graupel.step s r (.bodies bx)) =
        (.done, (s.put r .idle).store rid (.ready t view bx kept')) := by
  unfold _root_.Graupel.step
  simp only [h, hb]
  split_ifs with hc
  · rw [value_map]; exact .inr ⟨fun a => (hc a).1, _, _, rfl⟩
  · exact .inl rfl
attribute [local irreducible] each pickChallenge commitW gated shareValue shareResponse pad openAll forEach digest in
theorem value_step_seed (x : Input) (hx : ∀ t, x ≠ .start t) :
    value g seed (_root_.Graupel.step s r x) = value g 0 (_root_.Graupel.step s r x) := by
  refine value_noDraw g ?_ _ _
  unfold _root_.Graupel.step
  split
  · exact absurd rfl (hx _)
  all_goals (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact noDraw_hash _ | exact noDraw_oracle _ | exact noDraw_coins _ _ _ _ | exact noDraw_pad _ _ _ _ | exact noDraw_gated _ _ _ _ | exact noDraw_digest _ _ | exact noDraw_pickChallenge _ _ _ | exact noDraw_commitW _ _ _ _ _ _ | exact noDraw_shareValue _ _ _ _ _ | exact noDraw_shareResponse _ _ _ _ _ _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_openAll) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split))
end Frames

/-! ## How a step keeps the relation -/
section Keep
variable {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task} {started : ℕ → Prop}
theorem held_congr {hp : D.Dealt O p} {hi : p.id.val < D.N} {h : D.Held} {run : Run D.E} {x : Phase}
    {batch : Digest → Option (Batch D.E)} {rid : Digest} (sb : Option (Batch D.E)) (hne : x.holds ≠ some rid)
    (e : D.HeldRel O p hp hi h run x batch) : D.HeldRel O p hp hi h run x (update batch rid sb) := by
  cases h <;> cases x <;> simp only [HeldRel] at e ⊢ <;>
    simp only [Phase.holds, ne_eq, Option.some.injEq] at hne <;> first | exact e | (rw [update_of_ne hne]; exact e)
theorem mark_started (hr : D.PartyRel O p m s ph rd started) (r : ℕ) :
    D.PartyRel O p m s ph rd (update started r True) :=
  { hr with fresh := fun r' h => hr.fresh r' fun h' => h (by by_cases e : r' = r <;> simp [update, e, h']) }
/-- Run r moves, and no batch does. -/
theorem run_update (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hi : p.id.val < D.N) (h' : D.Held) (run' : Run D.E)
    (x : Phase) (hold : (ph r).session = none) (hnew : x.holds = none)
    (hrel : D.HeldRel O p hr.dealt hi h' run' x s.batch) :
    D.PartyRel O p { m with run := update m.run r h' } (s.put r run') (update ph r x) rd (update started r True) where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' h := by
    have e : r' ≠ r := fun e => h (by simp [e])
    simpa [State.put, update_of_ne e] using hr.fresh r' (by simpa [update_of_ne e] using h)
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simpa [State.put] using hrel
    · simpa [State.put, update_of_ne e] using hr.runs r' hi'
  outside hN := absurd hi (not_lt.2 hN)
  seen := hr.seen
  ready := hr.ready
  task := hr.task
  held r' rid h := by
    by_cases e : r' = r
    · subst e; simp [hnew] at h
    · exact hr.held r' rid (by simpa [update_of_ne e] using h)
  away rid h1 h2 := by
    obtain ⟨r', h⟩ := hr.away rid h1 h2
    have e : r' ≠ r := fun e => by subst e; simp [hold] at h
    exact ⟨r', by simpa [update_of_ne e] using h⟩
  unique r1 r2 rid h1 h2 := by
    by_cases e1 : r1 = r
    · subst e1; simp [hnew] at h1
    by_cases e2 : r2 = r
    · subst e2; simp [hnew] at h2
    exact hr.unique r1 r2 rid (by simpa [update_of_ne e1] using h1) (by simpa [update_of_ne e2] using h2)
/-- Run r moves, and so does the batch rid, which no other run holds. -/
theorem batch_update (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hi : p.id.val < D.N) (h' : D.Held) (run' : Run D.E)
    (x : Phase) (rid : Digest) (mb : Option (party.Batch D.Eng D.Blk D.Att)) (sb : Batch D.E) (free : Option Task)
    (others : ∀ r', r' ≠ r → (ph r').holds ≠ some rid) (hold : ∀ rid', (ph r).session = some rid' → rid' = rid)
    (hnew : ∀ rid', x.holds = some rid' → rid' = rid ∧ mb = none)
    (hrel : D.HeldRel O p hr.dealt hi h' run' x (update s.batch rid (some sb)))
    (ready : ∀ b, mb = some b → ∃ t view bodies kept, free = some t ∧ dig b.id = rid ∧ sb = .ready t view bodies kept ∧
      (D.setting O p hr.dealt hi).Ready b (some sb))
    (task : free.isSome → mb.isSome)
    (away : mb = none → (∃ t view bodies kept, sb = .ready t view bodies kept) → x.session = some rid) :
    D.PartyRel O p { m with run := update m.run r h', batch := update m.batch rid (some mb) } ((s.put r run').store rid sb)
      (update ph r x) (update rd rid free) (update started r True) where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' h := by
    have e : r' ≠ r := fun e => h (by simp [e])
    simpa [State.put, State.store, update_of_ne e] using hr.fresh r' (by simpa [update_of_ne e] using h)
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simpa [State.put, State.store] using hrel
    · simpa [State.put, State.store, update_of_ne e] using held_congr (some sb) (others r' e) (hr.runs r' hi')
  outside hN := absurd hi (not_lt.2 hN)
  seen rid' := by
    by_cases e : rid' = rid
    · subst e; simp [State.put, State.store]
    · simpa [State.put, State.store, update_of_ne e] using hr.seen rid'
  ready rid' b h := by
    by_cases e : rid' = rid
    · subst e
      obtain ⟨t, v, y, k, h1, h2, h3, h4⟩ := ready b (by simpa using h)
      exact ⟨hi, t, v, y, k, by simp [h1], h2, by simp [State.store, h3], by
        simp only [State.store, update_self]; exact h4⟩
    · simpa [State.put, State.store, update_of_ne e] using hr.ready rid' b (by simpa [update_of_ne e] using h)
  task rid' t h := by
    by_cases e : rid' = rid
    · subst e
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (task (by simp only [update_self] at h; simp [h]))
      exact ⟨b, by simp [hb]⟩
    · simpa [update_of_ne e] using hr.task rid' t (by simpa [update_of_ne e] using h)
  held r' rid' h := by
    by_cases e : r' = r
    · subst e
      obtain ⟨rfl, h2⟩ := hnew rid' (by simpa using h)
      simp [h2]
    have h'' : (ph r').holds = some rid' := by simpa [update_of_ne e] using h
    have e' : rid' ≠ rid := fun e' => others r' e (e' ▸ h'')
    simpa [update_of_ne e'] using hr.held r' rid' h''
  away rid' h1 h2 := by
    by_cases e' : rid' = rid
    · subst e'
      exact ⟨r, by simpa using away (by simpa using h1) (by simpa [State.store] using h2)⟩
    obtain ⟨r', h⟩ := hr.away rid' (by simpa [update_of_ne e'] using h1)
      (by simpa [State.put, State.store, update_of_ne e'] using h2)
    have e : r' ≠ r := fun e => e' (hold rid' (e ▸ h))
    exact ⟨r', by simpa [update_of_ne e] using h⟩
  unique r1 r2 rid' h1 h2 := by
    by_cases e1 : r1 = r <;> by_cases e2 : r2 = r
    · rw [e1, e2]
    · subst e1
      obtain ⟨rfl, -⟩ := hnew rid' (by simpa using h1)
      exact absurd (by simpa [update_of_ne e2] using h2) (others r2 e2)
    · subst e2
      obtain ⟨rfl, -⟩ := hnew rid' (by simpa using h2)
      exact absurd (by simpa [update_of_ne e1] using h1) (others r1 e1)
    · exact hr.unique r1 r2 rid' (by simpa [update_of_ne e1] using h1) (by simpa [update_of_ne e2] using h2)
end Keep

theorem vector_spec {y : Bytes} (h : y.length + 321 ≤ Usize.max) :
    ∃ v, vector y = some v ∧ bytes v.deref.val = y ∧ v.deref.length = y.length := by
  refine ⟨_, dif_pos h, ?_, ?_⟩ <;> simp [alloc.vec.Vec.deref]
theorem not_on_none {n : ℕ} {β : Type} {P : Fin n → Prop} (k : Fin n) (h : P k) : ¬ On P (fun _ => (none : Option β)) :=
  fun e => by simpa using (e k).2 h
theorem coupled_seed {α β γ : Type} {R : β → γ → Prop} (μ : PMF α) {f : α → β} {g : α → γ} (h : ∀ a, R (f a) (g a)) :
    Coupled R 1 0 (μ.map f) (μ.map g) :=
  Coupled.map ((Coupled.refl μ).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
theorem after_err {α ε : Type} {k : ε} {f : α → D.Outcome} {e : D.Outcome} :
    after (.ok (core.result.Result.Err (T := α) k)) f e = e := by
  rw [after, dif_neg]
  rintro ⟨y, hy⟩
  rw [Result.ok.injEq] at hy
  cases hy
end GameStepB
open GameStepB

/-- **A step that the relay answers itself.** The model's party does not move. -/
theorem step_local (p : Secrets) (m : D.Machine) (s : State D.E) (ph : ℕ → Phase) (rd : Digest → Option Task)
    (started : ℕ → Prop) (hP : Parties) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (x : Option Bytes) (seed : Seed) (w : Record)
    (i : Party) (hw : w.run i = ph) (hd : w.ready i = rd)
    (hx : ph r = .idle ∨ x = none ∨ ∃ y, x = some y ∧ Usize.max < y.length + 321) :
    let w' := match ph r, x with
      | .idle, _ => w
      | .requested t rid _, none | .told t rid _, none => Record.next
          { w with run := update w.run i (update (w.run i) r (.bound t rid)) } i r (.inr (decode .idle [])) .done
      | _, none => w.next i r (.inr (decode .idle [])) .dropped
      | _, some _ => w
    (D.step (D.X O) r (.inr x) seed m).1 = (none, []) ∧
      D.PartyRel O p (D.step (D.X O) r (.inr x) seed m).2 s (w'.run i) (w'.ready i) started := by
  intro w'
  by_cases hi : p.id.val < D.N
  · have hrun := hr.runs r hi
    by_cases hp : ph r = .idle
    · have hm := idle_of_phase hr hp
      have e : D.step (D.X O) r (.inr x) seed m = ((none, []), m) := by simp only [Deployment.step, hm]
      have ew : w' = w := by simp only [w', hp]
      rw [e, ew, hw, hd]; exact ⟨rfl, hr⟩
    have hst := started_of_phase hr hp
    rcases hx with hx | rfl | ⟨y, rfl, hy⟩
    · exact absurd hx hp
    · -- The network lets the run time out.
      have stopped : ∀ (h : D.Held), m.run r = h → (∀ st, h ≠ .requested st) → (∀ st, h ≠ .told st) →
          (ph r).session = none →
          (D.step (D.X O) r (.inr none) seed m).1 = (none, []) ∧
          D.PartyRel O p (D.step (D.X O) r (.inr none) seed m).2 s (w'.run i) (w'.ready i) started := by
        intro h hm h1 h2 hn
        have e : D.step (D.X O) r (.inr none) seed m = ((none, []), { m with run := update m.run r .idle }) := by
          simp only [Deployment.step, hm]
          split <;> first | (simp_all; done) | (rw [← hm, Function.update_eq_self])
        have ew : w'.run i = update ph r .idle ∧ w'.ready i = rd := by
          simp only [w']
          split <;> simp_all [Record.next, Phase.session]
        rw [e, ew.1, ew.2]
        exact ⟨rfl, idle_update hr hst hn⟩
      have hsec := hr.secrets
      cases hph : ph r with
      | idle => exact absurd hph hp
      | committed t =>
        obtain ⟨x, hm⟩ : ∃ x, m.run r = .committed x := by
          cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
          exact ⟨_, rfl⟩
        exact stopped _ hm (by simp) (by simp) (by simp [hph, Phase.session])
      | opened t =>
        obtain ⟨x, hm⟩ : ∃ x, m.run r = .opened x := by
          cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
          exact ⟨_, rfl⟩
        exact stopped _ hm (by simp) (by simp) (by simp [hph, Phase.session])
      | bound t rid =>
        obtain ⟨x, hm⟩ : ∃ x, m.run r = .bound x := by
          cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
          exact ⟨_, rfl⟩
        exact stopped _ hm (by simp) (by simp) (by simp [hph, Phase.session])
      | requested t rid I =>
        obtain ⟨x, hm⟩ : ∃ x, m.run r = .requested x := by
          cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
          exact ⟨_, rfl⟩
        simp only [HeldRel, hph, hm] at hrun
        obtain ⟨view, μ, bodies, taken, hs, hI, hid, hReq⟩ := hrun
        have hab := (hP (D.setting O p hr.dealt hi) s r hsec).2.2.2.2.2.2.2.1.1 x rid hReq
        obtain ⟨b, eb, hb1, hb2⟩ := spec_imp_exists hab
        have hbid : dig b.id = rid := by rw [hb1, hid]
        have eb' : party.WOpened.abandon D.I x = @Result.ok (party.Batch D.Eng D.Blk D.Att) b := eb
        have e : D.step (D.X O) r (.inr none) seed m =
            ((none, []), { m with run := update m.run r .idle, batch := update m.batch rid (some (some b)) }) := by
          simp only [Deployment.step, hm]
          rw [eb']
          erw [map_ok_unit, after_ok]
          rw [hbid]
        have hready : ∃ view bodies kept, s.batch rid = some (.ready t view bodies kept) := by
          rw [hs] at hReq
          rcases hb : s.batch rid with _ | (_ | ⟨t', view', bodies', kept⟩ | _) <;>
            simp only [Setting.Requested, hb] at hReq
          exact ⟨view', bodies', kept, by rw [hReq.1]⟩
        have ew : w'.run i = update ph r .idle ∧ w'.ready i = update rd rid (some t) := by
          simp [w', hph, Record.next, hw, hd]
        rw [e, ew.1, ew.2]
        exact ⟨rfl, free_update hr hst (by simp [hph, Phase.session]) hi b hbid hready hb2⟩
      | told t rid I =>
        obtain ⟨x, hm⟩ : ∃ x, m.run r = .told x := by
          cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
          exact ⟨_, rfl⟩
        simp only [HeldRel, hph, hm] at hrun
        obtain ⟨view, live, hs, hI, hid, hTold⟩ := hrun
        have hab := (hP (D.setting O p hr.dealt hi) s r hsec).2.2.2.2.2.2.2.1.2 x rid hTold
        obtain ⟨b, eb, hb1, hb2⟩ := spec_imp_exists hab
        have hbid : dig b.id = rid := by rw [hb1, hid]
        have eb' : party.StatisticShared.abandon D.I x = @Result.ok (party.Batch D.Eng D.Blk D.Att) b := eb
        have e : D.step (D.X O) r (.inr none) seed m =
            ((none, []), { m with run := update m.run r .idle, batch := update m.batch rid (some (some b)) }) := by
          simp only [Deployment.step, hm]
          rw [eb']
          erw [map_ok_unit, after_ok]
          rw [hbid]
        have hready : ∃ view bodies kept, s.batch rid = some (.ready t view bodies kept) := by
          rw [hs] at hTold
          rcases hb : s.batch rid with _ | (_ | ⟨t', view', bodies', kept⟩ | _) <;>
            simp only [Setting.Told, hb] at hTold
          exact ⟨view', bodies', kept, by rw [hTold.1]⟩
        have ew : w'.run i = update ph r .idle ∧ w'.ready i = update rd rid (some t) := by
          simp [w', hph, Record.next, hw, hd]
        rw [e, ew.1, ew.2]
        exact ⟨rfl, free_update hr hst (by simp [hph, Phase.session]) hi b hbid hready hb2⟩
    · have hv : vector y = none := by simp [vector]; omega
      have e : D.step (D.X O) r (.inr (some y)) seed m = ((none, []), m) := by
        simp only [Deployment.step]; split <;> first | rfl | simp_all
      have ew : w' = w := by simp only [w']
      rw [e, ew, hw, hd]; exact ⟨rfl, hr⟩
  · have ho := hr.outside (not_lt.1 hi)
    have hm : m.run r = .idle := (ho.1 r).1
    have hp : ph r = .idle := (ho.1 r).2
    have e : D.step (D.X O) r (.inr x) seed m = ((none, []), m) := by
      simp only [Deployment.step, hm]
    have ew : w' = w := by simp only [w', hp]
    rw [e, ew, hw, hd]
    exact ⟨rfl, hr⟩
namespace GameStepB
variable {D O} {p : Secrets} {m : D.Machine} {s : State D.E} {started : ℕ → Prop} {w : Record} {i : Party} {r : ℕ}
variable (D O p started w i r) in
/-- The two steps give the same reply and notes, and keep the relation. -/
def Same (x' : Command types ⊕ Input) (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) : Prop :=
  a.1 = (reply (w.run i r).signers b.1.1, b.1.2) ∧
    D.PartyRel O p a.2 b.2 ((w.next i r x' b.1.1).run i) ((w.next i r x' b.1.1).ready i) (update started r True)

theorem same_refused (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) (x' : Command types ⊕ Input) :
    Same D O p started w i r x' ((none, []), m) ((.refused, []), s) :=
  ⟨rfl, by simpa [Record.next] using mark_started hr r⟩
theorem same_stop (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) (hi : p.id.val < D.N) (x' : Command types ⊕ Input)
    (h : (w.run i r).session = none) : Same D O p started w i r x' ((none, []), { m with run := update m.run r .idle })
      ((.dropped, notes .dropped), s.put r .idle) := by
  refine ⟨rfl, ?_⟩
  have e : w.next i r x' .dropped = { w with run := update w.run i (update (w.run i) r .idle) } := by
    simp only [Record.next]
  simpa [e] using run_update hr r hi .idle .idle .idle h rfl trivial

theorem same_start (hP : Parties) (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) (hs : ¬ started r) (t : Task)
    (seed : Seed) : Same D O p started w i r (.inl (.other (.inl t))) (D.step (D.X O) r (.inl (.other (.inl t))) seed m)
      (D.modelStep O s r (.inl (.other (.inl t))) seed) := by
  obtain ⟨hm, hrun, hph⟩ := hr.fresh r hs
  have hsec := hr.secrets
  have hV := frame_B1 (answers O D.F s.secrets.keys) seed s r t hrun
  simp only [modelStep, input]
  by_cases hi : p.id.val < D.N
  · have hlen : (taskBytes m.handle t).length + 321 ≤ Usize.max := by
      have := usize_big; have := card_le t.signers
      simp only [taskBytes, List.length_append, List.length_ofFn, List.length_singleton, numbers_length]; omega
    obtain ⟨v, hv, hb, -⟩ := vector_spec hlen
    obtain ⟨k₀, hsh, hk, htable⟩ := hr.share.1 hi
    have claim := ((hP (D.setting O p hr.dealt hi) s r hsec).1 k₀ v.deref (arr 48#usize seed) hk hrun).1 t
      (by rw [hb, hr.handle]; rfl)
    obtain ⟨out, e, hout⟩ := spec_imp_exists claim
    have e' : @party.start (D.X O) _ k₀ (D.load p.table) v.deref (arr 48#usize seed) = .ok out := e
    have hy : (D.setting O p hr.dealt hi).step s r (.start t) (fixed 48 (arr 48#usize seed).val) =
        value (answers O D.F s.secrets.keys) seed (_root_.Graupel.step s r (.start t)) := by
      rw [show fixed 48 (arr 48#usize seed).val = seed from fixed_arr 48#usize seed, hsec]; rfl
    simp only [hy] at hout
    simp only [Deployment.step, hm, hsh, hv, hr.table, e']
    rcases out with ⟨st, msg⟩ | k
    · rw [after_ok]
      rcases hV with hV | ⟨-, string, tid, o, c, hV⟩ <;> simp only [hV] at hout ⊢
      · simp [reply] at hout
      · refine ⟨by simp [hph, Phase.signers, hout.1, notes], ?_⟩
        have := run_update hr r hi (.committed st) (.coinCommitted t string tid o c) (.committed t)
          (by simp [hph, Phase.session]) rfl ⟨_, _, _, _, rfl, by simpa [State.put] using hout.2.1⟩
        simpa [Record.next, hph, hsh, hr.table] using this
    · rw [after_err]
      rcases hV with hV | ⟨-, string, tid, o, c, hV⟩ <;> simp only [hV] at hout ⊢
      · exact same_refused hr _
      · simp only [reduceCtorEq, if_false] at hout
        exact absurd htable hout.2
  · rcases hV with hV | ⟨h, -⟩
    · simp only [Deployment.step, hm, hr.share.2 (not_lt.1 hi), hV]
      exact same_refused hr _
    · rw [hsec, hr.dealt.N] at h; exact absurd h hi

theorem inside (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) (h : w.run i r ≠ .idle) : p.id.val < D.N :=
  not_le.1 fun hN => h ((hr.outside hN).1 r).2
theorem exists_list {n : ℕ} (S : Finset Party) (y : Bytes) (h : y.length = n * #S) :
    ∃ L : ByParty (Fin n → Fin 256), On (· ∈ S) L ∧ y = row (entries L) := by
  obtain ⟨l, hl, e⟩ := exists_row (m := n) y _ h
  obtain ⟨L, hL, e'⟩ := exists_entries S l hl
  exact ⟨L, hL, by rw [e', e]⟩

theorem same_committed (hP : Parties) (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) {t : Task}
    (hph : w.run i r = .committed t) (y : Bytes) (hy : y.length + 321 ≤ Usize.max) (seed : Seed) :
    Same D O p started w i r (.inr (decode (.committed t) y)) (D.step (D.X O) r (.inr (some y)) seed m)
      (D.modelStep O s r (.inr (decode (.committed t) y)) seed) := by
  have hi := inside hr (r := r) (by simp [hph])
  have hrun := hr.runs r hi
  have hsec := hr.secrets
  obtain ⟨st, hm⟩ : ∃ x, m.run r = .committed x := by
    cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
    exact ⟨_, rfl⟩
  simp only [HeldRel, hph, hm] at hrun
  obtain ⟨string, tid, o, c, hs, hst⟩ := hrun
  obtain ⟨v, hv, hb, hl⟩ := vector_spec hy
  have claim := (hP (D.setting O p hr.dealt hi) s r hsec).2.1 st v.deref t string tid o c hs hst
  simp only [modelStep, input, decode, Deployment.step, hm, hv]
  rw [value_step_seed _ _ _ _ _ (by simp)]
  by_cases h : ∃ L : ByParty Digest, On (· ∈ t.signers) L ∧ y = row (entries L)
  · rw [choose, dif_pos h]
    obtain ⟨hL, hyL⟩ := h.choose_spec
    generalize h.choose = L at hL hyL ⊢
    obtain ⟨out, e, hout⟩ := spec_imp_exists (claim.1 L hL (hb.trans hyL))
    have hV := frame_B2 (answers O D.F s.secrets.keys) 0 s r L hs
    have hy : (D.setting O p hr.dealt hi).step s r (.coinCommitments L) =
        value (answers O D.F s.secrets.keys) 0 (_root_.Graupel.step s r (.coinCommitments L)) := by rw [hsec]; rfl
    simp only [hy] at hout
    rw [e]
    rcases out with ⟨st', msg⟩ | k
    · rw [after_ok]
      rcases hV with hV | ⟨-, hV⟩ <;> simp only [hV] at hout ⊢
      · simp [reply] at hout
      · refine ⟨by simp [hph, Phase.signers, hout.1, notes], ?_⟩
        have := run_update hr r hi (.opened st') (.coinOpened t string tid o L) (.opened t)
          (by simp [hph, Phase.session]) rfl ⟨_, _, _, _, rfl, by simpa [State.put] using hout.2⟩
        simpa [Record.next, hph] using this
    · rw [after_err]
      rcases hV with hV | ⟨-, hV⟩ <;> simp only [hV] at hout ⊢
      · exact same_stop hr hi _ (by simp [hph, Phase.session])
      · simp at hout
  · rw [choose, dif_neg h]
    obtain ⟨out, e, rfl⟩ := spec_imp_exists (claim.2 fun e => h (exists_list _ _ (hl ▸ e)))
    rw [e, after_err]
    rw [hs] at hst
    rcases frame_B2 (answers O D.F s.secrets.keys) 0 s r (fun _ => none) hs with hV | ⟨hn, -⟩
    · rw [hV]; exact same_stop hr hi _ (by simp [hph, Phase.session])
    · exact absurd hn (not_on_none _ hst.1.2.1)

theorem same_opened (hP : Parties) (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) {t : Task}
    (hph : w.run i r = .opened t) (y : Bytes) (hy : y.length + 321 ≤ Usize.max) (seed : Seed) :
    Same D O p started w i r (.inr (decode (.opened t) y)) (D.step (D.X O) r (.inr (some y)) seed m)
      (D.modelStep O s r (.inr (decode (.opened t) y)) seed) := by
  have hi := inside hr (r := r) (by simp [hph])
  have hrun := hr.runs r hi
  have hsec := hr.secrets
  obtain ⟨st, hm⟩ : ∃ x, m.run r = .opened x := by
    cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
    exact ⟨_, rfl⟩
  simp only [HeldRel, hph, hm] at hrun
  obtain ⟨string, tid, own, L, hs, hst⟩ := hrun
  obtain ⟨v, hv, hb, hl⟩ := vector_spec hy
  have claim := (hP (D.setting O p hr.dealt hi) s r hsec).2.2.1 st v.deref t string tid own L hs hst
  simp only [modelStep, input, decode, Deployment.step, hm, hv, hr.table]
  have stop := same_stop hr hi (r := r)
  simp only [hr.table] at stop
  rw [value_step_seed _ _ _ _ _ (by simp)]
  by_cases h : ∃ o : ByParty Opener, On (· ∈ t.signers) o ∧ y = row (entries o)
  · rw [choose, dif_pos h]
    obtain ⟨hL, hyL⟩ := h.choose_spec
    generalize h.choose = o at hL hyL ⊢
    obtain ⟨out, e, hout⟩ := spec_imp_exists (claim.1 o hL (hb.trans hyL))
    have e' : @party.CoinOpened.commit_nonces (D.X O) _ _ _ D.I st (D.load p.table) v.deref = .ok out := e
    have hV := frame_B3 (answers O D.F s.secrets.keys) 0 s r o hs
    have hy : (D.setting O p hr.dealt hi).step s r (.coinOpeners o) =
        value (answers O D.F s.secrets.keys) 0 (_root_.Graupel.step s r (.coinOpeners o)) := by rw [hsec]; rfl
    simp only [hy] at hout
    rw [e']
    rcases out with ⟨st', msg⟩ | k
    · erw [after_ok]
      dsimp only at hout ⊢
      by_cases hn : s.batch (dig st'.batch) = none
      · have hn' := (hr.seen _).2 hn
        erw [if_pos hn] at hout
        erw [if_pos hn']
        rcases hV with hV | ⟨-, rid, z, kept, -, hV⟩ <;> simp only [hV] at hout ⊢
        · simp [reply] at hout
        · obtain ⟨h1, h2, h3⟩ := hout
          obtain rfl : rid = dig st'.batch := by
            simp only [State.put, State.store, update_self] at h2; exact Run.bound.inj h2
          refine ⟨by simp [hph, Phase.signers, h1, notes], ?_⟩
          have free : w.ready i (dig st'.batch) = none := Option.eq_none_iff_forall_ne_some.2 fun t' e => by
            obtain ⟨b, hb⟩ := hr.task _ t' e
            rw [hn'] at hb; cases hb
          have := batch_update hr r hi (.bound st') (.bound (dig st'.batch)) (.bound t (dig st'.batch)) (dig st'.batch) none
            (.committed t kept) none (fun r' _ e => by have := hr.held r' _ e; rw [hn'] at this; cases this)
            (by simp [hph, Phase.session]) (by simp [Phase.holds])
            ⟨rfl, rfl, ⟨kept, by simp⟩, by simp only [State.store, update_self] at h3 ⊢; exact h3⟩
            (by simp) (by simp) (by simp)
          rw [← free, update_eq_self] at this
          simpa [Record.next, hph, hr.table] using this
      · erw [if_neg hn] at hout
        erw [if_neg fun e => hn ((hr.seen _).1 e)]
        rcases hV with hV | ⟨-, rid, z, kept, -, hV⟩ <;> simp only [hV] at hout ⊢
        · exact stop _ (by simp [hph, Phase.session])
        · simp at hout
    · erw [after_err]
      rcases hV with hV | ⟨-, rid, z, kept, -, hV⟩ <;> simp only [hV] at hout ⊢
      · exact stop _ (by simp [hph, Phase.session])
      · simp at hout
  · rw [choose, dif_neg h]
    obtain ⟨out, e, rfl⟩ := spec_imp_exists (claim.2 fun e => h (exists_list _ _ (hl ▸ e)))
    have e' : @party.CoinOpened.commit_nonces (D.X O) _ _ _ D.I st (D.load p.table) v.deref = .ok (.Err .Malformed) := e
    rw [e', after_err]
    rw [hs] at hst
    rcases frame_B3 (answers O D.F s.secrets.keys) 0 s r (fun _ => none) hs with hV | ⟨hn, -⟩
    · rw [hV]; exact stop _ (by simp [hph, Phase.session])
    · exact absurd hn (not_on_none _ hst.1.2.1)

theorem same_bound (hP : Parties) (hr : D.PartyRel O p m s (w.run i) (w.ready i) started) {t : Task} {rid : Digest}
    (hph : w.run i r = .bound t rid) (y : Bytes) (hy : y.length + 321 ≤ Usize.max) (seed : Seed) :
    Same D O p started w i r (.inr (decode (.bound t rid) y)) (D.step (D.X O) r (.inr (some y)) seed m)
      (D.modelStep O s r (.inr (decode (.bound t rid) y)) seed) := by
  have hi := inside hr (r := r) (by simp [hph])
  have hrun := hr.runs r hi
  have hsec := hr.secrets
  obtain ⟨st, hm⟩ : ∃ x, m.run r = .bound x := by
    cases hm : m.run r <;> simp only [HeldRel, hph, hm] at hrun
    exact ⟨_, rfl⟩
  simp only [HeldRel, hph, hm] at hrun
  obtain ⟨hs, rfl, ⟨kept, hk⟩, hst⟩ := hrun
  obtain ⟨v, hv, hb, hl⟩ := vector_spec hy
  have claim := (hP (D.setting O p hr.dealt hi) s r hsec).2.2.2.1 st v.deref t kept hs hk hst
  have held := hr.held r (dig st.batch) (by simp [hph, Phase.holds])
  have others : ∀ r', r' ≠ r → (w.run i r').holds ≠ some (dig st.batch) := fun r' e h =>
    e (hr.unique r' r _ h (by simp [hph, Phase.holds]))
  have free : w.ready i (dig st.batch) = none := Option.eq_none_iff_forall_ne_some.2 fun t' e => by
    obtain ⟨b, hb⟩ := hr.task _ t' e
    rw [held] at hb; cases hb
  have drop : ∀ x', Same D O p started w i r x' ((none, []), { m with run := update m.run r .idle })
      ((.dropped, notes .dropped), (s.put r .idle).store (dig st.batch) .dropped) := fun x' => by
    refine ⟨rfl, ?_⟩
    have e : w.next i r x' .dropped = { w with run := update w.run i (update (w.run i) r .idle) } := by
      simp only [Record.next]
    have := batch_update hr r hi .idle .idle .idle (dig st.batch) none .dropped none others
      (by simp [hph, Phase.session]) (by simp [Phase.holds]) trivial (by simp) (by simp) (by simp)
    rw [← free, update_eq_self, ← held, update_eq_self] at this
    simpa [e] using this
  simp only [modelStep, input, decode, Deployment.step, hm, hv]
  rw [value_step_seed _ _ _ _ _ (by simp)]
  by_cases h : ∃ b : Bodies, Shaped t b ∧ y = bodiesBytes t b
  · rw [choose, dif_pos h]
    obtain ⟨hL, hyL⟩ := h.choose_spec
    generalize h.choose = bx at hL hyL ⊢
    obtain ⟨out, e, hout⟩ := spec_imp_exists (claim.1 bx hL (hb.trans hyL))
    have e' : @party.NoncesCommitted.finish (D.X O) _ _ _ D.I st v.deref = .ok out := e
    have hV := frame_B4 (answers O D.F s.secrets.keys) 0 s r bx hs hk
    have hy : (D.setting O p hr.dealt hi).step s r (.bodies bx) =
        value (answers O D.F s.secrets.keys) 0 (_root_.Graupel.step s r (.bodies bx)) := by rw [hsec]; rfl
    simp only [hy] at hout
    rw [e']
    rcases out with b | k
    · erw [after_ok]
      dsimp only at hout ⊢
      rcases hV with hV | ⟨-, view, kept', hV⟩ <;> simp only [hV] at hout ⊢
      · simp at hout
      · obtain ⟨-, h2, h3⟩ := hout
        refine ⟨by simp [reply, notes], ?_⟩
        have hid : dig b.id = dig st.batch := congrArg dig h2
        rw [hid] at h3
        have := batch_update hr r hi .idle .idle .idle (dig st.batch) (some b) (.ready t view bx kept') (some t) others
          (by simp [hph, Phase.session]) (by simp [Phase.holds]) trivial
          (by rintro _ ⟨rfl⟩; exact ⟨_, _, _, _, rfl, hid, rfl, by simp only [State.store, update_self] at h3; exact h3⟩)
          (fun _ => rfl) (by simp)
        erw [hid]
        simpa [Record.next, hph] using this
    · erw [after_err]
      rcases hV with hV | ⟨-, view, kept', hV⟩ <;> simp only [hV] at hout ⊢
      · exact drop _
      · simp at hout
  · rw [choose, dif_neg h]
    obtain ⟨out, e, rfl⟩ := spec_imp_exists (claim.2 fun e => h (by
      obtain ⟨bx, h1, h2⟩ := exists_bodies t y (hl ▸ e)
      exact ⟨bx, h1, h2.symm⟩))
    have e' : @party.NoncesCommitted.finish (D.X O) _ _ _ D.I st v.deref = .ok (.Err .Malformed) := e
    rw [e', after_err]
    rw [hk] at hst
    obtain ⟨string, hsigner, -⟩ := hst
    rcases frame_B4 (answers O D.F s.secrets.keys) 0 s r (fun _ => (0, fun _ => none)) hs hk with hV | ⟨hn, -⟩
    · rw [hV]; exact drop _
    · exact absurd (hn 0) (not_on_none _ ⟨hsigner.2.1, by simp [Task.Has]⟩)
end GameStepB

/-- The forwarded steps of BCase. -/
theorem step_forward_B (hP : Parties) (p : Secrets) (m : D.Machine) (s : State D.E) (ph : ℕ → Phase) (rd : Digest → Option Task)
    (started : ℕ → Prop) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (x : Command types ⊕ Option Bytes)
    (x' : Command types ⊕ Input) (w : Record) (i : Party) (hw : w.run i = ph) (hd : w.ready i = rd)
    (hcase : BCase (ph r) x) (hx : Forwarded w i started ph r x x') :
    Coupled (fun (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) =>
      a.1 = (reply (ph r).signers b.1.1, b.1.2) ∧
      let w' := w.next i r x' b.1.1
      D.PartyRel O p a.2 b.2 (w'.run i) (w'.ready i) (update started r True)) 1 0
      ((unif Seed).map (D.step (D.X O) r x · m)) ((unif Seed).map (D.modelStep O s r x')) := by
  subst hw hd
  refine coupled_seed _ fun seed => show Same D O p started w i r x' _ _ from ?_
  rcases x with c | _ | y
  · obtain ⟨hs, rfl⟩ := hx
    have hm := (hr.fresh r hs).1
    rcases c with _ | _ | _ | _ | t | _
    case other.inl => simpa [Passes] using same_start hP hr hs t seed
    case sign => exact hcase.elim
    all_goals
      rw [if_pos (by simp only [Passes])]
      simp only [Deployment.step, hm, modelStep, input]
      exact same_refused hr _
  · exact hx.elim
  · obtain ⟨-, hy, rfl⟩ := hx
    simp only [BCase] at hcase
    cases hph : w.run i r <;> simp only [hph] at hcase
    · exact same_committed hP hr hph y hy seed
    · exact same_opened hP hr hph y hy seed
    · exact same_bound hP hr hph y hy seed

end Deployment
end Refine.Graupel

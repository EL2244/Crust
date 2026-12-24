import MoulinHelped.Proof.KeyConsistency.AboveRevealSame
import MoulinHelped.Proof.KeyConsistency.StepLate
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}
namespace Key

private theorem rid_task {d : Transcript G} {I : SessionId G} (hd : d.sid = some I) : I.1 = d.task := by
  unfold Transcript.sid at hd
  cases h : d.past.getLast? <;> simp [h] at hd
  rw [← hd]
theorem run_crowd {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {b : OnlineRun G} (hb : b ∈ z.2.1.runs) :
    ∃ (I : SessionId G) (v : Party G → OutputShares) (C : Crowd G), z.1.committed[b.own.1]? = some (I, v) ∧
      ((∃ ρ, b.transcript.task = .keygen ρ) → b.transcript.sid = some I) ∧
      2 ≤ b.transcript.past.length ∧ C ∈ (z.1.crowds ds)[b.own.1]? ∧ z.2.1.Fine g C b ∧ C.t = b.transcript.task := by
  obtain ⟨C, hC, hf⟩ := hw.tidy.runs b hb
  have hu := hf.under.1
  have hC' := hC
  simp only [World.crowds, List.getElem?_mapIdx, Option.mem_def, Option.map_eq_some_iff] at hC'
  obtain ⟨D, hD, rfl⟩ := hC'
  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.1 hw.owes
  have hn : b.own.1 < ds.length := (List.getElem?_eq_some_iff.1 hD).1
  have hn' : b.own.1 < z.1.committed.length := hlen ▸ hn
  obtain ⟨hr, hp⟩ := hall b.own.1 hn hn'
  have hbD : ds.get ⟨b.own.1, hn⟩ = D := by simpa [List.get_eq_getElem] using (List.getElem?_eq_some_iff.1 hD).2
  rw [hbD] at hr hp
  obtain ⟨h1, h2⟩ := hu
  simp only [Crowd.len, Nat.add_sub_cancel] at h1 h2
  have long : 1 ≤ D.base.afterCommit.past.length := (hw.tidy.crowds.2 _ _ hC).2.2.1
  refine ⟨(z.1.committed.get ⟨b.own.1, hn'⟩).1, (z.1.committed.get ⟨b.own.1, hn'⟩).2, _, by simp, fun ⟨ρ, hρ⟩ => ?_, by omega,
    hC, hf, ?_⟩
  · rw [← rid_upto b.transcript long (by omega), h2, Transcript.after_of_make ((congrArg Transcript.task h2).symm.trans hρ)]; exact hr
  · show D.base.afterCommit.task = b.transcript.task
    rw [← h2]; rfl
theorem answer_next_quiet (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G)
    (h : ∀ a ∈ s.runs[c]?, ∀ P, a.take s.tags (fun _ => False) r p ≠ some (.inr P)) :
    ∀ q ∈ (fixed g (State.answer realHooks (.next c r p) s)).support, q.2.tags = s.tags := by
  intro q hq
  simp only [State.answer] at hq
  rcases e : s.runs[c]? with _ | a
  · simp only [e] at hq
    rw [show (fixed g (pure (Response.quiet, s) : X (Response G × State G))) = PMF.pure (Response.quiet, s) from rfl,
      PMF.mem_support_pure_iff] at hq
    subst hq; rfl
  · simp only [e] at hq
    rcases et : a.take s.tags (fun _ => False) r p with _ | (x | P)
    · simp only [et] at hq
      rw [show (fixed g (pure (Response.quiet, s) : X (Response G × State G))) = PMF.pure (Response.quiet, s) from rfl,
        PMF.mem_support_pure_iff] at hq
      subst hq; rfl
    · simp only [et, Sum.elim_inl] at hq
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hq
      rfl
    · exact absurd et (h a e P)
theorem settle_fly_sure (c : ℕ) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (s : State G)
    {a : OnlineRun G} (h : s.runs[c]? = some a) (he : a.party ∈ f.echo) :
    ∃ y : Response G × State G, State.settle realHooks c (.send f k) s = pure y ∧ ∃ en, y.2.tags = (a.party, a.transcript, en) :: s.tags := by
  refine ⟨_, by simp [State.settle, h, realHooks]; rfl, (f.body a.own.2).entry, by simp [Run.send, he]⟩
theorem answer_next_fly (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) {a : OnlineRun G} (e : s.runs[c]? = some a)
    {f : Outgoing G OutputShares} {k' : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (et : a.take s.tags (fun _ => False) r p = some (.inr (.send f k'))) (he : a.party ∈ f.echo) :
    ∀ q ∈ (fixed g (State.answer realHooks (.next c r p) s)).support,
      ∃ en, q.2.tags = (a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, en) :: s.tags := by
  intro q hq
  simp only [State.answer, e, et, Sum.elim_inr] at hq
  have h2 : ({ s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } : State G).runs[c]? =
      some { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨y, hy, en, ht⟩ := settle_fly_sure c f k' _ h2 he
  rw [hy] at hq
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hq
  exact ⟨en, ht⟩
theorem after_step_eq (aim : Aim G) (y : OnlineMove G) (w : World G) (s : (later G g).σ) :
    ∀ r ∈ (step Task.plan (mode' Task.plan (later G g) true aim G.maxRuns) (.online y) (w, s)).support,
      ∃ q ∈ (fixed g (State.answer realHooks y s.1)).support, r = (q.1, w, q.2, s.2) := by
  intro r hr
  rw [(parts G).1 _ _ _ w s (plain_mode' _ _ _ _), PMF.mem_support_bind_iff] at hr
  obtain ⟨A, hA, hr⟩ := hr
  have hA' : A = .late y id := (PMF.mem_support_pure_iff _ _).1 hA
  subst hA'
  simp only [MoveOutcome.rest, later, PMF.map_comp] at hr
  have hr' : r ∈ (PMF.map ((fun r => (id r.1, w, r.2)) ∘ fun r => (r.1, r.2, s.2))
      (fixed g (State.answer realHooks y s.1))).support := hr
  rw [PMF.mem_support_map_iff] at hr'
  obtain ⟨q, hq, rfl⟩ := hr'
  exact ⟨q, hq, rfl⟩
theorem first_mark (aim : Aim G) (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : (later G g).σ) (hs : s.2 = true) :
    ∀ q ∈ ((mode' Task.plan (later G g) true aim G.maxRuns).firstCommit w a κ s).support, q.2.2 = true := by
  intro q hq
  simp only [mode'] at hq
  split_ifs at hq
  · change q ∈ (PMF.pure ((0 : Party G → OutputShares), (later G g).lose s)).support at hq
    rw [PMF.mem_support_pure_iff] at hq; subst hq; rfl
  · simp only [Above.pick, PMF.mem_support_map_iff] at hq
    obtain ⟨_, _, rfl⟩ := hq
    exact hs
  · change q ∈ (PMF.pure ((0 : Party G → OutputShares), s)).support at hq
    rw [PMF.mem_support_pure_iff] at hq; subst hq; exact hs
theorem mark_step (aim : Aim G) (x : Move G) (w : World G) (s : (later G g).σ) (hs : s.2 = true) :
    ∀ r ∈ (step Task.plan (mode' Task.plan (later G g) true aim G.maxRuns) x (w, s)).support, r.2.2.2 = true := by
  intro r hr
  rw [(parts G).1 _ _ _ w s (plain_mode' _ _ _ _), PMF.mem_support_bind_iff] at hr
  obtain ⟨A, -, hr⟩ := hr
  cases A with
  | said r' w0 =>
    simp only [MoveOutcome.rest] at hr
    rw [pmf_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact hs
  | late y f =>
    simp only [MoveOutcome.rest, later, PMF.map_comp] at hr
    have hr' : r ∈ (PMF.map ((fun r => (f r.1, w, r.2)) ∘ fun r => (r.1, r.2, s.2))
        (fixed g (State.answer realHooks y s.1))).support := hr
    rw [PMF.mem_support_map_iff] at hr'
    obtain ⟨q, -, rfl⟩ := hr'
    exact hs
  | pass w0 a κ f =>
    simp only [MoveOutcome.rest] at hr
    rcases hrid : a.transcript.sid with _ | I
    · simp only [hrid, Option.elim] at hr
      rw [pmf_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact hs
    · simp only [hrid, Option.elim] at hr
      rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨zz, hz, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨zw, zs, zb⟩ := zz
      have hzb : zb = true := by
        split_ifs at hz
        · rw [pmf_pure, PMF.mem_support_pure_iff] at hz
          exact (congrArg (fun p : World G × State G × Bool => p.2.2) hz).trans hs
        · rw [PMF.mem_support_map_iff] at hz
          obtain ⟨t, ht, e⟩ := hz
          have e1 := congrArg (fun p : World G × State G × Bool => p.2.2) e
          simp only at e1
          rw [← e1]
          exact first_mark aim _ a κ s hs t ht
      obtain ⟨q1, qs, qb⟩ := q
      have hq' : ((q1, qs, qb) : Response G × State G × Bool) ∈ ((fixed g (State.enter realHooks (zw.entryAt I a κ) zs)).map
          fun r => ((r.1, r.2, zb) : Response G × State G × Bool)).support := hq
      rw [PMF.mem_support_map_iff] at hq'
      obtain ⟨q', -, e⟩ := hq'
      have e1 := congrArg (fun p : Response G × State G × Bool => p.2.2) e
      simp only at e1
      show qb = true
      rw [← e1, hzb]
theorem take_inr {a : OnlineRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {P : PostCommit G (Option ReadyBatch)} (h : a.take tags apart r p = some (.inr P)) : ∃ k ∈ a.wait, ∃ l, P = k r l := by
  unfold Run.take at h
  rcases hw : a.wait with _ | k
  · simp [hw] at h
  · rcases hl : a.log.head? with _ | ⟨s, b⟩
    · simp [hw, hl] at h
    · simp [hw, hl] at h
      refine ⟨k, rfl, ?_⟩
      split_ifs at h
      all_goals first
        | exact (Sum.inl_ne_inr h).elim
        | (revert h
           generalize (Finset.min _ : WithTop (Party G)) = o
           rcases o with _ | j <;> intro h
           · exact ⟨_, (Sum.inr_injective h).symm⟩
           · exact (Sum.inl_ne_inr h).elim)
theorem answer_wave_quiet (s : State G) (c : ℕ) (ts : List ℕ) (msg : Bytes) {a : OnlineRun G} (e : s.runs[c]? = some a)
    (hk : ∀ pool, a.result ≠ some (some pool)) :
    ∀ q ∈ (fixed g (State.answer realHooks (.sign c ts msg) s)).support, q.2.tags = s.tags := by
  intro q hq
  rcases h : a.result with _ | _ | pool
  · simp only [State.answer, e, h] at hq; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hq; rfl
  · simp only [State.answer, e, h] at hq; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hq; rfl
  · exact absurd h (hk pool)
theorem reveal_sure (ok : G.Ok) (x : Move G) (z : Upst G) (hz : Upst.Inv g z) {m : ℕ} (hm : RevealsAt g x z m)
    (a : ℕ → Omega) : ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → r.2.Listed m := by
  intro r hr hrl
  have hl : z.2.2 = false := by
    cases h : z.2.2
    · rfl
    · have := mark_step (g := g) World.ideal0 x (z.plant a).1 (z.plant a).2 h r hr
      rw [hrl] at this; exact absurd this (by decide)
  obtain ⟨y, rfl⟩ := reveal_after hz hl hm
  obtain ⟨no, I, v, hp, hk, hmk, hnone, D, hD, hDr⟩ := revealed_rid hm
  have cl : z.Clauses g := hz.2.2.resolve_left (by simp [hl])
  obtain ⟨ds, hw⟩ := cl.well
  have nd := hz.1.passed.1
  obtain ⟨hm0, r0, hr0, hL0⟩ := hm
  have quiet_false (hq : ∀ q ∈ (fixed g (State.answer realHooks y z.2.1)).support, q.2.tags = z.2.1.tags) : False := by
    obtain ⟨q0, hq0, rfl⟩ := after_step_eq (g := g) World.ideal0 y z.1 z.2 r0 hr0
    have ht := hq q0 hq0
    obtain ⟨no', I', v', hp', hk', hmk', hft'⟩ := hL0
    exact hm0 ⟨no', I', v', hp', hk', hmk', by simpa [State.firstTag, ht] using hft'⟩
  cases y with
  | ora _ => simp [newDig] at hD
  | look => simp [newDig] at hD
  | fastSign _ _ _ _ => simp [newDig] at hD
  | fastNext _ _ _ => simp [newDig] at hD
  | peek _ _ => simp [newDig] at hD
  | sign c ts msg =>
    exfalso
    simp only [newDig, Option.map_eq_some_iff] at hD
    obtain ⟨b, hb, rfl⟩ := hD
    by_cases hk' : ∃ pool, b.result = some (some pool)
    · obtain ⟨pool, hpk⟩ := hk'
      obtain ⟨I', v', C, -, -, -, -, hf, hCt⟩ := run_crowd hw (List.mem_of_getElem? hb)
      obtain ⟨-, -, -, S, key, K, hCb, -⟩ := hf.kept pool hpk
      have h1 := rid_task hDr
      simp only at h1
      rw [h1, ← hCt, hCb] at hmk
      simp at hmk
    · exact quiet_false (answer_wave_quiet z.2.1 c ts msg hb fun pool h => hk' ⟨pool, h⟩)
  | next c rr p =>
    simp only [newDig, Option.map_eq_some_iff] at hD
    obtain ⟨b, hb, rfl⟩ := hD
    obtain ⟨I', v', C, hp', hrid', hlen, -, -, -⟩ := run_crowd hw (List.mem_of_getElem? hb)
    have hDrid : (⟨b.transcript.task, rr :: b.transcript.past⟩ : Transcript G).sid = b.transcript.sid := by
      obtain ⟨x0, l0, hxl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < b.transcript.past.length))
      simp only [Transcript.sid, hxl, List.getLast?_cons_cons]
    have hII : I' = I := by
      rw [hDrid, hrid' (make_of_matches (rid_task hDr ▸ hmk :))] at hDr; exact Option.some.inj hDr
    subst hII
    have hown : b.own.1 = no := idx_unique nd hp' hp
    have hpend : z.Pending no := fun I2 v2 e2 => by
      rw [hp, Option.some.injEq, Prod.mk.injEq] at e2
      rw [← e2.1]; exact hnone
    obtain ⟨-, -, hready⟩ := (wellLate G g z ok cl).ready no I' v hp hmk hpend b (List.mem_of_getElem? hb) hown
    rcases et : b.take z.2.1.tags (fun _ => False) rr p with _ | (x0 | P)
    · exact (quiet_false (answer_next_quiet z.2.1 c rr p fun b' hb' P h => by
        rw [hb, Option.mem_def, Option.some.injEq] at hb'; subst hb'; rw [et] at h; simp at h)).elim
    · exact (quiet_false (answer_next_quiet z.2.1 c rr p fun b' hb' P h => by
        rw [hb, Option.mem_def, Option.some.injEq] at hb'; subst hb'; rw [et] at h; simp at h)).elim
    · obtain ⟨k, hk2, l, rfl⟩ := take_inr et
      obtain ⟨f, k', hfly, hecho⟩ := hready k hk2 rr l
      rw [hfly] at et
      have hb' : (z.plant a).2.1.runs[c]? = some { b with own := (b.own.1, b.own.2 + z.shift a b.own.1 b.party) } := by
        rw [runs_plant, List.getElem?_map, hb]; rfl
      have et' : ({ b with own := (b.own.1, b.own.2 + z.shift a b.own.1 b.party) } : OnlineRun G).take
          (z.plant a).2.1.tags (fun _ => False) rr p = some (.inr (.send f k')) := et
      obtain ⟨q, hq, rfl⟩ := after_step_eq (g := g) World.ideal0 (.next c rr p) (z.plant a).1 (z.plant a).2 r hr
      obtain ⟨en, ht⟩ := answer_next_fly (z.plant a).2.1 c rr p hb' et' hecho q hq
      refine ⟨no, I', v + z.shift a no, ?_, ?_, hmk, ?_⟩
      · show (z.plant a).1.committed[no]? = _
        rw [passed_plant_get, hp]; rfl
      · show (z.plant a).keyNo no = m
        rw [keyNo_plant, hk]
      · have h0 : (z.plant a).2.1.firstTag I' = none := hnone
        show (q.2.firstTag I').isSome
        rw [firstTag_cons ht, h0]
        simp [hDr]
end Key
end MoulinHelped

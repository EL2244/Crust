import Graupel.Resets.Proof.MirrorLink
/-! # Graupel under copies: the steps before signing -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_bind go_map eval_forEach eval_mapM hashes hashes_bind hashed_first hashed_later hashed_map hashed_hash hashed_mapM put_self put_ne)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m : Memory E} {p : Process E} {q : Thin E} {r : ℕ}

theorem Starts.reveal {t z tid o c L} (S : G.Starts s m p q r (.coinCommitments L)) (e : q.state.run r = .coinCommitted t z tid o c) :
    G.Matches s m p q r (.coinCommitments L) := by
  have f : (G.fillAt q.start q.state).run r = .coinCommitted t z tid (G.opC q.start) c := by rw [fill_run, e]; rfl
  obtain ⟨rfl, rfl, rfl, no, slot⟩ := S.link.coin _ _ _ _ _ _ e
  by_cases ok : On (· ∈ q.start.task.signers) L ∧ L q.start.party = some c
  swap
  · refine S.stop ?_ ?_ S.low (.refl _)
    · simp only [thin, e]; rw [if_neg ok]; rfl
    · simp only [real, step, f]; exact congrArg _ (if_neg ok)
  have re : G.real q r (.coinCommitments L) = (.coinOpener (G.opC q.start), G.fillAt q.start
      (q.state.put r (.coinOpened q.start.task q.start.string (G.P.tid q.start.task) (G.opC q.start) L))) := by
    rw [fill_put]; simp only [real, step, f]; exact congrArg _ (if_pos ok)
  obtain ⟨low, g⟩ := S.ask S.low (c := .reveal q.start L) ⟨_, S.mem, S.start, _, S.event re nofun, rfl, _, rfl⟩
  obtain ⟨a, kept⟩ := S.low.reply_reveal slot ok low.calm
  refine S.ends (b := q.batch) (v := q.view) ?_ re nofun low g (fun _ n => ⟨put_ne _ _ n, rfl⟩) ?_ (fun _ _ u => .inl ⟨u, rfl⟩)
    (.inl ⟨rfl, fun _ => by rw [e]; trivial⟩)
  · simp only [thin, e]; rw [if_pos ok, go_map]; erw [go_wide, a]; rfl
  · rw [Falls.Mirror.put_self]; exact ⟨rfl, rfl, rfl, kept⟩
theorem Starts.bodies {rid x} (S : G.Starts s m p q r (.bodies x)) (e : q.state.run r = .bound rid) : G.Matches s m p q r (.bodies x) := by
  have f : (G.fillAt q.start q.state).run r = .bound rid := by rw [fill_run, e]; rfl
  by_cases b : ∃ t kept, q.state.batch rid = some (.committed t kept)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e]; split
      · rename_i u; exact (b ⟨_, _, u⟩).elim
      · rfl
    · simp only [step, f, fill_batch]
      rcases u : q.state.batch rid with _ | _ | _ | _
      exacts [rfl, (b ⟨_, _, u⟩).elim, rfl, rfl]
  obtain ⟨t, kept, b⟩ := b
  have has : q.state.batch rid ≠ none := by rw [b]; nofun
  have fb : (G.fillAt q.start q.state).batch rid = some (G.fillBatch q.start.party rid (.committed t kept)) := by rw [fill_batch, b]; rfl
  have test (a) : (((kept a).map fun k => (G.kept q.start.party k.1.string rid t.signers a k.1.block, k.2)).elim ((x a).1 = 0)
      fun v => (x a).2 q.start.party = some v.2) = (kept a).elim ((x a).1 = 0) fun v => (x a).2 q.start.party = some v.2 := by
    cases kept a <;> rfl
  by_cases ok : ∀ a, On (fun k => k ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 q.start.party = some v.2
  swap
  · refine S.drop has ?_ ?_ S.low (.refl _)
    · simp only [thin, e, b]; rw [if_neg ok]; rfl
    · simp only [real, step, f, fb, fillBatch]
      exact congrArg _ (if_neg fun u => ok fun a => ⟨(u a).1, test a ▸ (u a).2⟩)
  have code : step (G.fillAt q.start q.state) r (.bodies x) = (fun view => (.done, ((G.fillAt q.start q.state).put r .idle).store rid
      (.ready t view x fun a => ((kept a).map fun k => (G.kept q.start.party k.1.string rid t.signers a k.1.block, k.2)).map (·.1)))) <$>
      hash (.bodies rid x) := by
    simp only [step, f, fb, fillBatch]
    exact if_pos fun a => ⟨(ok a).1, (test a).symm ▸ (ok a).2⟩
  obtain ⟨B, u, bd, e1, e2, e3⟩ := S.link.committed _ _ _ b
  have listed := S.hashed (code ▸ hashed_map _ (hashed_hash _))
  refine S.ends (out := .done) (st := (q.state.put r .idle).store rid (.ready t (G.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)))
    (b := q.batch) (v := q.view) ?_ ?_ nofun S.low (.refl _) (fun _ n => ⟨put_ne _ _ n, rfl⟩) (fits_idle (put_self q.state ..))
    (fun d Y w => ?_) (.inr ⟨not_early (put_self q.state ..), .inr ⟨rid, has⟩⟩)
  · simp only [thin, e, b]; rw [if_pos ok]; rfl
  · rw [real, code, fill_store, fill_put, eval_map]
    simp only [fillBatch, Option.map_map]; rfl
  · rcases Wide.upd_cases w with ⟨rfl, rfl⟩ | ⟨-, w⟩
    swap; · exact .inl ⟨w, rfl⟩
    refine .inr ⟨B, u, bd, e1, e2, rfl, listed, fun a k v => ?_⟩
    obtain ⟨k', v', rfl⟩ := Option.map_eq_some_iff.1 v
    obtain ⟨has', f', fx, rfl⟩ := e3 a k' v'
    have own := (ok a).2
    rw [v'] at own
    exact ⟨f', fx, rfl, fun k => ((ok a).1 k).trans (and_iff_left has'), own⟩

/-- The rest of the real step, once the batch B is known. -/
def commits (G : Scene E) (j : Party) (st : State E) (r : ℕ) (z : Seed) (B : Fixed E) : Code E (Output × State E) :=
  if (∀ b ∈ B.blocks, E.passes b) ∧ st.batch (B.rid G.P) = none then do
    let v ← forEach (fun a => B.blocks[a.val / 7]?) (commitW (G.sec j) B.t.signers z (B.rid G.P))
    pure (.commitments (B.rid G.P) fun a => (v a).map (·.2),
      (st.put r (.bound (B.rid G.P))).store (B.rid G.P) (.committed B.t fun a => (v a).map fun v => (v.1, v.2.1)))
  else pure (.dropped, st.put r .idle)
section
variable {j : Party} {st : State E} {t z own L o} (sec : st.secrets = G.sec j) (e : st.run r = .coinOpened t z (G.P.tid t) own L)
  (ok : On (· ∈ t.signers) o ∧ o j = some own)
include sec e ok
theorem toss_asked {k} (u : k ∈ t.signers) :
    .oracle (.coinCommit (G.P.tid t) k ((o k).getD 0)) ∈ Hop.asked (G.code j) (step st r (.coinOpeners o)) := by
  simp only [step, e, sec]
  erw [if_neg (not_not.2 ok)]
  rw [asked_bind, openAll, asked_map]
  exact List.mem_append_right _ (asked_each k (by rw [if_pos u, asked_map]; exact List.mem_singleton_self _))
theorem real_toss (full : On (· ∈ t.signers) L) :
    eval (G.code j) (step st r (.coinOpeners o)) = (G.tossed t L o).elim (.dropped, st.put r .idle)
      (fun B => eval (G.code j) (G.commits j st r z B)) ∧
    ∀ B ∈ G.tossed t L o, .batch (G.P.tid B.t) B.L B.coin ∈ hashes (G.code j) (step st r (.coinOpeners o)) ∧
      (∀ b ∈ B.blocks, .block b ∈ hashes (G.code j) (step st r (.coinOpeners o))) ∧
      .blocks (G.F.hash (.batch (G.P.tid B.t) B.L B.coin)) (B.blocks.map fun b => G.F.hash (.block b)) ∈
        hashes (G.code j) (step st r (.coinOpeners o)) := by
  have op := G.eval_openAll j t.signers (.coin (G.P.tid t)) Prod.fst (commit := fun j o => oracle (.coinCommit (G.P.tid t) j o))
    (fun _ _ => rfl) (fun k u => (full k).2 u) o
  simp only [step, e, sec]
  erw [if_neg (not_not.2 ok)]
  rw [eval_bind, hashes_bind, op]
  unfold tossed
  dsimp only
  split_ifs with all
  swap; · exact ⟨rfl, nofun⟩
  have pieces : (t.signers.sort.map fun j => (if j ∈ t.signers then some ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0)
      ((o j).getD 0)).getD 0).1 else none).getD 0) = t.signers.sort.map fun j =>
      ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0) ((o j).getD 0)).getD 0).1 :=
    List.map_congr_left fun j u => by rw [if_pos ((mem_sort _).1 u)]; rfl
  dsimp only
  rw [pieces]
  generalize (t.signers.sort.map fun j => ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0) ((o j).getD 0)).getD 0).1) = l
  have coin : eval (G.code j) (oracle (.coin (G.P.tid t) L l)) = G.D.g (.coin (G.P.tid t, L, l)) := rfl
  refine ⟨?_, ?_⟩
  · simp only [eval_bind, coin, eval_streams, eval_mapM, eval_hash, Option.elim_some]; rfl
  · rintro _ ⟨⟩
    refine ⟨List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _)))),
      fun b u => List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_mapM ?_ (hashed_hash _)))))),
      List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ ?_)))))⟩
    · rw [coin, eval_streams]; exact u
    · rw [coin, eval_streams, eval_mapM]; exact hashed_hash _
end
theorem Starts.toss {t z tid own L o} (S : G.Starts s m p q r (.coinOpeners o)) (e : q.state.run r = .coinOpened t z tid own L) :
    G.Matches s m p q r (.coinOpeners o) := by
  obtain ⟨rfl, rfl, rfl, kept⟩ := S.link.listed _ _ _ _ _ _ e
  have f : (G.fillAt q.start q.state).run r = .coinOpened q.start.task q.start.string (G.P.tid q.start.task) own L := by
    rw [fill_run, e]; rfl
  by_cases ok : On (· ∈ q.start.task.signers) o ∧ o q.start.party = some own
  swap
  · refine S.stop ?_ ?_ S.low (.refl _)
    · simp only [thin, e]; rw [if_pos ok]; rfl
    · simp only [real, step, f]; exact congrArg _ (if_pos ok)
  obtain ⟨y, ky⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨re, hashed⟩ := real_toss (G := G) (st := G.fillAt q.start q.state) rfl f ok (S.low.good.slots.kept ky).1
  have shape (B) (u : B ∈ G.tossed q.start.task L o) : B.t = q.start.task := by
    unfold tossed at u; dsimp only at u; split_ifs at u <;> cases u; rfl
  obtain ⟨low, g⟩ := S.ask S.low (c := .toss q.start L o) fun B u => ⟨⟨(shape B u).symm ▸ S.task, S.hashed (hashed B u).1,
    fun b v => S.hashed ((hashed B u).2.1 b v), S.hashed (hashed B u).2.2⟩,
    fun k v => (S.noted _ (toss_asked (G := G) (st := G.fillAt q.start q.state) rfl f ok v)).2 List.mem_cons_self⟩
  obtain ⟨a, bound⟩ := reply_toss kept low.calm
  generalize hu : G.ask (.toss q.start L o) m = u at a bound low g
  obtain ⟨_, m₁⟩ := u
  obtain rfl := a
  cases c : G.tossed q.start.task L o with
  | none =>
    rw [c] at re hu
    refine S.stop ?_ re low g
    simp only [thin, e]; rw [if_neg (not_not.2 ok), go_bind]; erw [go_wide, hu]; rfl
  | some B =>
    have bt := shape B c
    rw [c] at re hu
    have early : Early (q.state.run r) := by rw [e]; trivial
    have empty := (S.link.early r early).2
    by_cases pass : ∀ b ∈ B.blocks, E.passes b
    swap
    · have no (v : Prop) : ¬ ((∀ b ∈ B.blocks, E.passes b) ∧ v) := fun u => pass u.1
      refine S.stop ?_ (re.trans ?_) low g
      · simp only [thin, e]; rw [if_neg (not_not.2 ok), go_bind]; erw [go_wide, hu]; dsimp only; rw [if_neg (no _)]; rfl
      · rw [Option.elim_some, commits, if_neg (no _)]; rfl
    obtain ⟨n, bd⟩ := bound B c pass
    obtain ⟨m₂, r1, r2, r3, r4⟩ := go_along (L := fun a => B.blocks[a.val / 7]?)
      (f := fun a b => Option.map (b, ·) <$> wide (.fix q.start.party B a))
      (fun a b => some (b, G.fixes ⟨q.start.party, q.start.string, B, a, b⟩)) low
      (fun a b t => t.fixed (q.start.party, B, a) = some (b, G.fixes ⟨q.start.party, q.start.string, B, a, b⟩))
      (fun _ _ _ _ w u => w.fixed _ _ u) fun a b t u l w => by
        obtain ⟨c1, c2⟩ := l.reply_fix (w.bound _ _ bd) u
        obtain ⟨c3, c4⟩ := S.ask l (c := .fix q.start.party B a) trivial
        rw [go_map]
        exact ⟨congrArg (Option.map (b, ·)) c1, c3, c4, c2⟩
    let v (a : Attempt) := (B.blocks[a.val / 7]?).bind fun b => some (b, G.fixes ⟨q.start.party, q.start.string, B, a, b⟩)
    have now : ((q.state.put r (.bound (B.rid G.P))).store (B.rid G.P) (.committed q.start.task fun a => (v a).map fun v =>
      (⟨q.start.string, v.1, 0, 0⟩, v.2.1))).run r = .bound (B.rid G.P) := put_self ..
    refine S.ends (out := .commitments (B.rid G.P) fun a => (v a).map (·.2)) (st := (q.state.put r (.bound (B.rid G.P))).store (B.rid G.P)
      (.committed q.start.task fun a => (v a).map fun v => (⟨q.start.string, v.1, 0, 0⟩, v.2.1))) (b := some B) (v := q.view) ?_ (re.trans ?_) nofun r2
      (g.trans r3) (fun _ n => ⟨put_ne _ _ n, rfl⟩) (by rw [now]; trivial) (fun d Y w => .inr ?_) (.inr ⟨by rw [now]; exact id, .inl early⟩)
    · simp only [thin, e]; rw [if_neg (not_not.2 ok), go_bind]; erw [go_wide, hu]; dsimp only
      rw [if_pos ⟨pass, empty _⟩, go_map]; erw [r1]
    · rw [Option.elim_some, commits, if_pos ⟨pass, by rw [fill_batch, empty]; rfl⟩, fill_store, fill_put, eval_bind, eval_forEach]
      simp only [G.eval_commitW _ (low.good.signer bd).1]
      simp only [eval_pure, fillBatch, Option.map_map, bt, v]
      refine congrArg₂ Prod.mk (congrArg (Output.commitments _) (funext fun a => ?_))
        (congrArg (fun k => State.store _ _ (.committed _ k)) (funext fun a => ?_))
      all_goals cases B.blocks[a.val / 7]? <;> rfl
    · rcases Wide.upd_cases w with ⟨rfl, rfl⟩ | ⟨-, w⟩
      swap; · exact nomatch (empty d).symm.trans w
      refine ⟨B, rfl, ⟨bt, n, r3.bound _ _ bd⟩, rfl, bt.symm, fun a k u => ?_⟩
      obtain ⟨v', u', rfl⟩ := Option.map_eq_some_iff.1 u
      obtain ⟨b, c1, c2⟩ := Option.bind_eq_some_iff.1 u'
      cases c2
      have len := (List.getElem?_eq_some_iff.1 c1).1
      rw [(low.good.slots.toss (low.good.slots.bound bd).1 rfl).2.2, bt] at len
      exact ⟨by unfold Task.Has; dsimp only at len; omega, _, r4 a b c1, rfl⟩
end Graupel.Resets.Mirror.Scene
namespace Graupel.Resets.Mirror
set_option maxHeartbeats 1600000 in
theorem batch_steps : Stepped fun r x => ¬ Signing r x := Scene.stepped fun E G s m p q r x S n => by
  have f := Scene.fill_run (G := G) q.start q.state r
  cases e : q.state.run r <;> cases x <;> rw [e] at n f <;> first
    | exact (n trivial).elim
    | exact False.elim S.takes
    | exact S.reveal e
    | exact S.toss e
    | exact S.bodies e
    | exact S.refuse (by simp only [thin, e]) (by simp only [step, f, Scene.fillRun])
end Graupel.Resets.Mirror

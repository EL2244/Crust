import MoulinHelped.Proof.Blame.LateBase
import MoulinHelped.Proof.CallPlan
import MoulinHelped.Proof.Invariants.Mate
import MoulinHelped.Proof.LinkCoreEarly
import MoulinHelped.Proof.Packed.CallPlan
import MoulinHelped.Proof.Packed.UpAfter
import MoulinHelped.Proof.Simulation.Moves
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Common.Hop (eval fixed_eval)
variable {G : Setup} {g : Fix'} {s : State G} {z z' : GameState G} {j : Party G} {t : Task G} {o : OutputShares} {e : ℕ} {y : Response G}

def Lies (j : Party G) (t : Task G) (o : OutputShares) (e : ℕ) (b : Option ReadyBatch) (s : State G) : Prop :=
  ∃ a, s.runs[e]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.own.2 = o ∧ (a.result = none ∨ a.result = b.map some)
def Sat (j : Party G) (t : Task G) (o : OutputShares) (e : ℕ) (p : PostCommit G (Option ReadyBatch)) (x : Response G) (s : State G) : Prop :=
  ∃ a, s.runs[e]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.own.2 = PostCommit.points (fun _ => o) a.transcript j p ∧ match p with
  | .send f k => x = .sent (f.body o) ∧ a.log.head? = some (f, f.body o) ∧ a.wait = some k ∧ a.result = none
  | .done b => x = (if b.isSome ∧ j ∉ t.signers then .sent { sum := PostCommit.points (fun _ => o) a.transcript j (.done b) .part } else .quiet) ∧
      a.result = b.map some
  | _ => x = .quiet ∧ a.result = none
theorem settle_sat {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) (ha : s.runs[e]? = some a) (kept : a.result = none) :
    let r := eval (oras g) (State.settle realHooks e p s)
    Sat a.party a.transcript.task a.own.2 e (p.run (oras g)) r.1 r.2 ∧ r.2.runs.length = s.runs.length := by
  obtain ⟨-, b, h1, h2, h3, h4, h5⟩ := settle_spec (g := oras g) (m := { online := [e] }) (o := fun _ => a.own.2) p ha kept rfl
    (List.mem_singleton_self _)
  refine ⟨⟨b, h1, h2, by rw [h3], by rw [h4, h3], ?_⟩, (settle_frame e p s).2.1⟩
  revert h5
  rw [h3]
  cases p.run (oras g) <;> intro h5
  exacts [h5, h5, ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1⟩, h5]

theorem next_moves {a : OnlineRun G} {r p} (ha : z.2.runs[e]? = some a) (kept : a.result = none) (h : Keep.Moves g (.next e r p) z y z') :
    z'.2.runs.length = z.2.runs.length ∧ (∀ q, a.heard r p = some (.inr q) → Sat a.party a.transcript.task a.own.2 e (q.run (oras g)) y z'.2) ∧
    ∀ x, a.heard r p = some (.inl x) → y = x ∧ Lies a.party a.transcript.task a.own.2 e none z'.2 := by
  obtain ⟨w, s⟩ := z
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  unfold Keep.Moves at h
  simp only [StepCall.answer, show s.runs[e]? = some a from ha] at h
  rcases hq : a.heard r p with _ | x | q <;> rw [hq] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
    exact ⟨rfl, nofun, nofun⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
    exact ⟨List.length_set, nofun, fun _ u => ⟨by cases u; rfl, _, List.getElem?_set_self lt, rfl, rfl, rfl, .inl kept⟩⟩
  · dsimp only [Sum.elim] at h
    rw [fixed_eval _ (noDraw_map _ (noDraw_settle ..)), eval_map] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
    have := settle_sat (g := g) (a := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) (s := { s with
      runs := s.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }) q (List.getElem?_set_self lt) kept
    exact ⟨this.2.trans List.length_set, fun _ u => by cases u; exact this.1, nofun⟩
theorem pass_moves {a : PrepRun G} {r p d v S key K} (ha : z.1.runs[e]? = some a) (ht : a.transcript.task = .batch S key K)
    (long : 7 ≤ a.transcript.past.length) (h : Keep.Moves g (.reply e r p d v) z y z') :
    (∀ κ, a.heard r p = some (.inr (.done κ)) → z'.2.runs.length = z.2.runs.length + 1 ∧ ∃ o, Sat a.party a.transcript.task.afterCommit o z.2.runs.length
      (PartySteps.run (oras g) (some <$> openMaskedKey a.transcript.task.afterCommit a.party key (a.transcript.reply (wordAt a.transcript.task)).word κ.revealed)) y z'.2) ∧
    ∀ x, a.heard r p = some (.inl x) → y = x := by
  obtain ⟨w, s⟩ := z
  unfold Keep.Moves at h
  simp only [StepCall.answer, show w.runs[e]? = some a from ha] at h
  refine ⟨fun κ hq => ?_, fun x hq => ?_⟩ <;> rw [hq] at h
  swap
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)).1
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 ((Transcript.rid_isSome (d := ⟨a.transcript.task, r :: a.transcript.past⟩)).2 nofun)
  simp only [World.settle] at h
  rw [Core.pass_run _ _ _ _ hI] at h
  generalize hx : Core.entryOf _ I _ κ = x at h
  have x1 : x.party = a.party := by rw [← hx]; rfl
  have x2 : x.transcript = Transcript.afterCommit ⟨a.transcript.task, r :: a.transcript.past⟩ := by rw [← hx]; rfl
  have x3 : x.revealed = κ.revealed := by rw [← hx]; rfl
  have x4 : x.transcript.task = a.transcript.task.afterCommit := by rw [x2, Transcript.after_t]
  have word : x.transcript.reply 4 = a.transcript.reply (wordAt a.transcript.task) := by
    have old (n : ℕ) (h : n ≤ 7) : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).reply n = a.transcript.reply n := by
      rw [Transcript.reply, Transcript.reply, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse]; omega)]
    rw [x2, wordAt]; split_ifs with k0
    · rw [Transcript.after_plain (d := ⟨a.transcript.task, r :: a.transcript.past⟩) k0, old 4 (by omega)]
    · rw [← old 7 le_rfl]
      simp only [Transcript.afterCommit, k0, if_false, Transcript.reply, List.reverse_reverse]
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_take, min_eq_left (by simp; omega)]; rfl
  obtain ⟨K', hK, -⟩ := Task.after_batch ht
  have en : State.enter { realHooks with wideMask := fun _ => pure v } x s = State.settle realHooks s.runs.length
      (some <$> openMaskedKey a.transcript.task.afterCommit a.party key (a.transcript.reply (wordAt a.transcript.task)).word κ.revealed)
      (s.add ⟨a.party, x.transcript, (x.runNo, Function.update x.out .key (cut (2944, 1280) ((s.share a.transcript.task.afterCommit a.party).getD 0))), [], none, none⟩) := by
    rw [← word, ← x1, ← x3, ← x4]
    have : x.transcript.task = .batch a.transcript.task.holders key K' := x4.trans hK
    simp only [State.enter, this]
    rfl
  rw [en, fixed_eval _ (noDraw_map _ (noDraw_bind (noDraw_settle ..) fun _ => noDraw_pure _)),
    eval_map, eval_bind] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
  have := settle_sat (g := g) (some <$> openMaskedKey a.transcript.task.afterCommit a.party key (a.transcript.reply (wordAt a.transcript.task)).word κ.revealed) (add_get s
    ⟨a.party, x.transcript, (x.runNo, Function.update x.out .key (cut (2944, 1280) ((s.share a.transcript.task.afterCommit a.party).getD 0))), [], none, none⟩) rfl
  rw [x4] at this
  exact ⟨this.2.trans (by simp [State.add]), _, this.1⟩
theorem wave_moves {pool ts msg b} (ha : Lies j t o e (some pool) z.2) (h : Keep.Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') :
    Lies j t o e (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) z'.2 ∧
      Sat j t o z.2.runs.length (PartySteps.run (oras g) ((fun _ => none) <$> signing t j pool ts msg)) (.sent b) z'.2 := by
  obtain ⟨w, s⟩ := z
  obtain ⟨a, ha, rfl, rfl, rfl, kept⟩ := ha
  have e1 : (StepCall.move (.online (.sign e ts msg))).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.sign e ts msg) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  unfold Keep.Moves at h
  rw [e1, fixed_eval _ (noDraw_map _ (noDraw_answer ..)), eval_map, answer_wave, show s.runs[e]? = some a from ha] at h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
  dsimp only at h1 ⊢
  rcases kept with kept | kept <;> rw [kept] at h1 ⊢ <;> dsimp only [Option.map] at h1 ⊢
  · cases h1
  split_ifs at h1 ⊢
  swap
  · cases h1
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have fs := settle_frame (g := oras g) s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (s.waved e a pool ts msg)
  refine ⟨⟨a.left pool ts, (fs.2.2 _ lt.ne).trans ?_, rfl, rfl, rfl, .inr rfl⟩, ?_⟩
  · exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  · rw [h1]; exact (settle_sat (a := a.wave ts msg) _ (waved_get ..) rfl).1
theorem wave_ne {pool ts msg b} (ha : Lies j t o e (some pool) z.2) (h : Keep.Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') :
    ts ≠ [] := by
  obtain ⟨w, s⟩ := z
  obtain ⟨a, ha, rfl, rfl, rfl, kept⟩ := ha
  have e1 : (StepCall.move (.online (.sign e ts msg))).answer (w, s) = (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.sign e ts msg) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  unfold Keep.Moves at h
  rw [e1, fixed_eval _ (noDraw_map _ (noDraw_answer ..)), eval_map, answer_wave, show s.runs[e]? = some a from ha] at h
  obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
  dsimp only at h1
  rcases kept with kept | kept <;> rw [kept] at h1 <;> dsimp only [Option.map] at h1
  · cases h1
  split_ifs at h1 with c
  exacts [c.1, nomatch h1]
end MoulinHelped.ByteBlame.Road

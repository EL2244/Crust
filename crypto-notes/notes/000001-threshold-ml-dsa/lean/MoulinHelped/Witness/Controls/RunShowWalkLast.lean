import MoulinHelped.Witness.Controls.GamePass
import MoulinHelped.Witness.Controls.RunShowPass
import MoulinHelped.Witness.Controls.RunShowWalkDet
import MoulinHelped.Witness.Controls.RunShowWalkSteps
open Common.Hop MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem stepC_stop_shows (mem : Member) (lock : Bool) (ρ : Task G3 → Plan) (μ : Mode G3 (Laws (U1 G3))) (w : World G3)
    (σ : (U1 G3).σ) {c : ℕ} {a : PrepRun G3} (ha : w.runs[c]? = some a) (hw : a.wait.isSome) (ht : a.transcript.task.attempts ≠ 0)
    (hp : a.transcript.past ≠ []) (hl : lock → ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) :
    stepC mem lock ρ μ (.abort c) (w, σ) =
      PMF.pure (.disclosed (w.own a).streams a.own.2, { w with runs := w.runs.set c { a with wait := none } }, σ) := by
  simp only [stepC]
  rw [stop_shows mem lock ρ μ ha hw ht hp hl]
  exact PMF.pure_map _ _

def endRounds : Prog (Move G3) Move.Reply Moulin.Fp :=
  .ask (.abort 0) fun z0 => .ask (.abort 2) fun z2 => .ret (guess (hubKeys z0) (hubKeys z2))

theorem val_endRounds (mem : Member) (lock : Bool) (ρ : Task G3 → Plan) (μ : Mode G3 (Laws (U1 G3))) (w : World G3)
    (σ : (U1 G3).σ) {a0 a2 : PrepRun G3} (h0 : w.runs[0]? = some a0) (h2 : w.runs[2]? = some a2)
    (hw0 : a0.wait.isSome) (ht0 : a0.transcript.task.attempts ≠ 0) (hp0 : a0.transcript.past ≠ [])
    (hl0 : lock → ∀ y ∈ a0.log.head?, ¬ y.1.step matches .commit)
    (hw2 : a2.wait.isSome) (ht2 : a2.transcript.task.attempts ≠ 0) (hp2 : a2.transcript.past ≠ [])
    (hl2 : lock → ∀ y ∈ a2.log.head?, ¬ y.1.step matches .commit) :
    Hop.val (stepC mem lock ρ μ) (fun g z => pay1 G3 g z.2) endRounds (w, σ) =
      pay1 G3 (guess (w.own a0).streams (w.own a2).streams) σ := by
  have h2' : ({ w with runs := w.runs.set 0 { a0 with wait := none } } : World G3).runs[2]? = some a2 := by
    simp only [List.getElem?_set_ne (show (0 : ℕ) ≠ 2 by decide), h2]
  unfold endRounds
  rw [val_ask, stepC_stop_shows mem lock ρ μ w σ h0 hw0 ht0 hp0 hl0, avg_pmf_pure]
  dsimp only
  rw [val_ask, stepC_stop_shows mem lock ρ μ _ σ h2' hw2 ht2 hp2 hl2, avg_pmf_pure]
  dsimp only
  rw [val_ret]
  rfl

theorem copy_pass_eq (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3)
    (I : SessionId G3) (hr : a.transcript.sid = some I) (hp : w.committed.lookup I = none) (hn : a.transcript.task.receivers = ∅) :
    World.commit w (copyMode T δ) a κ s1 = PMF.pure (α := (Response G3 × World G3) × (U1 G3).σ)
      ((Response.quiet, { w with committed := w.committed ++ [(I, 0)] }),
      ((some ((κ.out a.party (w.own a) .pad 0).1 + (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online 0).1), false) :
        (U1 G3).σ)) := by
  rw [pass_eq (h := hr)]
  simp only [World.firstAt, hp, Option.isSome_none, Bool.false_eq_true, if_false]
  have hf : (copyMode T δ).firstCommit w a κ = pure 0 := by
    simp only [copyMode, fixedMode, fixDith, Mode.fixT, mode', Bool.false_eq_true, false_and, if_false,
      Nat.not_lt_zero, and_false, exists_false]
  rw [hf]
  simp only [Functor.map, StateT.map, bind, StateT.bind]
  show PMF.bind (PMF.bind (PMF.pure (0, s1)) _) _ = _
  rw [PMF.pure_bind]
  show PMF.bind (PMF.pure _) _ = _
  rw [PMF.pure_bind]
  have he : ∀ e : Entry G3, e.transcript.task.receivers = ∅ → (U1 G3).enter e s1 =
      PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, (some (e.out .pad 0).1, false)) := by
    intro e h; simp [U1, s1, h]
  show PMF.bind ((U1 G3).enter _ s1) _ = _
  rw [he _ (by simp [World.entryAt, Transcript.after_t, Task.after_new, hn]), PMF.pure_bind]
  show PMF.pure _ = PMF.pure _
  congr 3
  simp [World.entryAt, lookup_snoc _ _ _ hp, World.own]
  rfl

theorem copy_last_round (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (k n : ℕ)
    (b : Party G3 → Message G3) (w : World G3) (a0 a1 a2 : PrepRun G3) (κ : PrepResult G3) (I : SessionId G3)
    (h0 : w.runs[0]? = some a0) (h1 : w.runs[1]? = some a1) (h2 : w.runs[2]? = some a2)
    (hs0 : a0.party = s0) (hs1 : a1.party = s1') (hs2 : a2.party = s2) (ht1 : a1.transcript.task = t3)
    (hk : a1.take w.tags (fun j => a1.transcript.past.length = 2 ∧ w.KeysDiffer a1 j) (walkReply n b) (walkPriv n b s1') =
      some (.inr (.done κ)))
    (hn : a1.transcript.past.length ≠ 0)
    (hD : a1.transcript.past.length = 1 ∧ a1.party ∈ a1.transcript.task.rounders ∧ a1.transcript.task.attempts ≠ 0 → ¬ DrewSeat a1.party w)
    (hrid1 : (⟨a1.transcript.task, walkReply n b :: a1.transcript.past⟩ : Transcript G3).sid = some I)
    (hrid0 : a0.transcript.sid = some I) (hrid2 : a2.transcript.sid = some I)
    (htab : w.tables.lookup I = some T) (hpassed : w.committed = [])
    (hnamed0 : a0.own.1.named = fun _ => none) (hnamed1 : a1.own.1.named = fun _ => none)
    (hnamed2 : a2.own.1.named = fun _ => none)
    (hκ : ∀ o, (κ.out s1' o .pad 0).1 = 0)
    (hw0 : a0.wait.isSome) (ht0 : a0.transcript.task.attempts ≠ 0) (hp0 : a0.transcript.past ≠ [])
    (hl0 : lock → ∀ y ∈ a0.log.head?, ¬ y.1.step matches .commit)
    (hw2 : a2.wait.isSome) (ht2 : a2.transcript.task.attempts ≠ 0) (hp2 : a2.transcript.past ≠ [])
    (hl2 : lock → ∀ y ∈ a2.log.head?, ¬ y.1.step matches .commit) :
    Hop.val (stepC mem lock Task.plan (copyMode T δ)) (fun g z => pay1 G3 g z.2) (walkRounds (k + 1) n b) (w, s1) = 1 := by
  have hT : ∀ I', (⟨a1.transcript.task, walkReply n b :: a1.transcript.past⟩ : Transcript G3).sid = some I' →
      (w.tables.lookup I').isSome = false → w.tables.length = 0 := by
    intro I' h' hl
    rw [hrid1] at h'; cases h'; rw [htab] at hl; cases hl
  rw [walkRounds]
  rw [val_ask, walk_reply_eq mem lock Task.plan (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ w s1 1
    (walkReply n b) (walkPriv n b s1') a1 h1 hk (fun h => absurd h hn) hT hD]
  have hnoted : w.noted ⟨a1.transcript.task, walkReply n b :: a1.transcript.past⟩ T = w := by
    unfold World.noted; rw [hrid1]; simp [htab]
  rw [hnoted, settle_done]
  have hb1 : (Witness.heard a1 (walkReply n b) (walkPriv n b s1') (walkDith δ a1)).own.1.named = fun _ => none := by
    simp only [Witness.heard, if_neg hn, hnamed1]
  simp only [StateT.run]
  rw [copy_pass_eq T δ _ _ κ I hrid1 (by simp [hpassed]) (by show a1.transcript.task.receivers = ∅; rw [ht1]; rfl)]
  rw [PMF.pure_map, avg_pmf_pure]
  dsimp only
  show Hop.val _ _ endRounds _ = 1
  refine (val_endRounds mem lock Task.plan (copyMode T δ) _ _ (a0 := a0) (a2 := a2)
    (by simp [List.getElem?_set_ne (show (1 : ℕ) ≠ 0 by decide), h0])
    (by simp [List.getElem?_set_ne (show (1 : ℕ) ≠ 2 by decide), h2]) hw0 ht0 hp0 hl0 hw2 ht2 hp2 hl2).trans ?_
  have hb1r : (Witness.heard a1 (walkReply n b) (walkPriv n b s1') (walkDith δ a1)).transcript.sid = some I := hrid1
  have hb1s : (Witness.heard a1 (walkReply n b) (walkPriv n b s1') (walkDith δ a1)).party = s1' := hs1
  have hb1o : (Witness.heard a1 (walkReply n b) (walkPriv n b s1') (walkDith δ a1)).transcript.task.padSet s1' = univ := by
    show a1.transcript.task.padSet s1' = univ; rw [ht1]; simp [Task.padSet, Task.receivers]; rfl
  simp only [pay1]
  split_ifs with hc
  · rfl
  · exfalso
    apply hc
    refine ⟨trivial, ?_⟩
    congr 1
    simp only [World.own, hrid0, hrid2, hb1r, hb1s, hb1o, hnamed0, hnamed2, hb1, htab, hs0, hs2, Option.bind_some,
      Option.getD_some, Option.getD_none, show G3.corrupt = ∅ from rfl, Finset.notMem_empty, if_false, hκ, zero_add]
    exact pad_guess T
end MoulinHelped.Ablation.Game

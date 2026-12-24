import MoulinMajority.Proof.KeyConsistency.AboveKeepsEarly
import MoulinMajority.Proof.KeyConsistency.AbovePass
open Common.Hop
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles) (aim : Aim G)
namespace Key
def tabLaw (w : World G) (d : Transcript G) : PMF (List (SessionId G × Table G)) := match d.sid with
  | some I => if (w.tables.lookup I).isSome then PMF.pure w.tables else (unif (Table G)).map fun T => (I, T) :: w.tables
  | none => PMF.pure w.tables
namespace KP

theorem rl_bind {β γ : Type} (P : Laws (later G g) β) (f : β → Laws (later G g) γ) (s : (later G g).σ) :
    StateT.run (P >>= f) s = (StateT.run P s).bind fun y => StateT.run (f y.1) y.2 := rfl
theorem rl_pure {β : Type} (x : β) (s : (later G g).σ) : StateT.run (pure x : Laws (later G g) β) s = PMF.pure (x, s) := rfl
theorem rl_pick {β : Type} (P : PMF β) (s : (later G g).σ) : StateT.run ((later G g).pick P) s = P.map (·, s) := rfl
theorem rl_map {β γ : Type} (f : β → γ) (P : Laws (later G g) β) (s : (later G g).σ) :
    StateT.run (f <$> P) s = (StateT.run P s).map fun y => (f y.1, y.2) := rfl

def dithLaw (a : PrepRun G) (r : Broadcast G) : PMF (ℕ → Pair) :=
  if Draws a then Moulin.Engine.nth <$> each 64 fun _ => dither (took a r).transcript.task.roundingRow else PMF.pure a.own.2

theorem step_reply (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (sb : (later G g).σ) (a : PrepRun G)
    (k : PreCommit G (PrepResult G)) (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr k)) :
    step Task.plan (modeAt g aim) (.reply c r p) (w, sb) = (tabLaw w ⟨a.transcript.task, r :: a.transcript.past⟩).bind fun t =>
      (dithLaw a r).bind fun v => (StateT.run (({ w with tables := t } : World G).settle (modeAt g aim) c (heard a r p v) k)
        sb).map fun y : (Response G × World G) × (later G g).σ => (y.1.1, y.1.2, y.2) := by
  simp only [step]
  erw [answer_reply (ha := ha) (h := h)]
  unfold World.drawn tabLaw dithLaw
  rcases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
  · simp only [rl_bind, rl_pure, modeAt, mode', PMF.map_bind, PMF.pure_bind]
    by_cases hd : Draws a
    · rw [if_pos hd, if_pos hd, rl_pick, PMF.bind_map]; rfl
    · rw [if_neg hd, if_neg hd, rl_pure, PMF.pure_bind, PMF.pure_bind]
  · dsimp only
    by_cases hl : (w.tables.lookup I).isSome
    · rw [if_pos hl, if_pos hl]
      simp only [rl_bind, rl_pure, modeAt, mode', PMF.map_bind, PMF.pure_bind]
      by_cases hd : Draws a
      · rw [if_pos hd, if_pos hd, rl_pick, PMF.bind_map]; rfl
      · rw [if_neg hd, if_neg hd, rl_pure, PMF.pure_bind, PMF.pure_bind]
    · rw [if_neg hl, if_neg hl]
      simp only [rl_bind, rl_map, rl_pick, modeAt, mode', PMF.map_bind, PMF.bind_map]
      by_cases hd : Draws a
      · simp only [if_pos hd, rl_pick, PMF.bind_map, PMF.map_bind, Function.comp_def]
      · simp only [if_neg hd, rl_pure, PMF.pure_bind, Function.comp_def]

theorem step_reply_none (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (sb : (later G g).σ)
    (h : w.hears c r p = none) : step Task.plan (modeAt g aim) (.reply c r p) (w, sb) = PMF.pure (.quiet, w, sb) := by
  simp only [step]
  erw [answer_reply_none (h := h)]
  rw [rl_pure, PMF.pure_map]
theorem step_reply_word (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (sb : (later G g).σ) (a : PrepRun G)
    (x : Response G) (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inl x)) :
    step Task.plan (modeAt g aim) (.reply c r p) (w, sb) =
      PMF.pure (x, { w with runs := w.runs.set c { a with wait := none } }, sb) := by
  simp only [step]
  erw [answer_reply_word (ha := ha) (h := h)]
  rw [rl_pure, PMF.pure_map]
theorem avgOn {β : Type} {q : PMF β} {F F' : β → ℝ≥0∞} (e : ∀ a ∈ q.support, F a = F' a) : avg q F = avg q F' := by
  unfold avg
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ q.support
  · rw [e a ha]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

theorem reply_plant (c : ℕ) (r : Broadcast G) (p : Private G) (z : Upst G) (n : ℕ → Omega)
    (hz : ∀ b ∈ z.2.1.runs, b.own.1 < z.1.committed.length)
    (hk : ∀ a k, z.1.runs[c]? = some a → z.1.hears c r p = some (.inr k) → ∀ t ∈ (tabLaw z.1 ⟨a.transcript.task, r :: a.transcript.past⟩).support,
      ∃ m ∈ ({ z.1 with tables := t } : World G).index ⟨a.transcript.task, r :: a.transcript.past⟩, m < G.maxRuns)
    (htag : ∀ I : SessionId G, (∃ ρ, I.1 = .keygen ρ) → z.1.committed.lookup I = none → z.2.1.firstTag I = none) (F : Response G × Upst G → ℝ≥0∞)
    (hF : ∀ s (y : Upst G), y.2.2 = true → F (s, y) = 0) :
    avg (upStep g (.reply c r p) (z.plant n)) F =
      avg (upStep0 g (.reply c r p) z) fun y => avg (unif Omega) fun ω => F (y.1, y.2.plant (update n z.makes ω)) := by
  obtain ⟨w, s, b⟩ := z
  have drop (y : Upst G) (hy : y.1.committed = w.committed) (ω : Omega) :
      y.plant (update n (Upst.makes (w, s, b)) ω) = y.plant n :=
    plant_congr y fun k hk => update_of_ne (by simp only [Upst.makes, hy] at hk; exact Nat.ne_of_lt hk) _ _
  show avg (step Task.plan (modeAt g World.ideal) (.reply c r p)
      (w.addPassed (Upst.shift (w, s, b) n), s.addKeep (Upst.shift (w, s, b) n), b)) F =
    avg (step Task.plan (modeAt g World.ideal0) (.reply c r p) (w, s, b)) _
  have key (x : Response G) (W' : World G) (h : W'.committed = w.committed) :
      (avg (unif Omega) fun ω => F (x, Upst.plant (W', s, b) (update n (Upst.makes (w, s, b)) ω))) =
        F (x, Upst.plant (W', s, b) n) := by
    simp only [drop (W', s, b) h, avg_const]
  cases ha : w.runs[c]? with
  | none =>
    have hh : w.hears c r p = none := by unfold World.hears; rw [ha]; rfl
    have hh' : (w.addPassed (Upst.shift (w, s, b) n)).hears c r p = none := hh
    rw [step_reply_none g World.ideal c r p _ ((s.addKeep (Upst.shift (w, s, b) n), b) : State G × Bool) hh',
      step_reply_none g World.ideal0 c r p w ((s, b) : State G × Bool) hh]
    erw [avg_pure, avg_pure]
    have e2 : (avg (unif Omega) fun ω => F (Response.quiet, Upst.plant (w, s, b) (update n (Upst.makes (w, s, b)) ω))) =
        F (Response.quiet, Upst.plant (w, s, b) n) := by simp only [drop (w, s, b) rfl, avg_const]
    exact e2.symm
  | some a =>
    cases hh : w.hears c r p with
    | none =>
      have hh' : (w.addPassed (Upst.shift (w, s, b) n)).hears c r p = none := hh
      rw [step_reply_none g World.ideal c r p _ ((s.addKeep (Upst.shift (w, s, b) n), b) : State G × Bool) hh',
        step_reply_none g World.ideal0 c r p w ((s, b) : State G × Bool) hh]
      erw [avg_pure, avg_pure]
      have e2 : (avg (unif Omega) fun ω => F (Response.quiet, Upst.plant (w, s, b) (update n (Upst.makes (w, s, b)) ω))) =
          F (Response.quiet, Upst.plant (w, s, b) n) := by simp only [drop (w, s, b) rfl, avg_const]
      exact e2.symm
    | some y =>
      cases y with
      | inl x =>
        have hh' : (w.addPassed (Upst.shift (w, s, b) n)).hears c r p = some (.inl x) := hh
        have ha' : (w.addPassed (Upst.shift (w, s, b) n)).runs[c]? = some a := ha
        rw [step_reply_word g World.ideal c r p _ ((s.addKeep (Upst.shift (w, s, b) n), b) : State G × Bool) a x ha' hh',
          step_reply_word g World.ideal0 c r p w ((s, b) : State G × Bool) a x ha hh]
        erw [avg_pure, avg_pure]
        have e2 : (avg (unif Omega) fun ω => F (x, Upst.plant ({ w with runs := w.runs.set c { a with wait := none } }, s, b)
            (update n (Upst.makes (w, s, b)) ω))) =
            F (x, Upst.plant ({ w with runs := w.runs.set c { a with wait := none } }, s, b) n) := by
          simp only [drop ({ w with runs := w.runs.set c { a with wait := none } }, s, b) rfl, avg_const]
        exact e2.symm
      | inr k =>
        have hh' : (w.addPassed (Upst.shift (w, s, b) n)).hears c r p = some (.inr k) := hh
        have ha' : (w.addPassed (Upst.shift (w, s, b) n)).runs[c]? = some a := ha
        have et : tabLaw (w.addPassed (Upst.shift (w, s, b) n)) ⟨a.transcript.task, r :: a.transcript.past⟩ = tabLaw w ⟨a.transcript.task, r :: a.transcript.past⟩ :=
          rfl
        rw [step_reply g World.ideal c r p _ ((s.addKeep (Upst.shift (w, s, b) n), b) : State G × Bool) a k ha' hh',
          step_reply g World.ideal0 c r p w ((s, b) : State G × Bool) a k ha hh, et]
        erw [avg_bind, avg_bind]
        refine avgOn fun t ht => ?_
        erw [avg_bind, avg_bind]
        refine tsum_congr fun v => congrArg _ ?_
        cases k with
        | send f k' =>
          erw [settle_fly, settle_fly, rl_pure, rl_pure, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
          exact (key _ (World.flown { w with tables := t } c (heard a r p v) f k') rfl).symm
        | done κ =>
          erw [settle_done, settle_done]
          exact pass_plant g ({ ({ w with tables := t } : World G) with
              runs := ({ w with tables := t } : World G).runs.set c { heard a r p v with result := some κ } }, s, b)
            { heard a r p v with result := some κ } κ n hz (hk a (.done κ) ha hh t ht) htag F hF
        | fail =>
          erw [settle_fail, settle_fail, rl_pure, rl_pure, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
          exact (key _ { ({ w with tables := t } : World G) with
            runs := ({ w with tables := t } : World G).runs.set c (heard a r p v) } rfl).symm
        | ask x k' => exact x.elim
end KP
end Key
end MoulinMajority

import Common.Hops.Proof.LawVia
import MoulinHelped.Proof.KeyConsistency.AboveFam
import MoulinHelped.Proof.KeyConsistency.AboveKeepsAfter
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (ψ : ℕ → Party G → OutputShares)

def World.addPassed (w : World G) : World G := { w with committed := w.committed.zipIdx.map fun y => (y.1.1, y.1.2 + ψ y.2) }
def Upst.addAt (z : Upst G) : Upst G := (z.1.addPassed ψ, z.2.1.addKeep ψ, z.2.2)

namespace Key.KP
theorem plant_eq_addAt (z : Upst G) (n : ℕ → Omega) : z.plant n = z.addAt (z.shift n) := rfl

variable (g : Oracles) (aim : Aim G)
abbrev modeAt : Mode G (Laws (later G g)) := mode' Task.plan (later G g) true aim G.maxRuns

theorem begun_addPassed (w : World G) (j : Party G) (t : Task G) :
    (w.addPassed ψ).begun Task.plan j t = (w.begun Task.plan j t).addPassed ψ := rfl
theorem share_addKeep (s : State G) (t : Task G) (j : Party G) : (s.addKeep ψ).share t j = s.share t j := rfl

def addAtL (z : World G × (later G g).σ) : World G × (later G g).σ := (z.1.addPassed ψ, z.2.1.addKeep ψ, z.2.2)

theorem later_takes (t : Task G) (j : Party G) (s : (later G g).σ) : (later G g).takes t j s = (s.1.share t j).isSome := rfl

theorem later_after (x : OnlineMove G) (s : State G) (b : Bool) :
    (later G g).after x (s, b) = (fixed g (State.answer realHooks x s)).map fun r => (r.1, r.2, b) := rfl

theorem start_addAt (j : Party G) (t : Task G) (w : World G) (s : State G) (b : Bool) :
    step Task.plan (modeAt g aim) (.start j t) (w.addPassed ψ, s.addKeep ψ, b) =
      (step Task.plan (modeAt g aim) (.start j t) (w, s, b)).map fun r => (r.1, addAtL ψ g r.2) := by
  simp only [step, answer_start]
  by_cases hc : w.Starts j t (s.share t j).isSome
  · have hb : (s.share t j).isSome = true := hc.2.2.2.1
    rw [hb] at hc
    have hc' : (w.addPassed ψ).Starts j t true := hc
    simp [modeAt, mode', later_takes, addAtL, StateT.run, bind, StateT.bind, pure, StateT.pure, PMF.pure_map, hb,
      share_addKeep, begun_addPassed]
    rw [if_pos hc', if_pos hc]
  · have hc' : ¬ (w.addPassed ψ).Starts j t ((s.addKeep ψ).share t j).isSome := hc
    simp [modeAt, mode', later_takes, addAtL, StateT.run, bind, StateT.bind, pure, StateT.pure, PMF.pure_map, hc, hc']

theorem look_addAt (w : World G) (s : State G) (b : Bool) :
    step Task.plan (modeAt g aim) .look (w.addPassed ψ, s.addKeep ψ, b) =
      (step Task.plan (modeAt g aim) .look (w, s, b)).map fun r => (r.1, addAtL ψ g r.2) := by
  simp [step, answer_look, StateT.run, pure, StateT.pure, PMF.pure_map, addAtL, World.addPassed]

theorem stop_addAt (c : ℕ) (w : World G) (s : State G) (b : Bool) :
    step Task.plan (modeAt g aim) (.abort c) (w.addPassed ψ, s.addKeep ψ, b) =
      (step Task.plan (modeAt g aim) (.abort c) (w, s, b)).map fun r => (r.1, addAtL ψ g r.2) := by
  simp only [step, answer_stop]
  cases e : w.runs[c]? with
  | none => simp [StateT.run, pure, StateT.pure, PMF.pure_map, addAtL, World.addPassed, e]
  | some a => simp [StateT.run, pure, StateT.pure, PMF.pure_map, addAtL, World.addPassed, e]; rfl

theorem step_after_eq (x : OnlineMove G) (w : World G) (s : State G) (b : Bool) :
    step Task.plan (modeAt g aim) (.online x) (w, s, b) = (fixed g (State.answer realHooks x s)).map fun r => (r.1, w, r.2, b) := by
  simp only [step, answer_after]
  erw [StateT.run_map]
  simp only [StateT.run, modeAt, mode', later_after]
  erw [PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]
  rfl

theorem after_addAt (x : OnlineMove G) (w : World G) (s : State G) (b : Bool)
    (hq : ∀ c r p, x = .next c r p → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 →
      ∀ k, a.take s.tags (fun _ => False) r p ≠ some (.inr k))
    (hw : ∀ c ts msg, x = .sign c ts msg → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 → ∀ pool, a.result ≠ some (some pool))
    (hb : ∀ c ts msg y, x = .fastSign c ts msg y → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 → ∀ pool, a.result ≠ some (some pool))
    (ho : ∀ c r y, x = .fastNext c r y → ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party ≠ 0 → s.fast.waits.lookup c = none) :
    step Task.plan (modeAt g aim) (.online x) (w.addPassed ψ, s.addKeep ψ, b) =
      (step Task.plan (modeAt g aim) (.online x) (w, s, b)).map fun r => (r.1, addAtL ψ g r.2) := by
  rw [step_after_eq, step_after_eq, answer_addKeep ψ x s hq hw hb ho, Hop.fixed_map]
  erw [PMF.map_comp, PMF.map_comp]
  rfl
end Key.KP
end MoulinHelped

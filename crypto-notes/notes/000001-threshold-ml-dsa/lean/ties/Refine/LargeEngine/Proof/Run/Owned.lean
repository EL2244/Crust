import Refine.LargeEngine.Proof.Run.Stages
import Refine.LargeEngine.Proof.Keys.Kept
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Plan, rank and digest of the keys agree. -/
def Alike (a b : Party) : Prop := b.plan = a.plan ∧ b.me = a.me ∧ b.keys = a.keys
theorem ok_bind {α β : Type} {x : Try α} {f : α → Try β} {y : β} (h : (x >>= f).run = some (.ok y)) :
    ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok y) := by
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases o with
  | error e => cases h
  | ok a => exact ⟨a, ho, h⟩
theorem take_alike {s x : Party} {k b} (h : (s.take k b).run = some (.ok x)) : Alike s x := by
  unfold Party.take at h
  dsimp only at h
  split at h <;> (try (obtain ⟨-, -, h⟩ := ok_bind h; obtain ⟨-, -, h⟩ := ok_bind h)) <;> split at h <;>
    (repeat obtain ⟨_, -, h⟩ := ok_bind h) <;> cases h <;> exact ⟨rfl, rfl, rfl⟩
theorem send_alike {s : Party} {k fresh y} (h : s.send k fresh = some y) : Alike s y.2 := by
  unfold Party.send at h
  dsimp only at h
  split at h <;> first | (cases h; exact ⟨rfl, rfl, rfl⟩) | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl, rfl⟩)
theorem step_alike {s : Party} {k b fresh y} (h : (s.step k b fresh).run = some (.ok y)) : Alike s y.2 := by
  obtain ⟨-, -, h⟩ := ok_bind h
  obtain ⟨x, hx, h⟩ := ok_bind h
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have a := take_alike hx
  have c := send_alike hz
  exact ⟨c.1.trans a.1, c.2.1.trans a.2.1, c.2.2.trans a.2.2⟩
theorem start_names {k P q salt G C fresh y} (h : (Party.start k P q salt G C fresh).run = some (.ok y)) :
    k.terms = y.1.plan.terms ∧ k.me.val = y.1.me ∧ storedOf k = y.1.keys := by
  obtain ⟨_, hn, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  cases h
  refine ⟨?_, rfl, rfl⟩
  by_contra c
  rw [need, if_neg fun e => c e.1.1] at hn
  cases hn
theorem owned_holds : Owned := ⟨fun _ _ _ _ _ _ _ _ => start_names, fun _ _ _ _ _ => step_alike, fun s k k₀ h h₀ a b c => by
  by_cases e : storedOf k = storedOf k₀
  · by_cases g : keptKeys k = keptKeys k₀
    · obtain ⟨u, v⟩ := kept_holds k k₀ h h₀ g
      exact .inl ⟨h, fun _ => ⟨u.trans a, v ▸ b⟩⟩
    · exact .inr ⟨g, e⟩
  · exact .inl ⟨h, fun x => absurd (x.trans c.symm) e⟩⟩

end Refine.LargeEngine

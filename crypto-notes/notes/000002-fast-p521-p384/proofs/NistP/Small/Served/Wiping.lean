import NistP.Small.Served.Joined
import NistP.Small.X86.Machine
import NistP.Small.X86.Main
import NistP.Small.Check.Pace
/-! # The program that only clears, on x86-64 -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

def Routine.cleanAt (p : Program) (F : Field) (D : Dump) (wide : Bool) (vs : List ℕ) : Bool := foundOk (fun _ => askFound p F) fun l => l.all (askOk p F) &&
  (F.tried vs).all fun v => cleansOk p sysV (call p F (wipeRun (D.paced v))) wide (l.map fun c => ⟨0, c, c.pub.length, 0⟩)

theorem Routine.cleanAt_sound {env p F D wide vs} (hl : Loaded env p) (h : cleanAt p F D wide vs) : ∀ v ∈ vs, Cleans env p sysV (call p F (wipeRun (D.paced v))) wide := fun v hv => by
  unfold cleanAt at h
  obtain ⟨l, h⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨w, m, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  have r (v) : wipeRun (D.paced v) = { wipeRun D with consts := (D.paced v).constants.zipIdx.map (·.swap) } := rfl
  have e : call p F (wipeRun (D.paced v)) = call p F (wipeRun (D.paced w)) := (congrArg _ (r v)).trans ((e (wipeRun D)).trans (congrArg _ (r w)).symm)
  refine e ▸ cleans hl (by rfl) (by rfl) (fun u k => ?_) (h.2 w m)
  obtain ⟨c, k', rfl⟩ := List.mem_map.1 k
  have := h.1 c k'
  unfold askOk at this
  split at this
  exacts [Inv.lined_sound hl this, Inv.skips_sound hl this]

def cleanOk (p : Program) (F : Field) (D : Dump) (wide : Bool) : Bool := Routine.cleanAt p F D wide (pacesOf 99)
theorem cleanOk_sound {env p F D wide} (hl : Loaded env p) (h : cleanOk p F D wide) : ∀ v ∈ pacesOf 99, Cleans env p sysV (call p F (wipeRun (D.paced v))) wide := Routine.cleanAt_sound hl h

end NistP.Small.X86

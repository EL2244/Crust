import Refine.Serac.Statement.Programs
import Refine.NunatakCores.Proof.Begun
/-! # The program with no call -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Result Rust serac Refine.SeedEngine Refine.SeedEngine.Batch.Build
open seed_engine.program (Program Parties)
open Refine.NunatakCores.Proof (begun begun_runs)

/-- The parties of a program. -/
abbrev crew (p : profile.Profile) (A few U : U32) : Parties := ⟨A, 0#u32, A, if p.sealed then U else few, slots p = 1⟩
theorem blank_eq (W : Words64) (p : profile.Profile) {t} (ht : Valid t) (A few U : U32) : blank p t A few U = ok (begun p.sealed t (crew p A few U) U) := by
  rw [blank, (calls_holds W).1 t _ ht, bind_tc_ok, begun_runs]
/-- The calls of the code that give it. -/
theorem blank_code {β : Type} (p : profile.Profile) (t) (A few U : U32) (k : Program → Result β) : (do
    let x ← sealed.Profile.panels p ⟨A, 0#u32, A, few, slots p = 1⟩ U
    let c ← Program.new t x
    let d ← sealed.Profile.guard p c U
    k d) = blank p t A few U >>= k := by
  unfold blank sealed.Profile.panels sealed.Profile.guard
  cases p.sealed <;> simp [pure]
theorem one_slot {p : profile.Profile} {t : seed_engine.keys.Terms} (h : t.slots = p.cores.slots) (A few U) :
    t.slots.val = 1 ∨ (crew p A few U).folds = false := by
  by_cases o : slots p = 1 <;> simp [o, show t.slots.val = slots p from congrArg (·.val) h]

end Refine.Serac.Proof

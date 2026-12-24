import RobustTables.Proof.Chain.Leaves.Plan
import RobustTables.Proof.Batches.Leaves.Late

/-! # Leaves set late beside the run for `u`: the count of calls and the join of the steps -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open MoulinCores (bits)
open Common.Prog
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (N : ℕ) (spell : F.Dg → Bytes)
/-- The caller calls the oracle for leaves only where the adversary does. -/
theorem counted {P : KeyShown → Player E R (Bytes × Sig)} {h h' h'' m b a} (hP : ∀ w, (P w).Calls h h' h'' m b a) :
    Law.Calls asks (caller X N spell P) h' := by
  refine Calls.law (Calls.of_le (o₂ := inCode tries) (by rintro ((_ | _ | _ | _ | _) | z) e <;> exact e) ?_)
  refine Calls.sample_bind fun w₀ => Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ => Calls.sample_bind fun ws =>
    Calls.sample_bind fun ts => bind_zero ((Calls.serve (k := 1) ?_ (hP w).2.1 _).mono (by omega)) fun r => (calls_via (fun z => calls_hashed z 0) _ 0).map
  rintro (z | x | x | ⟨j, c⟩) s
  · exact (calls_hashed ..).map
  · refine Calls.ite ((calls_feed X _ _).map.mono (Nat.zero_le _)) (Calls.map ?_)
    rw [one_mul]; have := calls_turning X N key υ x (s.1.1.home, s.2); cases x <;> exact this
  all_goals exact (calls_feed X _ _).map.mono (Nat.zero_le _)

theorem lateLeaves_of (hides : Hides) (early : EarlySplit) (late : LateSplit) (order : Ordered) : LateLeaves := by
  intro p F Y C C' E R _ _ X spell N ε J ν P h h' h'' m b a hP
  have e := hides _ _ _ _ _ _ _ (Inner.law ν) (code Y) (empty p) (caller X N spell P) plain_code rfl rfl (order p F Y C C' E R X spell N ε J P) h'
    (counted X N spell hP)
  have pos : 0 ≤ bits 256 := (Real.rpow_pos_of_pos two_pos _).le
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← salts]
  exact (early p F Y C C' E R X spell N ε J ν P).trans (e.trans (add_le_add (late p F Y C C' E R X spell N ε J ν P) le_rfl))

end RobustTables.Chain.Leaves

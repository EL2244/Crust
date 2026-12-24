import SeedEngine.Witness.ProgramLate
import SeedEngine.Proof.Honest

/-! # A batch that leaves rings out

Two of the four programs of `Witness.ProgramLate` test the ring of residues alone, and the other two test all rings of the profile.
An honest batch of each passes. -/
noncomputable section
namespace SeedEngine.Witness.Late
open Finset Function Classical Common Setting Sizes
open scoped ENNReal

variable (Z : Sizes)

/-- **One profile, two sets of rings.** One program tests the ring of its rows alone, and the other tests all three rings. -/
theorem few_holds (fold : Bool) : (X Z).used = univ ∧ (X Z).rings (prog Z fold false) = univ ∧
    (X Z).rings (prog Z fold true) = {.odd ()} ∧ .two ∉ (X Z).rings (prog Z fold true) ∧
    (prog Z fold true).Lies (.odd ()) (.place .gate) :=
  ⟨rfl, rfl, rfl, fun h => (nomatch mem_singleton.1 h), .inl ⟨_, _, rfl⟩, rfl⟩

/-- **Control.** A program cannot leave out the ring of its rows. -/
theorem drop_fails (fold few : Bool) : ¬ Program.Shape { prog Z fold few with rings := some {.two} } (X Z) := fun h =>
  nomatch mem_singleton.1 ((h.rings _ rfl).2.2 (.odd ()) (.inl ⟨.res, rfl⟩))

/-- The plan that stores the residue `v`, with any known streams and private values. -/
def plan (fold few : Bool) (known : (G Z).Table) (v : ZMod q) (priv : Fin Z.N → ZMod q) : (G Z).Plan where
  prog := prog Z fold few
  known := known
  lasting | .res, _ => some (v, fun _ => v) | _, _ => none
  priv := priv
  salt := 0
  name ν := (ν, fold, few)
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin (G Z).Msg m).val
  lead := 0

theorem plan_fits (fold few known v priv) : (plan Z fold few known v priv).Fits (X Z) where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ _ h := by cases h; rfl
  shared s _ _ _ k := by cases s <;> cases k; exact ⟨trivial, .const _ _ _ _ _⟩
  read r m _ _ _ := (dif_pos (Fintype.equivFin (G Z).Msg m).2).trans (congrArg some (Equiv.symm_apply_apply _ m))

/-- **An honest batch passes.** All honest targets get a result, but for the chance that the coin of a level meets a node. With no
fold this chance is zero. -/
theorem passes (fold few known v priv) :
    mean ((real (X Z)).law ((plan Z fold few known v priv).run (X Z)))
      (fun r => ind (¬ ∀ j ∉ Z.corrupt, (r.2.2 j).isSome)) ≤ (prog Z fold few).nodeChance ∧
    (prog Z false few).nodeChance = 0 := by
  refine ⟨(Proof.Honest.passesAlways _ (Z.setting_ok _) _ _ (plan Z fold few known v priv) good
    (plan_fits Z fold few known v priv) ?_).trans' (mean_mono _ fun r _ => ind_mono fun k a => k fun j hj => a j ⟨mem_univ j, hj⟩),
    sum_eq_zero fun c _ => ?_⟩
  · rintro t a (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, not_linked k]
  · rw [show ((prog Z false few).blocks c).length = 0 from rfl, Nat.cast_zero, zero_mul]

end SeedEngine.Witness.Late

import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result
variable {G : Setup} {S α β T L : Type}

def Last.map (f : α → β) : Last α → Last β
  | .done b => .done (f b)
  | .last m => .last m

theorem earlyP_bind_done (p : Role G S) (f : α → β) :
    ∀ (e : PreCommit G α) (s : S), (earlyP p (e.bind fun z => .done (f z))).run s =
      (fun v => (v.1.map f, v.2)) <$> (earlyP p e).run s := by
  intro e
  induction e with
  | done b => intro s; simp [earlyP, PartySteps.bind, Last.map]
  | fail => intro s; simp [earlyP, PartySteps.bind]; rfl
  | send m k ih =>
    intro s
    simp only [earlyP, PartySteps.bind, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    refine bind_congr fun v => ?_
    rcases v with ⟨y | m', s'⟩
    · rcases y with ⟨r, l⟩
      simp only [StateT.run_bind, map_bind]
      refine bind_congr fun u => ?_
      exact ih r l u.2
    · simp [Last.map]
  | ask x k => exact x.elim

theorem meets_map {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c : Aeneas.Std.Result (T × L)} {P : Prg α} {g : α → β} {l : Line}
    (h : Meets X line kind c P l fun t L' a => R t L' (g a)) : Meets X line kind c (g <$> P) l R := by
  have e : c = c >>= fun x => ok (x.1, x.2) := (bind_pure c).symm
  rw [e, map_eq_bind_pure_comp]
  exact meets_bind h (fun t L' a hR => meets_pure rfl rfl hR) (fun t L' h hk => ⟨t, rfl, hk⟩)

end Refine.MoulinMajorityFull

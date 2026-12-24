import Refine.SeedEngine.Proof.Check.ResiduesRows
import Refine.SeedEngine.Proof.Check.ResiduesFold
import Refine.SeedEngine.Proof.Check.ResiduesCross
/-! # The laws hold in F -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem ringsF : Rings checkF := ⟨nofun, fun _ => ⟨nofun, nofun⟩, nofun, nofun, ⟨nofun, nofun⟩, nofun, nofun⟩
theorem lanesF : Lanes checkF := fun _ _ _ d v h => by
  obtain ⟨e, -, l⟩ := IsVec.residuesIn h
  have full : v.There → (v.qs.map inF).length = _ := fun t => by rw [List.length_map, ← e, List.length_map, l t]
  refine ⟨?_, full⟩
  by_cases t : v.There
  · exact (full t).le
  · rw [not_not.1 t]; exact Nat.zero_le _
theorem lawsF (W : Words64) : BigLaws checkF (fun a => Red a.val) elF fq.F.Insts.Seed_engineCheckBig where
  whole := wholeF W
  pairs := rfl
  pack := ⟨⟨fq.F.Insts.Seed_engineCheckBig.PACK, rfl, by unfold fq.F.Insts.Seed_engineCheckBig.PACK; exact degree_val⟩, by decide, by decide, nofun⟩
  grouping := nofun
  rings := ringsF
  lanes := lanesF
  star _ _ _ _ _ _ _ _ _ h _ _ _ _ := (spec_ok _).2 (no_stars h nofun nofun nofun ..)
  rows _ _ _ hP hs _ w products h hw hl := rowsF W hP hs (onQ hs h) w products hw hl
  starless _ _ _ _ _ _ := rfl
  joined _ _ _ _ _ _ _ _ _ _ h _ k := by rcases k.ring with e | e <;> cases h.ring.symm.trans e
  cross _ _ _ hP hs g h := crossF W hP hs g h
  fold _ _ _ hP hs g h first next u v h8 hf _ hn hu hv := by
    obtain e | ⟨e, -⟩ := hn
    · have l : next.val.length = 1 := by simpa using congrArg List.length e
      refine spec_mono (foldF W hP hs h first h8 hf next u v hu hv) ?_
      rintro ⟨u', v'⟩ h
      simp only [e, l, upto_one, blend_one (blend_length ..)]
      exact h
    · cases e
  second _ _ _ _ _ _ _ e := nomatch e

end Refine.SeedEngine.Batch.Check.Proof

import RobustTables.Statement.Progress
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.Pads
import Common.Tools.Ring

/-! # Honest Commits give the sums and the commitment of the format -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm

theorem cleanForms : CleanForms := fun p X ε C' A a m μ y π ok hf => by
  obtain ⟨w, n, -⟩ := ok.panels a
  obtain ⟨-, -, t₁, t₂⟩ := ok.profile.sizes
  have c₁ := (ok.profile.panels a).1 0
  have c₂ := (ok.profile.panels a).2 0
  let t (O : Finset p.Party) (j : p.Party) : Vec 5 Fq × Vec 6 Fq :=
    (modq (y j).1 - fun i => X.R.ptsQ.weight 0 O j * m.atZero C' μ j i, modq (y j).2 + fun i => X.R.ptsQ.weight 0 O j * A.app (m.atZero C' μ j) i) +
      ∑ l ∈ O.erase j, signed j l (π s(j, l))
  let u (j : p.Party) := X.commitTerms A a j (m.atZero C' μ j) (y j) fun l => π s(j, l)
  have u₁ {j} (hj : j ∈ p.wide a 0) : (u j).1 = (t (p.wide a 0) j).1 := funext fun i => by
    show (if j ∈ p.wide a i then (t (p.wide a i) j).1 i else 0) = _
    rw [w i, if_pos hj]
  have u₂ {j} (hj : j ∈ p.narrow a 0) : (u j).2 = (t (p.narrow a 0) j).2 := funext fun i => by
    show (if j ∈ p.narrow a i then (t (p.narrow a i) j).2 i else 0) = _
    rw [n i, if_pos hj]
  have val {O : Finset p.Party} (hO : p.f < #O) : ∑ j ∈ O, X.R.ptsQ.weight 0 O j • m.atZero C' μ j = μ := funext fun i => by
    rw [Finset.sum_apply]
    exact (Points.shares_fill ok.rings.zero.2.2 Set.univ C' _ _).interpolate (Set.subset_univ _) (by omega)
  have all {O : Finset p.Party} (hO : p.f < #O) : ∑ j ∈ O, t O j = (modq (∑ j ∈ O, (y j).1) - μ, modq (∑ j ∈ O, (y j).2) + A.app μ) := by
    rw [sum_add_distrib, SeedEngine.Proof.Pad.sum_signed, add_zero]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, sum_sub_distrib, modq_sum]
      exact congrArg _ (val hO)
    · dsimp only
      rw [Prod.snd_sum, sum_add_distrib, modq_sum]
      have e := congrArg A.app (val hO)
      rw [app_sum, sum_congr rfl fun j _ => app_smul A _ _] at e
      rw [← e]
      rfl
  refine ⟨?_, (p.narrow a 0).toList.map fun j => (u j).2, by rw [List.length_map, length_toList, c₂], ?_, ?_⟩
  · show ∑ j ∈ p.wide a 0, (u j).1 = _
    rw [sum_congr rfl fun j hj => u₁ hj, ← Prod.fst_sum, all (by omega)]
  · rw [sum_map_toList, sum_congr rfl fun j hj => u₂ hj, ← Prod.snd_sum, all (by omega)]
  · simp only [committed, List.map_map, List.length_map, length_toList, c₂, sum_map_toList]
    rfl

end RobustTables

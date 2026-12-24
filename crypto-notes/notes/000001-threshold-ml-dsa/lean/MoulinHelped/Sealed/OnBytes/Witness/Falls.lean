import MoulinHelped.Sealed.OnBytes.Witness.FallsStatement
import MoulinHelped.Sealed.OnBytes.Witness.Wins
/-! # Each guess can be right -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority Shared.Games Moulin.Proof

theorem secretFalls : SecretFalls := by
  obtain ⟨N, home, f, ap, y, my, key, -, t0, -, -, -, -, all, -⟩ := met_zero
  obtain ⟨j, mj⟩ : (duoL.members 0 \ duoL.corrupt).Nonempty := ⟨⟨1, by decide⟩, by rw [duoL_on0]; decide⟩
  obtain ⟨⟨-, -, m, sh⟩, same, -⟩ := all j mj
  simp only [Sessions.share, State.share, if_pos m, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at sh
  obtain ⟨z, mz, ez, ek⟩ := sh
  obtain ⟨no, e⟩ := List.getElem?_of_mem mz
  have hj : ¬ (asRead (N := N) ⟨⟨y.1, duoL.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩).log.Corrupt j := fun c =>
    (mem_sdiff.1 mj).2 (by simpa [Log.Corrupt, asRead] using c)
  have pub : y.1.1[no]? = some key := by rw [← same, List.getElem?_map, e, ← ek]; rfl
  refine ⟨duoL, N, _, _, _, no, both fun k => (z.2.2 k).1, fun k => (z.2.2 k).2, f, ap, by rw [home]; decide, by rw [home, duoL_on0, univ_inter]; rfl, fun a u => at_once my found a ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at u
  rcases u with rfl | rfl | rfl
  · show fixed _ (Prog.via _ (y.1.1[no]?.elim _ _)) = _
    rw [pub]
    refine congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, ?_⟩)
    · simp [Common.size]
    · simp [Common.size]
    · rw [t0, show zeroTable duoL (.inl (Box.Ora.a key.rho)) = (0 : Mat) from rfl]; funext k; simp [Common.image, Mat.app, modq, ringMul]
  exacts [congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, rfl⟩), congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, fun _ => rfl⟩)]
end MoulinHelped.Sealed.OnBytes

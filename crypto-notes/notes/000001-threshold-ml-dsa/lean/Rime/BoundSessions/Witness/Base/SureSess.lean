import Rime.BoundSessions.Witness.Base.SureStep
import Rime.Witness.Honest.Sess
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest.Meet
export Rime.Witness.Honest.Meet (cancel modq_sum pair_symm scale_sum shares)
end Rime.BoundSessions.Model.Honest.Meet
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Live.Sign
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf
variable {ρ : Row} {W : World ρ.n}
theorem sums (hρ : ρ ∈ allowed) {E : PieceSet (setting ρ W) → Pair} {a : Fin ρ.n → Held (setting ρ W)}
    (ag : ∀ i, (a i).i = i ∧ (∀ C, i ∉ C.1 → (a i).E C = E C) ∧ ∀ j ≠ i, (a i).pairKeys j = (a j).pairKeys i)
    {S : SignerSet (setting ρ W)} {w : Fin ρ.n → Vec 5 Fq} {y : Fin ρ.n → Vec 5 ℤ} {c lab} (h : ∀ j ∈ S.1, w j = modq (y j) +
      scale c ((ρ.L : Fq)⁻¹ • modq (shareOf (a j).E (a j).i S).1) + masksAt (a j) S lab) :
    ∑ j ∈ S.1, w j = modq (∑ j ∈ S.1, y j) + scale c (modq (∑ C, (E C).1)) := by
  have m : ∑ j ∈ S.1, masksAt (a j) S lab = 0 := by
    simp only [masksAt, fun i => (ag i).1]
    convert cancel S.1 (fun i j => maskOf (W.prf.use ((a i).pairKeys j) (.mask (pairNumber (G := setting ρ W) i j) lab))) fun i j ne => by
      rw [(ag i).2.2 j ne, pair_symm]
    all_goals first | exact (ag _).1 | rfl
  have s : ∑ j ∈ S.1, (ρ.L : Fq)⁻¹ • modq (shareOf (a j).E (a j).i S).1 = modq (∑ C, (E C).1) := by
    simp only [fun i => (ag i).1]; exact shares hρ S E (fun i => (a i).E) fun i => (ag i).2.1
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← modq_sum, ← scale_sum, m, s, add_zero]
end Rime.BoundSessions.Model.Honest.Meet

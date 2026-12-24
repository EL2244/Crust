import Rime.Estimates.Proof.ShownJoinRun
open Common
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : Table ρ W}
theorem piece_first (h : ρ.t < ρ.n) : pieceLaw (Gs ρ W) (List.finRange 64) = (tryLaw (Gs ρ W)).map (·.map (0, ·)) := by
  rw [List.finRange_succ, pieceLaw]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · rfl
  · exact if_pos (.inl h)
theorem fixed_draw {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem starred_other {x : Pair} {i E} {C : PieceSet (Gs ρ W)} (h : C ≠ C') : starred C' x i E C = E C := by
  unfold starred; split_ifs
  exacts [rfl, update_of_ne h ..]
theorem images {A : Mat} {x : Pair} {img : PieceSet (Gs ρ W) → Vec 6 Fq} (e : img C' = Common.image A x) (i E) :
    (∀ C ∈ held (G := Gs ρ W) i, Common.image A (starred C' x i E C) = img C) ↔ ∀ C ∈ held (G := Gs ρ W) i, C ≠ C' → Common.image A (E C) = img C := by
  refine forall₂_congr fun C hC => ⟨fun a n => by rwa [starred_other n] at a, fun a => ?_⟩
  by_cases n : C = C'
  · subst n
    have : i ∉ C.1 := by simpa using (List.mem_filter.1 hC).2
    rw [starred, if_neg this, update_self, e]
  · rw [starred_other n, a n]
end Rime.Estimates.Shown

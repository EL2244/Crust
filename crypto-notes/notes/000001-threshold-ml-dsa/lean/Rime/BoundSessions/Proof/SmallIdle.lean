import Rime.BoundSessions.Proof.Bound.SmallIdle
import Rime.BoundSessions.Proof.Sessions.SmallIdle
import Rime.BoundSessions.Statement.QuantumNumber
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound.Idle
export Rime.Bound.Idle (Any Only hardBox ideal_only junk run_quiet sound world)
end Rime.BoundSessions.Bound.Idle
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
open Rime.BoundSessions.Bound.Idle
theorem loose_only {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f r) (k) :
    Only (fun _ => False) Any ((loosen ρ W).run ((toDealt (Sg ρ W) C' ld r).run fun _ => .ret f) k) :=
  run_quiet (P := (· = ([], [], [], []))) (loosen ρ W) Any k trivial (dealt_only (T := Sg ρ W) C' ld r f) fun _ _ _ _ => trivial
theorem hardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld f c) : HardMasked C' ld c (fun _ => .ret f) 0 0 := by
  refine ⟨hardKey (T := Sg ρ W) C' ld f c, fun r _ => ?_⟩
  have h := loose_only C' ld f r
  generalize (loosen ρ W).run _ = B at h ⊢
  have h' := sums_only C' (B := B) h
  generalize (Share.toSums C').run B = D at h' ⊢
  exact hardBox _ _ (ideal_only C' (B := D) h')
theorem idle : Idle := by
  have h : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by simp
  exact ⟨rows[1], by simp, rfl, rfl, world, ⟨({1} : Finset (Fin 3)), rfl⟩, (0 : Fin 3), still (junk _ (0, [], [])), rfl,
    ⟨h, subset_rfl, by decide, by show 2 ^ 24 ≤ _; norm_num, sound⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Idle.keeps _, if_pos (by decide),
    hardMasked _ _ _⟩
end Rime.BoundSessions.Bound

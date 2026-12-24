import Rime.BoundSessions.Proof.KeyGeneration.ShellRunAct
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (zip_self)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i j : Party G}
theorem zip_mapM (l : List α) (f : α → β) (F : α × β → W T ι) :
    (l.zip (l.map f)).mapM F = l.mapM fun a => F (a, f a) := by
  rw [List.zip_map_right, zip_self, List.map_map, List.mapM_map]; rfl
theorem wr_loop {f : ι → W T α} {v : ι → α} (st : List ι → Box' T) (l pre : List ι)
    (h : ∀ p a q, pre ++ l = p ++ a :: q → wr g C' ld (f a) (st p) = some (v a, st (p ++ [a]))) :
    wr g C' ld (l.mapM f) (st pre) = some (l.map v, st (pre ++ l)) := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih => rw [List.mapM_cons, wr_then (h pre a l rfl), wr_then (ih _ (by simpa using h))]; simp
end Rime.BoundSessions.Keygen.Shell.On

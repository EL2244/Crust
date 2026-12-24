import Rime.BoundSessions.Proof.Agreement.KeyDrawKeyed
import Rime.BoundSessions.Proof.KeyGeneration.RoleOne
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Tags core cp_weak fresh tabled)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (ask_low lawOf seen_empty stays_of through)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple.One
export Rime.BoundSessions.Keygen.Couple.One (Rel cq_pub moves right')
end Rime.BoundSessions.Agreement.Keygen.Couple.One
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple.One
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} (e : Tags G)
variable (s : Box' T)
theorem worth_le' (c : Event) (B : Caller T) : worth₂ C' ld c 2 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B ≤
    worth₂ C' ld c 2 (right' e true) (right' e false) (fun _ => none, (), fun _ => none) B := by
  have := worth_le c (C' := C') (ld := ld) (lv := 2) (lv' := 2) (h := tabled (lawOf T)) (k := tabled (lawOf T)) (h' := right' e true) (k' := right' e false)
    (fun _ => True) (fun _ _ => trivial) (fun s => Rel (core s)) (fun _ => 0) (t₀ := fun _ => none) (t₀' := (fun _ => none, (), fun _ => none)) (d := 0)
    (fun x => ⟨⟨trivial, trivial, fun m j => by simp [core, fresh] at j, fun z _ => (seen_empty z).symm, fun m V i => by simp [core, fresh] at i,
      fun m _ => ⟨fun _ => rfl, seen_empty _⟩⟩, le_rfl⟩)
    (fun s z => by rw [ask_low C' ld (by omega)]; exact cq_pub e _ z) (fun s y => cq_pub e _ _)
    (fun s x n _ _ => stays_of (cp_weak (moves e s x n) (fun _ _ r => r) fun _ _ _ r => ⟨r, le_rfl⟩)) B
  rwa [add_zero] at this
end Rime.BoundSessions.Agreement.Keygen.Couple.One

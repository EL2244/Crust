import MoulinTables.Proof.Engine.Digest.Three.Defs

/-! # Digests in three rounds: counts of the adversary's own moves -/
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Function Classical SeedEngine Opened Common.Prog
open _root_.MoulinTables.Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L} {α : Type}

/-- A mark on the moves of the game on layers, read on the moves of the game on digests. -/
def pull (o : Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x} → Bool) : Step L → Bool
  | .inl z => o (.inl z) | .inr (.inl x) => o (.inr ⟨x.1, x.2.1⟩) | .inr (.inr _) => false
theorem of_plain {o : Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x} → Bool} {P : G.Player α} {n : ℕ} (h : (G.plain P).Calls o n) : P.Calls (pull o) n := by
  induction P generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with z | x | z
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩, ⟨Nat.zero_le _, fun r => ih r (h r)⟩]

end MoulinTables.Run.Hashing

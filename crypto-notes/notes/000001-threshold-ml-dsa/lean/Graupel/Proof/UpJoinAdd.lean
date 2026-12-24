import Graupel.Proof.UpJoinSend
open Common
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function
open Graupel.Proof.Sign (Engine Caps Name raised)
variable {E : Engine} {S : Setup E} {i : Fin 56}
  {j k : Party}

theorem raised_add (a b : Vec 5 Fq) : raised (a + b) = raised a + raised b := funext fun i => by
  simp only [raised, Pi.add_apply]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, ← mul_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

theorem mem_cells {M : Moment} {o : Use} {c : Draws} (m : c ∈ cells S M o) : ∃ k ∈ M.set \ S.bad, c = (M.who k, M.τ.2, o) := by
  obtain ⟨b, e⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
  exact ⟨_, orderEmbOfFin_mem _ rfl b, e.symm⟩
end Graupel.Proof.Up.Ground

-- Counterpart under static corruption: `MoulinHelped.Proof.TopCallsFirst`.
import MoulinHelped.Adaptive.Static.Proof.TopCallsSim
open MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_add calls_le calls_sample calls_call calls_each calls_pure)
variable {G : Setup}

section
variable {e : MoulinMajority.IdealSigner.Call → Bool} {B : ℕ} (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb
theorem calls_first (w : World G) (a : PrepRun G) (κ : PrepResult G) (ha : a.transcript.task.Ok) :
    Law.Calls e (firstCommit w a κ) (8 * B) := by
  obtain ⟨-, -, -, hk⟩ := ha
  unfold firstCommit
  dsimp only
  split
  · refine calls_le (n := 0) (m := 8 * B) (calls_sample _) (fun x => ?_) (by omega)
    split
    · next ρ heq =>
      refine Law.calls_mono (n := B + (B + (B + (B + (B + 0))))) ?_ (by omega)
      refine calls_add (calls_call _ (hb _ rfl)) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      trivial
    · next S key K heq =>
      rw [heq] at hk
      obtain ⟨K, k, w'⟩ := K
      obtain ⟨-, hK, -⟩ := hk
      refine calls_le (n := 0) (m := 8 * B) (calls_sample _) (fun _ => ?_) (by omega)
      refine calls_le (m := 0) (calls_each fun b => Law.calls_map.2 (calls_under hb _ _))
        (fun _ => trivial) ?_
      have : K / 4 ≤ 8 := by omega
      have := Nat.mul_le_mul_right B this
      dsimp only
      omega
    · trivial
  · exact calls_pure _
end
end MoulinHelped.Adaptive

import Refine.Rime87.Statement.Game
import Refine.Rime87.Proof.CombineModel
import Refine.Rime87.Proof.GameDraws
/-! # What FIPS 204's Verify accepts, the model's judge reads -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
open Classical Common Fips204 Refine.Mldsa Shared.Games

variable [Form]
theorem judged : Judged := by
  intro φ ρ κ O g ctx msg sig hA acc
  have ex : Standard.Expanded (xof O) g.pk := Fips204.Mldsa87.expanded_iff.2 (hA.trans (funext fun r => funext fun s => by
    refine congrArg (fun x => Wide.intt (Wide.rej x)) (funext fun i => ?_)
    show O.shake128 _ (0 + i) = O.shake128 _ i
    rw [Nat.zero_add, show spotBytes (g.rho, r, s) = g.rho.bytes ++ integerToBytes s 1 ++ integerToBytes r 1 by simp [spotBytes, integerToBytes]]
    rfl))
  obtain ⟨hc, x, hx⟩ := Fips204.Mldsa87.sound (xof O) used g.pk ctx msg sig ex (by decide) (by decide) acc
  refine ⟨hc, ?_⟩
  unfold Standard.Returns at hx
  rcases e : Strong.sigDecode sig with _ | s
  · exact absurd ⟨x, hx⟩ (Fips204.Mldsa87.point_none _ _ _ e)
  have p := (Fips204.Mldsa87.point_some _ _ _ _ e).1 ⟨x, hx⟩
  simp only [pointOf, e, Option.elim_some, verify, recompute, digest, value_bind, value_pure, Combine.value_hash]
  rw [if_pos (by exact p)]; rfl
end Rime.Mldsa87.MaskedForm.Tie

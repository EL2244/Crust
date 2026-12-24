import Refine.Pingo.Proof.Bound.Ready
import Refine.Pingo.Proof.Bound.Roots
import Refine.Pingo.Proof.Bound.Commit
import Refine.Pingo.Proof.Bound.Reveal
import Refine.Pingo.Proof.Bound.Score
import Refine.Pingo.Proof.Bound.Prove
import Refine.Pingo.Proof.Bound.Answer
import Refine.Pingo.Proof.Bound.Rules
/-! # The calls of the bound form compute its steps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
theorem refines : Refines := by
  intro _ hw Γ key K O live hf hk hm
  refine ⟨fun ℓ p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
    Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val p s, name_step hw key (by exact hf) hk O live, ?_⟩
  rintro ℓ p s ⟨hℓ, h⟩
  have c : Ctx key.inner.val { K with blocks := ℓ.1, size := ℓ.2 } O live :=
    ⟨laws hw, hw, ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩,
      ⟨hm.toMeetsRest, hm.fix, hm.latent, hm.nonce⟩, hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩
  have g {x y} (h : Runs x y (Gave (Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val))) :
      Runs x y (Gave fun p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
        Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val p s) := h.mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩
  exact ⟨fun x => ⟨g (start_step c h x), g (coins_step c h x), g (roots_step c h x), g (toss_step c h x), g (ready_step c h x),
      fun u => g (commit_step c h x u), fun a => g (reveal_step c h x a), g (score_step c h x), g (prove_step c h x), g (answer_step c h x),
      spec_mono (echo_step c h x) fun _ h => ⟨h.1, hℓ, h.2⟩⟩,
    fun b => ⟨spec_mono (ahead_step c h b) fun _ h => ⟨h.1, hℓ, h.2⟩, spec_mono (close_step c h b) fun _ h => ⟨hℓ, h⟩⟩, due_step c h⟩

end Bound
end Refine.Pingo

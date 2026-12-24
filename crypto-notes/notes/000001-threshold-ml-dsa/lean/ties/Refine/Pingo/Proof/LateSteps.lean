import Refine.Pingo.Proof.LateSteps.Roots
import Refine.Pingo.Proof.LateSteps.Commit
import Refine.Pingo.Proof.LateSteps.Prove
import Refine.Pingo.Proof.LateSteps.Answer
import Refine.Pingo.Proof.LateSteps.Name
/-! # The calls of form 3 compute its steps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
attribute [local instance] kind
theorem refines : Refines := by
  intro _ hw Γ key K O D live hf hk hm d
  refine ⟨fun ℓ p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
    StandsAt { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val p s, name_step hw key hf hk O live, ?_⟩
  rintro ℓ p s w ⟨hℓ, h⟩
  let _ : Wait := ⟨w⟩
  replace h : Bound.Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val p s := h
  have c : Ctx key.inner.val { K with blocks := ℓ.1, size := ℓ.2 } O live :=
    ⟨laws hw, hw, ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩,
      ⟨hm.toMeetsRest, hm.fix, hm.latent, hm.nonce⟩, hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩
  have g (v) {x y} (h : Runs x y (Bound.Gave (@Bound.Stands Γ kind { K with blocks := ℓ.1, size := ℓ.2 } O live ⟨v⟩ key.inner.val))) :
      Runs x (keeps v y) (Gave fun p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
        StandsAt { K with blocks := ℓ.1, size := ℓ.2 } O live key.inner.val p s) := by
    rcases y with _ | y
    · exact h
    · exact spec_mono h fun _ h => ⟨h.1, hℓ, h.2⟩
  exact ⟨fun x => ⟨g none (Bound.start_step c h x), g none (Bound.coins_step c h x), g none (roots_step c d h x), g none (Bound.toss_step c h x),
      (ready_step c d h x).mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩, spec_mono (echo_step c d h x) fun _ h => ⟨h.1, hℓ, h.2⟩,
      fun u => g w (commit_step c d h x u), fun a => g w (Bound.reveal_step c h x a), g w (Bound.score_step c h x), g w (prove_step c d h x),
      g w (answer_step c d h x)⟩,
    fun b => ⟨spec_mono (ahead_step c d h b) fun _ h => ⟨h.1, hℓ, h.2⟩, spec_mono (Bound.close_step c h b) fun _ h => ⟨hℓ, h⟩⟩, Bound.due_step c h⟩

end Late
end Refine.Pingo

import Common.Hops.Proof.Eval
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Rime.Live (Goes onGame fine fine_ne)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
theorem mem_under {G : Setting} {log : List (Dig × Party G × Note G)} {gid e} : e ∈ under log gid ↔ (gid, e) ∈ log := by
  simp only [under, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨x, ⟨h, a⟩, b⟩ => by rw [← a, ← b]; exact h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
theorem eval_ev {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V α} (n : NoDraw p) : Hop.eval g p = Rime.Live.ev g p := by
  have := Rime.Live.ev_mem g p
  rw [fixed_eval g n, PMF.mem_support_pure_iff] at this; exact this.symm
end Rime.Estimates.Recorded

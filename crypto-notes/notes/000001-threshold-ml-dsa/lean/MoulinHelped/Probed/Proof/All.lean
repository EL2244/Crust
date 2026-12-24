import MoulinHelped.Probed.Proof.Top
import MoulinHelped.Probed.Proof.Gap
import MoulinHelped.Probed.Proof.Links
import MoulinHelped.Probed.Proof.Tags
import MoulinHelped.Probed.Proof.Wides
import MoulinHelped.Probed.Proof.Veils
import MoulinHelped.Probed.Proof.BoxPads
/-! # The key-only bound for the game with tests -/
noncomputable section
namespace MoulinHelped
open Common
open Moulin.Proof.Chain (eCell)
theorem stepsP : StepsP := ⟨handsSplitP, Gap.briefsP_of Brief.padsP Brief.veilsP, tagsP, widesP, sumsP, linksP⟩
theorem KeyOnly.wins_ofTested {G : Setup} (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64)
    (hM₀ : M ≤ 2 ^ 125) (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) {P : ℕ}
    (hP : ∀ i, Law.Calls Move.isPeek (A i) P) {e : ℝ}
    (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    KeyOnly.WinsTested G A P e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) :=
  KeyOnly.wins_from stepsP ok hR hB hN hM₀ A v hv hM hP he small
theorem peeks_le {G : Setup} {α : Type} (p : Prog (Move G) Move.Reply α) : ∀ M, Law.Calls (!Move.isOra ·) p M → Law.Calls Move.isPeek p M := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun M h b hb => ih b M (h b hb)
  | ask x k ih =>
    intro M h
    have l : (Move.isPeek x).toNat ≤ (!Move.isOra x).toNat := by
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | exact Nat.zero_le _ | exact le_rfl
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le_sub_left l _)⟩
theorem KeyOnly.wins_ofProbed {G : Setup} (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64)
    (hM₀ : M ≤ 2 ^ 125) (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) {e : ℝ}
    (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    KeyOnly.WinsProbed G A M e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := fun all => by
  have w := KeyOnly.wins_ofTested ok hR hB hN hM₀ A v hv hM (fun i => peeks_le _ M (hM i)) he small all
  have l : KeyOnly.boundTested G all A M e ≤ KeyOnly.boundProbed G all A M e :=
    add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by norm_num)) le_rfl
  exact ⟨w.1.trans l, w.2.trans (add_le_add l le_rfl)⟩
end MoulinHelped

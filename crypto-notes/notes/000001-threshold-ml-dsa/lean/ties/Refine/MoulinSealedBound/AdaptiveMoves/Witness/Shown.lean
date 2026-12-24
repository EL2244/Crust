import Refine.MoulinSealedBound.AdaptiveMoves.Witness.MoreStatement
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Network
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Roomy
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Shown
/-! # A KEM that shows its secrets gives the key that the code makes -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready born handed bornParts hashAt Apart Chosen Unfailing Shifted six relaying acting Heard Shows spying)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals curve)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table Task)
open MoulinMajority.Adaptive.Sessions (types)
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora Finds)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (later bytesIn turn)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem}

theorem sent_later (hG : Ready G) {y : List Bytes} (hy : y.length ≤ 9 ∧ ∀ u ∈ y, u.length ≤ 300) {x : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Round G} (hx : ∀ i, (bytesIn (x.2 i)).length ≤ 64) : ∀ n, Sent (later T K y x n) fun z => n = 0 → z = x
  | 0 => fun _ => rfl
  | n + 1 => (sent_later hG hy hx n).bind fun z u => (sent_turn hG (.inl rfl) hy born_none 0 (n + 1) z fun e => u (by omega) ▸ hx).mono fun _ _ => nofun
attribute [local irreducible] MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.later MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.turn in
theorem sent_spying (hG : Ready G) : Sent (spying T K (G := G)) fun _ => True := by
  refine (Sent.each (P := fun _ _ => True) fun _ => by exact ⟨rfl, fun _ _ => trivial⟩).bind fun _ _ => (sent_cohort 0).bind fun u hu => ?_
  have y := born_short hG hu
  exact (sent_turn hG (.inl rfl) y born_none 0 0 _ (by omega)).bind fun x hx => (sent_later hG y (hx rfl) 28).bind fun _ _ => (Sent.seen _).bind fun _ _ => (Sent.seen _).bind fun _ _ => trivial
theorem kemShown_holds : KemShown := by
  refine ⟨fun wide => ⟨_, _, _, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.twin_ready, suits_twin wide, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.kemShown.1⟩, fun G hG g s B hs hb => ?_⟩
  obtain ⟨A, key, sh, run⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.kemShown.2 G hG g s B hs hb
  refine ⟨A, key, sh, fun T X hT k e S h x ch ap un => ?_⟩
  obtain ⟨z, mz, fl, n, won⟩ := run T X.K hT.even k _ S h x ch ap un
  obtain ⟨-, w, mw, b⟩ := drives (sent_spying hG) (begins hT S h x) mz n
  exact ⟨w, mw, b.sound, b.fallen.trans fl, by rw [reads_exposed _ w.read (asRead z) b.log b.records]; exact won⟩
end Refine.MoulinSealedBound.AdaptiveMoves

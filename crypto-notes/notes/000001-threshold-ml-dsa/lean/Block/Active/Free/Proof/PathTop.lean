import Block.Active.Free.Proof.PathScreen
import Block.Active.Free.Proof.PathCounts
import Block.Active.Free.Proof.Couple
/-! # The paths pass to the game with no command -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : MoulinBlock.EngineWire.Limits} {n : ℕ}
theorem signed_cut (a : Session τ × Request τ) (u) (w : Log (heard Q T L n).onBoard) (h : High u w) :
    logged (signed _) a (cutLog w) = logged (signed _) a w := by
  have pair {i k t y} (nc : ∀ c old, t ≠ .other (.coin c old)) : (cutLog w).Started i k t ∧ (cutLog w).Noted i k y ↔ w.Started i k t ∧ w.Noted i k y :=
    ⟨fun q => ⟨(started_cut.1 q.1).1, (noted_cut.1 q.2).1⟩, fun q => ⟨(h.started nc).2 q.1, noted_cut.2 ⟨q.2, h.low q.1 nc⟩⟩⟩
  have born : (cutLog w).Born a.2.share ↔ w.Born a.2.share := or_congr_right (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists₂_congr fun _ _ => pair nofun)
  have ans (c r) : (cutLog w).Answered c r ↔ w.Answered c r := exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => pair nofun
  simp only [logged, onLog, signed, born, ans, corrupt_cut, h.started (t := .coordinate a.2) nofun]
  split_ifs with s
  swap; · rfl
  have low' := h.low s nofun
  have notes : (cutLog w).notes a.1.i a.1.run = w.notes a.1.i a.1.run := by
    simp only [Log.notes, cutLog]
    induction w.events with
    | nil => rfl
    | cons e l ih =>
      rw [List.filter_cons]
      split_ifs with q
      · rw [List.flatMap_cons, List.flatMap_cons, ih]
      · rw [List.flatMap_cons, ih]
        rcases e with ⟨j, r, x, o, nt⟩ | _
        · dsimp only
          rw [if_neg fun c => q (by simpa [low, c.2] using low')]; rfl
        · rfl
  simp only [Log.signed, notes]
theorem plays (hA : Accepts MoulinTracked.Signer.row (2 ^ 41) 0) : Plays := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf => by
  rw [same_of F₀ Ψ _ signed_cut, same_of F₀ Ψ _ early_cut]
  exact Keyed.Lone.both hA F₀ Ψ msg c ha hb hf
omit [Params] in
theorem passes : Passes := ⟨@plays .small (@Joined.Path.admitted .small).1, @plays .large (@Joined.Path.admitted .small).2⟩
end MoulinBlock.Active.Free

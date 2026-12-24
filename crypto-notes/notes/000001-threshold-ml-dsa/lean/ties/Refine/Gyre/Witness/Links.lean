import Refine.Gyre.Witness
/-! # The premise on link seeds can be met -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical

/-- Calls that answer by the oracles can also answer for the label of link seeds by each table. -/
def Links : Prop := ∀ (X : Ext) O t, Answers (X := X) O → ∃ Y : Ext, Answers (X := Y) O ∧ LinksBy Y t
/-- The calls `X`, with link seeds from the table `t`. -/
def linking (X : Ext) (t : Party.Input → Party.Seed) : Ext := { X with
  hash_link_seed := fun k a u v => give fun r => ∀ h, bytes r.val.val = List.ofFn (t ⟨bytes k.val ++ bytes a.val ++ bytes u.val ++ bytes v.val, h⟩) }
theorem links : Links := fun X O t h => by
  refine ⟨linking X t, @Answers.mk (linking X t) O
    (@Answers.digest X O h) (@Answers.view X O h) (@Answers.challenge X O h) (@Answers.linkKemSeed X O h)
    (@Answers.linkCoins X O h) (@Answers.batchSeed X O h) (@Answers.nonce X O h) (@Answers.spareSeed X O h)
    (@Answers.hedgeSeed X O h) (@Answers.hedge X O h) (@Answers.sessionSeed X O h) (@Answers.givePad X O h)
    (@Answers.signCoins X O h) (@Answers.dealtKey X O h) (@Answers.keyName X O h) (@Answers.spareCoins X O h)
    (@Answers.padHalf X O h) (@Answers.tagKey X O h) (@Answers.keyMask X O h) (@Answers.spareMask X O h)
    (@Answers.tag X O h) (@Answers.points X O h) (@Answers.pads X O h) (@Answers.kemBytes X O h)
    (@Answers.kemKey X O h) (@Answers.validKey X O h) (@Answers.encapsulate X O h) (@Answers.decapsulate X O h)
    (@Answers.verify X O h) (@Answers.sign X O h), fun k a u v l => ?_⟩
  obtain ⟨r, e⟩ := long (t ⟨_, l⟩)
  exact spec_mono (give_spec ⟨⟨r⟩, fun _ => e⟩) fun _ hr => hr l
end Refine.Gyre.Witness

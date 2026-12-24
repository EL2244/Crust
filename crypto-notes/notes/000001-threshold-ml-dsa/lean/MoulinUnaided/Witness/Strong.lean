import MoulinUnaided.Witness.Released
import MoulinUnaided.Proof.Strong.ToCore
import Common.Threshold.Proof.Hierarchy
/-! # The strong game can be won

The relay of the witness for late approval names its signature twice. It meets the premises of the strong bound and wins with a
positive chance. -/
noncomputable section
namespace MoulinUnaided.Witness.Strong
open Common Common.Threshold Moulin

def Meets : Prop := ∀ msg, let A := fun x => (fun f : Forgery τ => (f, f.sig)) <$> Late.early msg x
  MoulinUnaided.Strong.Within caps A 2 4 26 ∧ 0 < MoulinUnaided.Strong.forgery caps {1} A
theorem stronger : MoulinUnaided.Strong.Stronger := fun Q C A => by
  unfold Released.forgery MoulinUnaided.Strong.forgery Model.adv; rw [Model.game_map]
  exact Prog.Le.pr _ ((Released.model Q).game_le (fun f g => (Released.model Q).unreleased_le_strong _ 4 f g) A)
theorem meets : Meets := fun msg =>
  let ⟨⟨a, b, c, d, e⟩, pos, _⟩ := Late.separates msg
  ⟨⟨a, b, fun i => Law.calls_map.2 (c i), fun i => Law.calls_map.2 (d i), e⟩, pos.trans_le (stronger ..)⟩
end MoulinUnaided.Witness.Strong

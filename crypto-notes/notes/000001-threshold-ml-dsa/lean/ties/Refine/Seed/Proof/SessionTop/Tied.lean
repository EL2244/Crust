import Refine.Seed.Proof.SessionTop.Carries
import Refine.Seed.Proof.SessionTop.Rare

/-! # SessionTop: Tied, from Rare and the chance that two processes draw one key -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Finset Wrap
open _root_.Seed.Tree (prob prob_ne_top prob_mono)
open _root_.Seed.Session.Real (prob_share toReal_or)

theorem tied : Tied := by
  intro Pr α _ st G ok real 𝒜 q c D hc
  have hl : Laws G.base := ok.2.2.1
  have R := rare_bound Pr α st G ok real 𝒜 q c D hc
  set rep := fun (y : CDraws st G) cs c => (worldOf y cs).reply real c
  have play : ∀ E : α → (y : CDraws st G) → World y → Prop,
      cPlay real 𝒜 E = (prob rep 𝒜 fun a y cs => E a y (worldOf y cs)).toReal := fun E =>
    _root_.Seed.Tree.chance_list _ _ _
  rw [play] at R ⊢
  have col := (prob_share rep 𝒜 _).trans_le (meet_le (Ω := CDraws st G) (P := Party)
    (((Equiv.refl _).prodCongr (.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
      fun s => ((sig G false).keygen s).1)
  refine le_trans (ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono _ _ fun a y cs h => ?_))
    ((toReal_or ..).trans (add_le_add col R))
  by_cases ap : Apart st G (keysOf G y.2.1)
  · exact .inr ⟨h.resolve_right (not_not.2 ap), ap⟩
  · exact .inl fun i => ap fun π ρ u h1 h2 =>
      i ((joinKey_some (keyLen hl _) h1).trans (joinKey_some (keyLen hl _) h2).symm)

end Refine.Seed.SessionTop.Proof

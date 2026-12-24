import Gyre.Party.Bridge.Proof.DeliverAll
import Gyre.Party.Bridge.Proof.DeliverTop
import Gyre.Party.Bridge.Proof.DeliverStep
import Gyre.Party.Bridge.Proof.DeliverStart
import Gyre.Party.Bridge.Proof.DeliverTest
import Gyre.Party.Bridge.Proof.DeliverEnter
import Gyre.Party.Bridge.Proof.DeliverFactsProof
import Gyre.Party.Bridge.Proof.DeliverRunA
import Gyre.Band.Keyed.Main
/-! # A delivery from its messages, and the claim on the party on bytes -/
namespace Gyre.Party.Bridge

theorem delivers [Width] : Delivers := delivers_of (det_of deals (Test.tests_of (enters facts)) (Test.answered_of (enters facts)) (answers facts)
  (runs facts (enters facts)) attests steps)
theorem translatesFor (wide : Bool) : TranslatesFor wide := letI : Width := ⟨wide⟩; translates_from delivers
theorem countsFor (wide : Bool) : CountsFor wide := @counts ⟨wide⟩
theorem translates : Translates := translatesFor false
theorem countsNarrow : Counts := countsFor false
theorem unforgeable : Unforgeable := unforgeable_of Seeds.seeds translates countsNarrow Gyre.Keyed.Typed.Main.unforgeable
theorem wideUnforgeable : WideUnforgeable := by
  rintro p κ H E Ends enc₀ 𝒜 NG N Q a F G L ⟨h₀, hp, hc, hT, hr, hs, hb, h64, hQ, ha, hL⟩
  have s₁ := Seeds.seeds p κ H E Ends true NG N 𝒜 Q a hp.1 h64 fun k => ⟨(hb k).1, (hb k).2.1⟩
  have s₂ := translatesFor true p κ H E Ends 𝒜 NG N Q a F G hp hc hs hb
  have s₃ := (Band.Keyed.Main.unforgeable p (prims κ) enc enc₀ (mat E) H E (translator κ true H E Ends 𝒜) NG N _ _ L
    ⟨hp, hT, hr, enc_injective, h₀, (countsFor true p κ H E Ends 𝒜 Q a F G hp hb).1, hQ, ha⟩ hL).1
  exact s₁.trans (add_le_add_left (s₂.trans (add_le_add_left s₃ _)) _)
end Gyre.Party.Bridge

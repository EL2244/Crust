import Gyre.Party.Many.Proof.Encodes
/-! # The claim on bytes from its layers -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (mat suiteOf twins)
variable {wide p κ K dec enc₀ 𝒜 Q a F G L}

theorem Coded.blind (h : Coded wide p) : Records.Typed.Blind p := fun r x m => by
  rw [← Nat.pair_unpair r, ← Nat.pair_unpair r.unpair.1, ← Nat.pair_unpair r.unpair.1.unpair.1, h.2.2.2, h.2.2.2]
/-- The premises of the claim on typed inputs hold for the translator. -/
theorem Premises.fair (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) (hC : Counts wide) (H E Ends) :
    Records.Typed.Fair p (primitives p κ K) enc enc₀ (mat E) (suiteOf wide) H E (translator κ K wide H E Ends 𝒜) (callsOf p Q a F) (movesOf a G) := by
  obtain ⟨h₀, hc, hN, hr, hK, -, -, hb, -, hQ, ha, -⟩ := h
  exact ⟨hN, hr, hK, hc.1.trans (by norm_num), inferInstanceAs (Countable Bytes), inferInstanceAs (Countable Bytes), hc.blind, enc_injective, h₀,
    (hC p κ K H E Ends 𝒜 Q a F G hb).1, hQ, ha, le_rfl⟩
/-- From the game on bytes to the parties with typed inputs. -/
theorem Premises.down (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) (hS : Drawn.Seeds) (hT : Translates wide) (H E Ends NG N) :
    game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤
      Records.chance p.C False (Records.Typed.Givers.client enc (mat E) (suiteOf wide) H E NG N (translator κ K wide H E Ends 𝒜)) +
        twins (callsOf p Q a F) + alike p κ + ahead p κ K a + Drawn.guessed p K Q a := by
  obtain ⟨-, hc, -, -, -, hs, hd, hb, h64, -⟩ := h
  exact (hS p κ K H E Ends dec wide NG N 𝒜 Q a hc.2.1 h64 fun k => ⟨(hb k).1, (hb k).2.1⟩).trans
    (add_le_add_left (hT p κ K H E Ends dec 𝒜 NG N Q a F G hc hs hd hb) _)
/-- The party on bytes is unforgeable, from the drawn secrets, the translator, its counts and the claims on typed inputs. -/
theorem unforgeable_of (hS : Drawn.Seeds) (hT : ∀ wide, Translates wide) (hC : ∀ wide, Counts wide) (hU : Records.Typed.Givers.Unforgeable)
    (hW : Band.Records.Typed.Givers.Unforgeable) : Unforgeable := by
  refine fun p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L => ⟨fun h => ?_, fun h => ?_⟩
  · have s₁ := h.down hS (hT _) H E Ends NG N
    have s₂ := hU p (primitives p κ K) enc enc₀ (mat E) H E _ NG N _ _ L (h.fair (hC _) H E Ends) h.2.2.2.2.2.2.2.2.2.2.2
    refine (s₁.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left s₂ _) _) _) _)).trans_eq ?_
    simp only [bound, price, ideal, Band.Records.Typed.oracle, suiteOf, Bool.false_eq_true, if_false]
    ring
  · have s₁ := h.down hS (hT _) H E Ends NG N
    have s₂ := (hW p (primitives p κ K) enc enc₀ (mat E) H E _ NG N _ _ L (h.fair (hC _) H E Ends) h.2.2.2.2.2.2.2.2.2.2.2).1
    refine (s₁.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left s₂ _) _) _) _)).trans_eq ?_
    simp only [wideBound, price, ideal, suiteOf, if_true]
    ring
end Gyre.Party.Many

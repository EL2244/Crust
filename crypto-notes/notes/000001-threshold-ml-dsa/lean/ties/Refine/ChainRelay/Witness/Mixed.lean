import Refine.ChainRelay.Witness.Calm
/-! # A run with free and with priced answers, at 17 of 25 -/
namespace Refine.ChainRelay.Witness.Calm
open Aeneas Aeneas.Std chain_relay Spec

/-- The holder sends four lists. Eight validators announce the first and sixteen the others, and one peer asks for all
parts of each. -/
def both : List Event :=
  [5, 6, 7, 8].map (fun v => .broadcast 0 (list v)) ++
    [(5, 8), (6, 16), (7, 16), (8, 16)].flatMap (fun x => (List.range' 1 x.2).map fun i =>
      .receive 0 i (Message.announce (subject x.1) frame (digest x.1)).encode) ++
    [5, 6, 7, 8].map (fun v =>
      .receive 0 17 (Message.ask (digest v) (List.replicate 16 (byte 1)) (List.replicate 3 (byte 0))).encode) ++
    [.tick (10 ^ 9)]

/-- The first list is free, so the premise of Drawn fails at x = 8. Mixed counts the lists at the price of 8: the
credit pays for two of them and not for the third. -/
def Both : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf false) both out ∧
  (∀ t m k, Sent (conf false) both t m k → k.length ≤ 145) ∧
  (turns (conf false) both).map (fun t => (t.ask.peer, (t.bill (conf false)).map (fun b => (b.price, b.repeated)),
    t.dear (conf false) 8, t.parts (conf false))) =
    [(17, some (0, false), false, 136), (17, some (8, false), true, 136), (17, some (8, false), true, 136),
      (17, none, false, 0)]

set_option maxRecDepth 20000
theorem both_small : ∀ e ∈ both, e.Small := by decide +kernel
theorem both_calls : both.map (fun x => (call x).event) = both := by decide +kernel
theorem both_short : both.all (short (conf false) 145) = true := by decide +kernel
theorem mixed : Both := fun hw => by
  refine ⟨_, played hw false both both_small both_calls, lengths both_short, ?_⟩
  decide +kernel

end Refine.ChainRelay.Witness.Calm

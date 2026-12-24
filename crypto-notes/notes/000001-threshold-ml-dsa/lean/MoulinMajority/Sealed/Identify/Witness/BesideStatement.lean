import MoulinMajority.Sealed.Identify.Complete
/-! # Cheaters that answer by the kind of input

These cheaters make no move. Each corrupt party says the nonce 0 at the start, and a fixed word for each kind of input.

Limits. Runs beside these cheaters meet the budget with no copy and no other session. The premises below bound neither the calls of the set-up nor
the caps on keys and runs, so they show no bound below 1. In the proofs the set-up keeps one key that is fixed in advance. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Common
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V : Type}

/-- The words of corrupt parties on the reply to round 1, on a later reply, on handed tags and on End. -/
structure Words (G : Setup) where (deal reply handed stop : Party G → Word G)
def Words.say (W : Words G) (v : Seen G V) (j : Party G) : Word G := match v.given j with
  | none => .nonce 0 | some (.first ..) => W.deal j | some (.reply ..) => W.reply j | some (.handed _) => W.handed j | some .stop => W.stop j | _ => .nothing
/-- The answer a with these words. -/
def beside (D : Form G V) (a : Answer G) (W : Words G) : Cheaters D where
  σ := Unit
  first _ := ()
  act x s := pure ({ a with said := W.say x.2 }, s)
  apart _ _ := trivial
/-- The premises of Identify/Statement and Identify/Complete hold for one batch beside all such cheaters, with 2^18 calls and 512 steps. -/
def Premises (D : Form G V) (dec : Reader G) (a : Answer G) : Prop := G.Ok ∧ (∃ n₀ M₀ S₀, Room D.driver n₀ M₀ S₀ 512) ∧ Reads D dec ∧ Reported D ∧ ∀ W,
  ((∀ z, Law.Calls Threshold.Move.isOracle ((beside D a W).joined dec 1 z) (2 ^ 18)) ∧ Common.Sends Threshold.Move.isOracle ((beside D a W).joined dec 1) 512) ∧
    (∀ z, Law.Calls marked ((beside D a W).opened dec 1 z) (2 ^ 18)) ∧ Common.Sends marked ((beside D a W).opened dec 1) 512
end MoulinMajority.Sealed.Identify

import Ml87.Common.OracleGames.Statement.TellBase
-- A copy of `Common.OracleGames.Statement.TellPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A host with no coin between a player with flagged calls and a game -/
noncomputable section
variable {Q Q' M α : Type} {R : Q → Type} {R' : Q' → Type}
namespace Common.AheadTree
/-- The program has no coin. -/
def NoCoin : Coin.Prog Q R α → Prop
  | .ret _ => True
  | .coin .. => False
  | .ask _ k => ∀ r, NoCoin (k r)
end Common.AheadTree
namespace Common.Tell
open Classical AheadTree
/-- A program with the flag b on each call. -/
def flagged (b : Bool) : Coin.Prog Q R α → Player R α
  | .ret a => .ret a
  | .coin n k => .draw (unif (Fin (n + 1))) fun i => flagged b (k i)
  | .ask x k => .ask (b, x) fun r => flagged b (k r)
/-- The player D behind the host an, which passes an ask on as an ask and keeps its state there. -/
def via (o : Q → Bool) (an : (x : Q) → M → Coin.Prog Q' R' (R x × M)) (D : Player R α) (m : M) : Player R' (α × M) :=
  D.serve (fun c m => if asks o c then (fun r => (r.1, m)) <$> flagged true (an c.2 m) else flagged false (an c.2 m)) m
/-- The host has no coin, and it answers a call of an oracle by at most one call of an oracle below. -/
def Passes (o : Q → Bool) (o' : Q' → Bool) (an : (x : Q) → M → Coin.Prog Q' R' (R x × M)) : Prop :=
  ∀ x m, NoCoin (an x m) ∧ (o x → Plain o' (an x m) 1)
end Common.Tell

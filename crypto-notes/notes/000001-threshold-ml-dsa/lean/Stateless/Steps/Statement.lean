import Stateless.Steps.Statement.Completes
/-! # Steps 1 to 5 of the stateless signer: the statement

* `Statement.Adder`: the adder on a plan for one coordinate, and its claims `Ordered`, `Computes`, `DealerFixed`, `OpenerFixed`, `Counts`.
* `Statement.Party`: an honest party as a function of one request, with views, links, proofs and facts.
* `Statement.Game`: the real game, the simulator into `Stateless.Sessions`, the claims `Realizes`, `AsksFew` and `StaysInReach`, and
  Theorem 1 under five conditions on the count of attempts (`Unique65`, `UniqueTail65`, `UniqueReach65`, `UniqueLabels65`, `UniqueAll65`).
* `Statement.Completes`: the rounds of an honest session give the true roundings (`Completes`), and two sessions through the game's host
  give a signature (`HonestRunSigns`). -/

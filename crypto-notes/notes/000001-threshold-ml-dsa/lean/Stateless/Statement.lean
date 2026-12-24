import Stateless.Statement.Attempt
import Stateless.Statement.Listed
import Stateless.Statement.Sessions
import Stateless.Statement.Completes
/-! # Four parties, no state: the statements

A signer for ML-DSA-65 among four parties, one of them corrupt, whose parties keep no record and give one stock signature
for each message. `Statement.Attempt` holds one attempt, as an instance of the generic core `Wrapped`.
`Statement.Listed` reduces the game of the values that sessions can show to the strong unforgeability of the stock signer and
decision MLWE at the masks' distribution. `Statement.Sessions` holds the sessions after their rounding, with tags and facts,
and shows that they give the adversary these values alone. `Statement.Completes` says that honest sessions sign.

What is stated here is Theorem 1 of proofs/stateless-four.md, with its Lemma 5 for steps 6 to 9. Steps 1 to 5 of a session, secret and
authentic links, cookies, the PRF and key generation are ideal. So the threshold of two honest answers, and the safety of
steps 1 to 5 under copies, resets and false views, are assumed. `Sessions.Unique` and `Sessions.Unique65` (on ML-DSA-65's own
MLWE instance) count only runs that settle at most `N` attempts; `Sessions.UniqueTail` and `Sessions.UniqueAll`, with their
forms `UniqueTail65` and `UniqueAll65` on that instance, remove this condition. Progress (Theorem 2), adaptive corruption, the beacon and the release at a quorum are not stated.

Names from other files: `simulated` and `probe` (`Wrapped/Statement`), `asks` and `kappa` (`Gyre/Online/Statement`),
`signature`, `index` and `stockOn` (`Nunatak/Statement`), `simulate` (`LowerBounds/Exact/Statement`) and `fine`
(`Common/Regularity/Statement`). -/

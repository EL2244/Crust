import HelpedWhiteout.Statement.Grid
import HelpedWhiteout.Statement.Rounded
import HelpedWhiteout.Statement.Sums
/-! # Helped Whiteout: absent holders lend their noise

A dealer shares an ML-DSA-65 key among `N` holders. All makers of a batch draw pieces of each nonce ahead, and `T` or more of them answer
once the message is known. Nothing is rejected on a secret, so each signature leaks a little, and one merged ledger bounds the leak.

The order of reading:
- `Book`: the public states, disks and ledgers as a machine, the premise on disks, and the count (`Counts`, `Shares`, `Knows`, `Caught`).
- `Game`: the parties' steps, the oracles, the dealer and the win.
- `Sums`: pads, corrections and masks show one sum, and shares hide the key.
- `Nonces`: early images and hints within a budget, as a game on vectors with its reduction to ML-DSA-65's MLWE.
- `Sessions`: the honest parties' sessions, the simulator, and the reductions to MLWE and SelfTargetMSIS.
- `Bound`, `Rows`: the reductions for the whole game, the bound, and the bound in numbers.
- `Quantum`: the same for quantum adversaries, and the reductions as quantum programs.
- `Grid`: the reduction to MLWE as a program that draws integers.
- `Rounded`: the row with the longer life, on MLWE with a rounded secret (rung 3), for classical adversaries.

The proof splits off two signatures at one point, collisions and repeated nonces, hides the pair keys and stops at guessed tags. What is
left is a win in the sessions, where the count holds. There it hides openings, replaces corrections and responses by uniform values,
passes to exact Gaussians, sets `H` at the point of each complete request, and hands all nonces to the game on vectors.
Corruption is static, and the key comes from a dealer. The bounds cover runs in which at most `g = 2 m - N - f - 1` honest disks
are set back, or recover at a time (`Operated`), so a group needs `2 m > N + f`.
Pass rates, the verifier's limit of 55 hint bits in honest runs, lives and bytes are not claimed.

Words. A *maker* draws a *piece* of each nonce of a *batch*, and a batch has *places*, one for each nonce. An *order* is what the coordinator
sends to have a batch dealt. A *signer* commits to its piece in
a *token*, and an *opening* is the seed of that commitment. A *helper* sends a *correction*, its piece less one *pad* for each signer. A
*request* names a place and a message. A signer *binds* it at Reveal, and it is *complete* once all honest signers of the batch have. The
*load* of a challenge `c` at a root `ζ` bounds `|c(ζ)|²`, and the *peak* is the largest load that is answered. A *ledger* sums loads and lists
the open batches as *triples*. A *line* is a chain of states of one disk, each written on the one before. A *cell* is one input of a random
function. An *early image* is the image of a nonce that is shown before its challenge is known. A *hint* is `c s + r`, as in Hint-MLWE, and
the verifier's hint bits are named so. In the game, `desk` runs the public steps and `vault` the secret parts, and `front` turns an
adversary into a caller of the sessions. `Lined` is the premise on disks, and `Tended` says that an operator kept one of its two rules. -/

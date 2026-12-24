# Theorems of this folder

Design or topic: Majority Gyre, Gyre on a log.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unforgeable`](Main.lean#L19) | [`Unforgeable`](Statement.lean#L307) | On an ideal arithmetic black box, for every hash and ExpandA and one key generation, a forger gives one against stock ML-DSA-65 with t given and at least 6 passes, up to one MLWE term for each attempt that is given a message and a statistical loss whose size is a premise on ExpandA; the strong form counts each accepted attempt's signature as given. | 746 |
| [`prepares`](Main.lean#L12) | [`Prepares`](Statement.lean#L266) | A bijection on tapes and draws keeps every opening of the ten rounds and sets the hidden values, so a prepared attempt is a fresh draw given its openings. | 163 |
| [`generates`](Main.lean#L13) | [`Generates`](Statement.lean#L270) | Unless it is void, key generation gives ML-DSA-65's key distribution and a uniform seed, given its first two openings, and then opens the seed and all of t. | 106 |
| [`finishes`](Main.lean#L14) | [`Finishes`](Statement.lean#L274) | On a fresh draw the last openings and the signature are those of the online game. | 287 |
| [`signs`](Main.lean#L15) | [`Signs`](Statement.lean#L278) | Every signature that the circuits give passes the stock verifier in its algebraic form, whose SampleInBall reads at most 256 bytes and keeps a lighter challenge if they run out. | 409 |
| [`natural`](Main.lean#L16) | [`Natural`](Statement.lean#L294) | The circuits commute with every linear map that keeps 1, whatever values are opened. | 331 |
| [`reduces`](Main.lean#L17) | [`Reduces`](Statement.lean#L301) | The box game and the online game under the written reduction have the same chance of a forgery. | 555 |
| [`ten_rounds`](Witness/Tapes.lean#L43) |  | Witness: some tape gives a prepared attempt, after exactly ten rounds. | 130 |
| [`every_draw`](Witness/Tapes.lean#L47) |  | Witness: for one value of D, every draw is the hidden part of some tape. | 159 |
| [`signs_somewhere`](Witness/Tapes.lean#L58) |  | Witness: for every hash, matrix, short key and message some tape gives a signature, after ten rounds of preparation and three openings. | 309 |
| [`key_somewhere`](Witness/Tapes.lean#L81) |  | Witness: some tape gives a key. | 70 |
| [`played`](Witness/Play.lean#L59) |  | Witness: in one run of the box game a tape is disclosed and another attempt signs. | 397 |
| [`winnable`](Witness/Play.lean#L69) |  | Witness: an adversary with no bound on its work wins the box game with a positive chance. | 473 |
| [`natural_needs_one`](Witness/Controls.lean#L10) |  | Control: the circuits do not commute with the zero map, which does not keep 1. | 203 |
| [`peek_not_natural`](Witness/Controls.lean#L29) |  | Control: one circuit that branches on a held value fails to commute with the projection from a pair to its first entry, a linear map that keeps 1. | 19 |
| [`leaky_fails`](Witness/Controls.lean#L49) |  | Control: with one more opening, of a coefficient of the nonce, no bijection keeps the openings and sets the hidden values. | 162 |
| [`disclosed_late`](Witness/Controls.lean#L71) |  | Control: a tape disclosed after its message would show 8 c s1. | 200 |
| [`two_messages`](Witness/Controls.lean#L75) |  | Control: two messages on one attempt would show 8 c s1 - 8 c' s1. | 194 |
| [`seldom`](Main.lean#L18) | [`Seldom`](Statement.lean#L319) | Key generation is void with chance at most 2^-113, and an attempt with chance at most 2^-18. | 150 |
| [`zero_void`](Witness/Tapes.lean#L53) |  | Control: the zero tape of an attempt is void, so the chance of a void attempt is not zero. | 130 |
| [`numbers`](Witness/Numbers.lean#L8) |  | Witness: seven identities that the comments use, on the form of q, the divisor of a trit, the exponent of a cube root and the lengths of the tapes. | 3 |
| [`uniformExpand`](Corollary.lean#L22) | [`UniformExpand`](Corollary.lean#L13) | For a uniform ExpandA and N attempts that are given a message, the statistical loss from the box game to the stock signer with t given is at most N (2^-394 + 2^-299) in the mean, and N L 2^-25600 more in the strong game, for a stock signer with L >= 6 passes. | 733 |
| [`fromHighBits`](Corollary.lean#L39) | [`FromHighBits`](Corollary.lean#L29) | The reduction from the box game also reaches the game with t1 alone (ideal draws, L >= 6 passes) by n more signing requests, and adds the share of atypical keys (a premise for fixed functions), n 2^-512 and a term that is at most 2^-256 at n = 2^38. | 797 |

## Released

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unforgeable`](Released/Main.lean#L9) | [`Unforgeable`](Released/Statement.lean#L68) | For every hash and ExpandA and one key generation, a valid pair that no finished attempt of the box game gave breaks the stock signer's strong game (t given, L >= 6 passes, N calls), up to two ML-DSA-65 MLWE terms, 2^-299, L 2^-25600, 2^-13000 and a term of the matrix (a premise for a fixed ExpandA) for each attempt that is given a message. | 796 |
| [`reduces`](Released/Main.lean#L7) | [`Reduces`](Released/Statement.lean#L56) | A forger of the box game where only finished attempts count as given gives a forger of the online game with held masks that wins at least as often. | 578 |
| [`covers`](Released/Main.lean#L8) | [`Covers`](Released/Statement.lean#L60) | Every adversary wins the box game where only finished attempts count as given at least as often as the strong box game. | 487 |
| [`uniformExpand`](Released/Corollary.lean#L22) | [`UniformExpand`](Released/Corollary.lean#L13) | For a uniform ExpandA the term of the matrix is at most N 2^-394 in the mean, so the statistical loss is about N 2^-299. | 779 |
| [`fromHighBits`](Released/Corollary.lean#L43) | [`FromHighBits`](Released/Corollary.lean#L33) | With only finished attempts counted as given, the strong bound, MLWE terms included, holds against t1 alone (ideal draws, L >= 6 passes, N + n signer calls), and adds the share of atypical keys (a premise for fixed functions), n 2^-512 and cone n (at most 2^-256 at n = 2^38). | 846 |
| [`winnable`](Released/Witness.lean#L15) |  | Witness: the game can be won. | 474 |
| [`third_opening`](Released/Witness.lean#L29) |  | Control: a logged signature is not given after two openings, and is given after the third. | 388 |
| [`needed`](Released/Witness.lean#L85) |  | Control: an adversary that stops at the message and guesses wins more often than in the strong box game, so some added term is needed. | 505 |

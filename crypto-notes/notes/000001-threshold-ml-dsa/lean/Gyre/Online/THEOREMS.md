# Theorems of this folder

Design or topic: Majority Gyre, Gyre on a log.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unforgeable`](Main.lean#L15) | [`Unforgeable`](Statement.lean#L186) | For every hash and ExpandA, a forger of Gyre's online game (ideal preparation, N attempts) gives one of stock ML-DSA-65 on ideal draws (t given, L >= 6), up to N terms of its MLWE, N E min(1, 7/4 fine) + N 2^-299, and N L 2^-25600 in the strong form. | 535 |
| [`asksOnce'`](Main.lean#L18) | [`Asks`](Statement.lean#L194) | If a forger of Gyre's online game starts at most N attempts, the reduction to the stock signer asks for at most N signatures. | 405 |
| [`signs'`](Main.lean#L19) | [`Signs`](Statement.lean#L196) | For every hash, matrix and key with coefficients in [-4, 4], every accepted attempt gives a signature that the stock verifier accepts in its algebraic form, whose SampleInBall reads at most 256 bytes and keeps a lighter challenge if they run out. | 292 |
| [`oneLaw'`](Main.lean#L20) | [`OneLaw`](Statement.lean#L204) | For every hash, matrix and key with coefficients in [-4, 4], an accepted attempt shows what a stock pass that signs and fits shows, kappa times as likely. | 283 |
| [`small'`](Main.lean#L21) | [`Small`](Statement.lean#L211) | For a uniform matrix the mean of min(1, 7/4 fine) is at most 2^-394. | 25 |
| [`fromHighBits`](Corollary.lean#L25) | [`FromHighBits`](Corollary.lean#L15) | A forger of Gyre's online game gives one of stock ML-DSA-65 on ideal draws with t1 alone, which learns t0 from n more signatures; the loss of Gyre.Online.unforgeable grows by the share of atypical keys (a premise for fixed functions), cone n and n 2^-512. | 587 |
| [`asksHigh`](Corollary.lean#L36) | [`AsksHigh`](Corollary.lean#L33) | If a forger of Gyre's online game starts at most N attempts, the reduction to the stock game with t1 alone, which probes n times, asks for at most N + n signatures. | 444 |
| [`uniformExpand`](Corollary.lean#L53) | [`UniformExpand`](Corollary.lean#L46) | In the mean over a uniform ExpandA, on which the forger may depend, the online game's bound with t given holds with N 2^-394 + N 2^-299 beside the stock and MLWE terms, plus N L 2^-25600 in the strong game. | 522 |
| [`accepted`](Witness/Play.lean#L35) |  | Witness: for every hash, matrix, short key, D and message an accepted attempt has positive chance. | 230 |
| [`winnable`](Witness/Play.lean#L46) | [`Starts`](Statement.lean#L91) | Witness: for every hash and ExpandA the game can be won, by an unbounded forger that starts no attempt. | 343 |
| [`none_strays`](Witness/Controls.lean#L30) | [`Strays`](Witness/Controls.lean#L22) | Control twin: with the stated window and count, no accepted view strays from the stock set. | 267 |
| [`wider_below`](Witness/Controls.lean#L99) | [`Strays`](Witness/Controls.lean#L22) | Control: with the test's window widened by one below, under some hash, matrix and key an accepted view gives a signature that no stock pass gives. | 267 |
| [`wider_above`](Witness/Controls.lean#L100) | [`Strays`](Witness/Controls.lean#L22) | Control: with the test's window widened by one above, under some hash, matrix and key an accepted view gives a signature that no stock pass gives. | 267 |
| [`no_count`](Witness/Controls.lean#L108) | [`Strays`](Witness/Controls.lean#L22) | Control: with no count of hints in the test, under some hash, matrix and key an accepted view gives a signature that no stock pass gives. | 267 |
| [`oneCall`](Proof/OneCall.lean#L138) | [`OneCallBound`](Proof/OneCall.lean#L39) | For a short key, L >= 6 and any circuit whose accepted outcomes have kappa times the chance of a stock pass that signs and fits, these outcomes, with the rest from any failing law, score no more than one signer call on each test with values in [0, 1], up to min(1, 7/4 fine) + 2^-300 + G L 2^-25600, where G bounds the sum over signatures of what the test loses when the signature is shown. | 303 |
| [`one_pass`](Witness/OnePass.lean#L12) |  | Control for Common.LowBits.Mean: with a loop of one pass every key is atypical under every hash, so some lower bound on L is needed. | 290 |
| [`masks_flip`](Proof/RateAsk.lean#L100) |  | The masks (m, -m') have the distribution of a stock ML-DSA-65 key plus an independent written widening. | 18 |
| [`uniformView`](Proof/LawView.lean#L50) | [`UniformView`](Proof/Plan.lean#L62) | For every hash, matrix, key, D and message, with a uniform vector in place of A m - m' the view (w1, psi, psi') is uniform, and the challenge is the one that the hash gives at its w1. | 165 |

## Released

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`reduces`](Released/Main.lean#L6) | [`Reduces`](Released/Statement.lean#L75) | In the online game (ideal preparation) where only signatures whose mask was opened count as given, a forger with N attempts gives a forger of the strong online game, up to one ML-DSA-65 MLWE term for each attempt and N 2^-13000. | 406 |
| [`unforgeable`](Released/Main.lean#L7) | [`Unforgeable`](Released/Statement.lean#L82) | In the online game (ideal preparation), strong unforgeability on released signatures reduces to that of the stock ML-DSA-65 signer (t given, at least 6 passes), with two MLWE terms for each attempt and a statistical loss whose smallness is a premise for a fixed ExpandA. | 571 |
| [`winnable`](Released/Witness/Play.lean#L16) | [`Starts`](Released/Statement.lean#L35) | Witness: a forger with no bound on its work wins the game for sure. | 350 |
| [`needed`](Released/Witness/Play.lean#L34) | [`Starts`](Released/Statement.lean#L35) | Control: a forger that guesses an unopened mask wins more often than in the strong online game, so the strong online game alone does not bound it. | 381 |
| [`fromHighBits`](Released/Corollary.lean#L22) | [`FromHighBits`](Released/Corollary.lean#L13) | Strong forgery on released signatures in the online game reduces to the stock strong game with t1 alone (ideal draws, a loop of L >= 6 passes, N + n signing calls), up to two MLWE terms per attempt, statistical terms (premises on ExpandA and atypical keys), N 2^-299 for capped loops, N L 2^-25600, N 2^-13000 and terms under 2^-255 at n = 2^38. | 625 |
| [`replayed`](Released/Witness/Play.lean#L86) | [`Starts`](Released/Statement.lean#L35) | Witness: a forger that opens a mask and replays the signature gains nothing over the strong online game. | 381 |

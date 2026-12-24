# Theorems of this folder

Design or topic: Graupel.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`trueValues`](Main.lean#L7) | [`TrueValues`](Statement.lean#L142) | If the messages of a step read only earlier steps, there is exactly one list of true values. | 28 |
| [`oneTranscript`](Main.lean#L8) | [`OneTranscript`](Statement.lean#L145) | With unforged cookies, no hash collision, unforged tags that name sender, receiver and kind, equal messages from honest holders of a seed, messages that read taken values alone and at most f corruptions, honest parties send only true points and take only true values, in all three forms of opening, if no false claim passes its check. | 95 |
| [`checkedForm`](Main.lean#L9) | [`CheckedForm`](Statement.lean#L151) | With unforged tags and cookies, no hash collision, equal messages from honest holders of a seed, messages that read taken values alone, at most f corruptions and forms from a random oracle on the claim itself (not on a hash of it), a run with Q classical queries holds a false point or value with chance at most Q 2^-265.9, if true values are fixed before their forms are drawn. | 130 |
| [`decodes`](Main.lean#L10) | [`Decodes`](Statement.lean#L160) | With unforged tags and cookies, no hash collision, equal messages from honest holders of a seed, messages that read taken values alone, at most f corruptions, no false claim passing and a guard above 62 K + 2 for K pieces, a statistic or verdict that an honest party takes rounds, modulo 769^4 or 769, to the integer that the phases fit, given bounds on the error and the draws. | 103 |
| [`pointSplits`](Main.lean#L11) | [`PointSplits`](Statement.lean#L170) | A point is the point without one piece, plus that piece's message times a factor that is 0 for the parties who lack its seed. | 34 |
| [`takenIsOpened`](Main.lean#L12) | [`TakenIsOpened`](Statement.lean#L174) | With unforged tags and cookies, no hash collision, f at least 1, e + f + 1 at most N and all corrupt parties in one set of the family, a value is taken only after an honest party outside that set has sent its point or a linear image of it. | 87 |
| [`hiddenPiece`](Main.lean#L13) | [`HiddenPiece`](Statement.lean#L179) | With unforged tags and cookies, no hash collision, f at least 1, e + f + 1 at most N, messages that read taken values alone and all corrupt parties lacking one piece's seed, a run with true events is still a run when that piece's messages change at steps it has not opened (a comparison of runs, with no claim of secrecy). | 100 |
| [`gateIsTrue`](Main.lean#L14) | [`GateIsTrue`](Statement.lean#L186) | In a run with true events, a point leaves only at a step whose gate is open on true values. | 88 |
| [`quorum`](Main.lean#L15) | [`Quorum`](Statement.lean#L191) | With unforged tags and cookies, no hash collision, 2f below N and at most f corruptions, behind each value that is taken stand at least e + f + 1 parties that acted at its step or are corrupt, where e is the degree of the sharing. | 87 |
| [`noCheaperNoise`](Main.lean#L16) | [`NoCheaperNoise`](Statement.lean#L203) | If independent terms lie on polynomials of degree at most e, modulo a number whose prime factors exceed N, that vanish at the parties who lack them, and hide variance v along a direction from each set of f parties, their integer sum has variance at least v C(N, f)/C(e, f) along it. | 18 |
| [`moduli_large`](Witness/Scheme.lean#L18) | [`Large`](Statement.lean#L25) | Witness: the five real moduli have only primes above N, for N up to 128 and a prime guard above N. | 6 |
| [`guard_two`](Witness/Scheme.lean#L32) | [`Large`](Statement.lean#L25) | Control: with two pieces the least prime above 62 K + 2 is 127, which is too small for 127 parties. | 6 |
| [`reedSolomon_fixes`](Witness/Scheme.lean#L41) |  | Witness: any k slices of a Reed-Solomon code with k parts fix the vector. | 7 |
| [`attempt_covers`](Witness/Scheme.lean#L98) |  | Witness: for f at most e and e at most N, the family of all sets of e parties covers every set of at most f parties. | 45 |
| [`no_response`](Witness/Scheme.lean#L105) |  | Witness: under a gate on the verdict, in a run with true events whose true verdict rejects, no honest party sends a point of the response, of a check on it or of a slice. | 107 |
| [`ten_run`](Witness/Runs.lean#L50) |  | Witness: with three of ten parties corrupt, some run at the real moduli and lengths meets the premises on tags, true values and checks, and the parties take all five values of an accepted attempt. | 112 |
| [`one_query`](Witness/Runs.lean#L219) |  | Witness: at four parties, one query wins the game of the checked form with chance at least 16381^-19. | 145 |
| [`reflection`](Witness/Runs.lean#L93) |  | Control: if tags do not name sender and receiver, a party takes a false value with nobody corrupt. | 110 |
| [`merged_kinds`](Witness/Runs.lean#L255) |  | Control: if slices of points and slices of the sum share one kind of tag, a party takes a false commitment with nobody corrupt. | 116 |
| [`too_many`](Witness/Runs.lean#L105) |  | Control: at four parties and f = 1, a party can take a false value after two corruptions. | 113 |
| [`fixed_forms`](Witness/Runs.lean#L194) |  | Control: if the forms do not depend on the claim, a false commitment passes with nobody corrupt. | 113 |
| [`late_messages`](Witness/Runs.lean#L203) |  | Control: if the messages are picked after the forms for a claim are drawn, a false claim passes for all forms. | 117 |
| [`hidden_met`](Witness/Runs.lean#L285) |  | Witness: messages that differ at all steps after the coin meet the premises of hiddenPiece on a run that opens the coin. | 122 |
| [`opened_shows`](Witness/Runs.lean#L306) |  | Control: the point of a party outside the hidden set depends on the hidden message. | 108 |
| [`outside_corrupt`](Witness/Runs.lean#L317) |  | Control: if a corrupt party holds the seed of a piece, a value can be taken before any honest holder of that seed has sent its point. | 115 |
| [`own_point`](Witness/Runs.lean#L338) |  | Control: at f = 0 a value can be taken before any holder of a piece's seed has sent its point, since the taker's own point counts unsent. | 109 |
| [`edge_run`](Witness/Runs.lean#L143) |  | Witness: at four parties and any prime guard above 4, four draws at 28.5 from their centres meet all premises of decodes but the one on the guard, on a run in which all parties take the verdict. | 122 |
| [`small_guard`](Witness/Runs.lean#L159) |  | Control: with four pieces and the guard 227 a party takes a verdict 0 that decodes to 1. | 122 |
| [`noise_tight`](Witness/Noise.lean#L38) |  | Witness: at e = f and N up to 128, one independent sign for each set of f parties meets the premises of noCheaperNoise and reaches its bound. | 20 |
| [`ratios`](Witness/Noise.lean#L11) |  | The variance ratio C(N, f)/C(e, f) of seeded noise at N = 3f + 1 and e = f is 4, 21, 120, 715, 4368, 27132 and 1081575 for N = 4, 7, 10, 13, 16, 19 and 25. | 0 |
| [`high_degree`](Witness/Noise.lean#L62) |  | Control: on a polynomial of degree 4 in place of 1, one term is hidden from all four parties, and the lower bound on the variance of seeded noise fails. | 16 |
| [`dependent`](Witness/Noise.lean#L72) |  | Control: four signs from one coin cancel, so the lower bound on the variance of seeded noise fails without independence. | 16 |

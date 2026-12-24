# Theorems of this folder

Design or topic: Nilas, Glaze and Pingo at ML-DSA-87.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## ReadsOn

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`lifts`](ReadsOn/Main.lean#L8) | [`Lifts`](ReadsOn/Statement.lean#L39) | At ML-DSA-87: On random oracles, each run that agrees with a classical run of at most n calls of H up to an answer that is short (its 256 bytes do not suffice for SampleInBall) is won with at most n / 2^331 more, and with equal results the two chances differ by at most this. | 119 |
| [`liftsGames`](ReadsOn/Main.lean#L9) | [`LiftsGames`](ReadsOn/Statement.lean#L57) | At ML-DSA-87: For a game that answers an oracle call by at most k calls and makes at most n calls of H of its own, each game with states of its own whose other steps agree with it up to a short answer is won with at most the gain of a search at the rate 2^-331 more, by classical and quantum adversaries. | 357 |
| [`onward`](ReadsOn/Main.lean#L10) | [`Onward`](ReadsOn/Statement.lean#L70) | At ML-DSA-87: For each stream, the 256 bytes that stand for it are its first 256 if these suffice, and give the challenge that the standard's SampleInBall gives at any bound. | 84 |
| [`standard`](ReadsOn/Main.lean#L11) | [`Standard`](ReadsOn/Statement.lean#L76) | At ML-DSA-87: At the function whole X, the games' verifier accepts what Verify on bytes accepts at some bound on SampleInBall for a message that is not empty, and no more if SampleInBall ends, and a signer's commitment hash and challenge are the standard's. | 583 |
| [`instances`](ReadsOn/Main.lean#L12) | [`Instances`](ReadsOn/Statement.lean#L92) | At ML-DSA-87: The run and the game in which honest code reads on into any fixed later bytes agree with the first up to a short answer, and such code reads whole X. | 196 |
| [`problems`](ReadsOn/Main.lean#L13) | [`Problems`](ReadsOn/Statement.lean#L108) | At ML-DSA-87: SelfTargetMSIS, key-only forgery and EUF-CMA with SampleInBall on 256 bytes and with a challenger that reads on differ by 2^-331 for each classical call of H, for the same solver. | 432 |
| [`nests`](ReadsOn/Main.lean#L14) | [`Nests`](ReadsOn/Statement.lean#L116) | At ML-DSA-87: Agreement up to a short answer passes to sequences and to programs under hosts that agree. | 32 |
| [`marks`](ReadsOn/Main.lean#L15) | [`Marks`](ReadsOn/Statement.lean#L128) | At ML-DSA-87: Restates the two places of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 85 |
| [`sameChallenge`](ReadsOn/Main.lean#L16) | [`SameChallenge`](Counters/Ball.lean#L23) | At ML-DSA-87: At each bound the standard's SampleInBall gives the games' challenge, unless the answer is short at this bound or at 256 bytes. | 77 |
| [`seldom`](ReadsOn/Main.lean#L17) | [`Seldom`](Counters/Ball.lean#L27) | At ML-DSA-87: A uniform answer is short with chance at most 2^-331. | 73 |
| [`gain`](ReadsOn/Main.lean#L18) | [`Gain`](Counters/Ball.lean#L31) | The gain of a search is linear in classical calls, holds 4 d q times the rate for q quantum calls in d layers, and at the rate 2^-331 is under 2^-72 while each count is at most 2^128. | 30 |
| [`endsLate`](ReadsOn/Witness/Late.lean#L36) | [`EndsLate`](ReadsOn/Witness/Late.lean#L11) | At ML-DSA-87: On a written stream SampleInBall runs out at 256 bytes and ends at 316, and reading on changes the games' challenge. | 86 |
| [`needed`](ReadsOn/Witness/Late.lean#L43) | [`Needed`](ReadsOn/Witness/Late.lean#L15) | At ML-DSA-87: A run with chance 0 has a run that agrees with it up to a short answer and has more, so the term of the step is needed. | 126 |
| [`refuses`](ReadsOn/Witness/Late.lean#L51) | [`Refuses`](ReadsOn/Witness/Late.lean#L17) | At ML-DSA-87: Control: a run that wins on an answer that is not short does not agree with a run that loses there. | 94 |
| [`priced`](ReadsOn/Witness/Late.lean#L62) | [`Priced`](ReadsOn/Witness/Late.lean#L19) | At ML-DSA-87: The step prices a run with one call at 2^-331. | 117 |
| [`neededEach`](ReadsOn/Witness/Late.lean#L73) | [`NeededEach`](ReadsOn/Witness/Late.lean#L26) | At ML-DSA-87: The term is needed for a call in the first step, at a move and in the last step of a game. | 169 |
| [`sixty`](ReadsOn/Witness/Late.lean#L30) | [`Sixty`](ReadsOn/Witness/Late.lean#L28) | At ML-DSA-87: Control: a written answer that gives SampleInBall 49 places and no more is short. | 71 |

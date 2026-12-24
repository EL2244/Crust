# Theorems of this folder

Design or topic: Moulin: the shared circuit.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Acceptance

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`acceptance_public`](Acceptance/Main.lean#L6) | [`Public`](Statement/Acceptance.lean#L18) | The mean public chance of acceptance in the four-round form is at least 0.5885 and 0.5292 at the two rows. | 34 |
| [`acceptance_real`](Acceptance/Main.lean#L7) | [`Real`](Statement/Acceptance.lean#L20) | On uniform nonce bits, noise and mask, the real test accepts with chance at least 0.588 and 0.529 at the two rows, under each key that passes the key test and each filtered challenge fixed apart from the nonce. | 145 |

## Correct

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`lift_sums`](Correct/Main.lean#L5) | [`Lifts`](Statement/Correct.lean#L13) | If P = 2 g q Lambda + 1 and n shares sum to x modulo P, the lifted shares sum modulo q to an integer whose distance from x/(2 g) is at most n/2 plus the sizes of the summed dithers over P and of x/(2 g P). | 16 |
| [`lift_form`](Correct/Main.lean#L6) | [`LiftForm`](Statement/Correct.lean#L18) | Modulo q, a party's lifted value equals its dither plus a centred residue modulo P. | 14 |
| [`packing_adds`](Correct/Main.lean#L7) | [`Unpacks`](Statement/Correct.lean#L20) | Up to 128 packed commitments add with no carry. | 16 |
| [`rounded_pieces`](Correct/Main.lean#L8) | [`Buckets`](Statement/Correct.lean#L24) | A commitment that is the sum of n pieces, each rounded alone, lies within gamma_2 + 1 + 256 n of the centre of the high bits that are hashed. | 17 |
| [`response_adds`](Correct/Main.lean#L9) | [`Reduces`](Statement/Correct.lean#L27) | Up to 2^20 shares of the response add modulo P with no wrap. | 15 |
| [`hints_verify`](Correct/Main.lean#L10) | [`Verifies`](Statement/Correct.lean#L44) | The coordinator's signature passes the stock verifier under three public bounds. | 222 |
| [`honest_attempt`](Correct/Main.lean#L11) | [`Honest`](Statement/Correct.lean#L64) | In an honest attempt that passes, with up to 128 parties and up to three public pieces of the commitment, the covers cancel, z = y + o + c s1, and the signature verifies under three bounds. | 320 |
| [`honest_nonce`](Correct/Main.lean#L12) | [`Nonce`](Statement/Correct.lean#L84) | If P = 2 g q Lambda + 1, the lifted shares of n parties and the lifted public term sum modulo q to an integer vector within (n + 1)/2 of x/(2 g) in each place, plus the sizes of the summed dithers over P and of x/(2 g P). | 22 |
| [`scales`](Witness/Correct.lean#L23) | [`Scales`](Witness/Correct.lean#L8) | The scales of both parameter rows meet the form of P. | 6 |
| [`zero`](Witness/Correct.lean#L25) | [`Zero`](Witness/Correct.lean#L11) | For each hash, matrix and message, the zero key with the zero response gives a signature that the stock verifier accepts, in a degenerate run. | 239 |
| [`pair`](Witness/Correct.lean#L39) | [`Pair`](Witness/Correct.lean#L14) | Two parties with any MAC keys and any split of shares run a degenerate honest attempt. | 74 |
| [`carry`](Witness/Correct.lean#L51) | [`Carry`](Witness/Correct.lean#L19) | With 129 parties the packing can carry. | 15 |
| [`tooFar`](Witness/Correct.lean#L24) | [`TooFar`](Witness/Correct.lean#L21) | At the distance 2 gamma_2 + 1 from the centre of the high bits 0, neither hint gives 0. | 48 |

## Counters

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`select_same`](Counters/Select.lean#L33) |  | The sets of cells and octets of the three-round form are the same with any counts of seven or more in steps 2 and 4 of the walk. | 28 |

## Cover

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`cover_fieldSize`](Cover/Main.lean#L5) | [`FieldSize`](Statement/Cover.lean#L27) | The field of MAC keys has P^3 elements. | 13 |
| [`field_product`](Cover/Main.lean#L6) | [`FieldProduct`](Statement/Cover.lean#L29) | The product in the field of MAC keys, written in coordinates over F_P, follows the rule Y^3 = 7. | 14 |
| [`cover_sums`](Cover/Main.lean#L7) | [`Sums`](Statement/Cover.lean#L34) | The third message and the cover that a party adds to its fourth are additive in the shares, and sum to the masked check value and to the cover. | 48 |
| [`mac_check`](Cover/Main.lean#L8) | [`MacCheck`](Statement/Cover.lean#L40) | If some opened value is false, the check value is uniform over the one-time keys. | 17 |
| [`cover_hides`](Cover/Main.lean#L9) | [`Hides`](Statement/Cover.lean#L43) | The cover is zero at check value zero and uniform on all coefficients of the response otherwise. | 27 |
| [`opened_digits`](Cover/Main.lean#L10) | [`OpenedDigits`](Statement/Cover.lean#L46) | The claim of a digit row is true just when its three returned values of the packed commitment are the true ones. | 18 |
| [`opened_value`](Cover/Main.lean#L11) | [`OpenedValue`](Statement/Cover.lean#L49) | The claim on the opened value v is true just when the returned v is. | 12 |
| [`accept_bit`](Cover/Main.lean#L12) | [`AcceptBit`](Statement/Cover.lean#L53) | The claim on the cell bits for a value v is true just when the attempt passes the rejection test at that v. | 24 |
| [`loading_test`](Cover/Main.lean#L13) | [`Loading`](Statement/Cover.lean#L58) | A shift of the stored key passes the test at loading for one MAC key at most, or gives away that the adversary knows the key. | 15 |
| [`loading_repeated`](Cover/Main.lean#L14) | [`Reloading`](Statement/Cover.lean#L71) | Over n adaptive loadings under one long-term MAC key, a test that shows one bit, whether all errors are zero, is within n P^-3 of one that refuses every shift of the key; the sum under one-time keys that gives this bit in the protocol is outside this claim. | 52 |
| [`conditional_release`](Cover/Main.lean#L15) | [`Release`](Statement/Cover.lean#L116) | With ideal preprocessing and one honest party fixed at the start, its last two messages over n interleaved attempts are within n P^-3 of a simulation that gets the response only if all claims, a pass among them, and the returned sum are true. | 98 |
| [`cover_numbers`](Cover/Main.lean#L16) | [`Numbers`](Statement/Cover.lean#L121) | P^-3 is about 2^-131.7, so release costs 2^-71.7 at 2^60 attempts. | 5 |
| [`shows`](Witness/Cover.lean#L60) | [`Shows`](Witness/Cover.lean#L22) | In one attempt with a true claim and sum, the response shows for certain in the real and in the ideal game of conditional release. | 100 |
| [`tight`](Witness/Cover.lean#L64) | [`Tight`](Witness/Cover.lean#L24) | A false claim shows the response with probability at least P^-3 in the real game and P^-1280 in the ideal one, so the bound n P^-3 on conditional release is nearly met for one attempt. | 101 |
| [`maskNeeded`](Witness/Cover.lean#L81) | [`MaskNeeded`](Witness/Cover.lean#L27) | With no mask on the check value a lying coordinator gets the response for certain. | 90 |
| [`reloadTight`](Witness/Cover.lean#L85) | [`ReloadTight`](Witness/Cover.lean#L29) | One loading with a shifted key passes with probability P^-3 in the real test and never in the ideal one, so the bound n P^-3 on repeated loadings is met for one loading. | 53 |

## Dither

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`dither_split`](Dither/Main.lean#L4) | [`Claim`](Statement/Dither.lean#L80) | At both rows and for all matrices but a fraction 2^-200, one party's whole dither makes each event of an attempt at most exp(2^-87.4) times as likely as with a uniform rounding error and commitment piece, and a share drawn from the nonce plus a normal vector. | 159 |

## Gadgets

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`sign_uniform`](Gadgets/Main.lean#L5) | [`Sign`](Statement/Gadgets.lean#L33) | Given an opened square other than zero, the secret sign is uniform. | 16 |
| [`trit_uniform`](Gadgets/Main.lean#L6) | [`Trit`](Statement/Gadgets.lean#L37) | Given the masked square and an opened cube other than zero, the secret trit is uniform on -1, 0 and 1. | 23 |
| [`key_standard`](Gadgets/Main.lean#L7) | [`Key`](Statement/Gadgets.lean#L42) | Two uniform trits a coefficient give the key distribution of ML-DSA-65 exactly, before the tests of key generation. | 20 |
| [`gadgets`](Gadgets/Main.lean#L8) | [`Claim`](Statement/Gadgets.lean#L43) | The claims on secret signs, secret trits and the distribution of the key hold together. | 47 |

## Gate

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`gate_one_guard`](Gate/Main.lean#L5) | [`OneGuard`](Statement/Gate.lean#L22) | Of two parties in the signer set, exactly one guards the other. | 5 |
| [`gate_pinned`](Gate/Main.lean#L6) | [`Pinned`](Statement/Gate.lean#L26) | If each honest party sends round 1 on one digest, and each honest guard sent on the digest of the party that it guards, all honest parties hold one digest. | 9 |
| [`sizes`](Witness/Gate.lean#L15) | [`Sizes`](Witness/Gate.lean#L6) | Among three parties each guards the next; among four, party 0 guards parties 1 and 2, and party 2 does not guard party 0. | 5 |
| [`oppositeNeeded`](Witness/Gate.lean#L16) | [`OppositeNeeded`](Witness/Gate.lean#L11) | Without the rule for opposite pairs, two seeds show on two different requests. | 7 |

## IdealSigner

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](IdealSigner/Main.lean#L18) | [`Claim`](IdealSigner/Statement/Claim.lean#L12) | The list of claims on the ideal signer, for the four-round form. | 1584 |
| [`secure_classical`](IdealSigner/Main.lean#L7) | [`Classical`](IdealSigner/Statement.lean#L56) | With random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, classical wins against the ideal signer on messages never committed to are bounded by key-only forgery plus key recovery given all of t, and by MLWE plus SelfTargetMSIS, at a stated loss. | 873 |
| [`secure_quantum`](IdealSigner/Main.lean#L8) | [`Quantum`](IdealSigner/Statement.lean#L59) | With quantum calls of random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, wins against the ideal signer on messages never committed to are bounded by key-only forgery plus key recovery given all of t, and by MLWE plus SelfTargetMSIS, at a stated loss. | 933 |
| [`base_positive`](IdealSigner/Main.lean#L9) | [`Positive`](IdealSigner/Statement.lean#L63) | The base of the power in the bound at MLWE and SelfTargetMSIS is never negative. | 603 |
| [`in_numbers`](IdealSigner/Main.lean#L10) | [`Figure`](IdealSigner/Statement.lean#L66) | At up to 2^60 opened attempts, 2^64 blocks of four nonces, 2^22 resharings and 2^180 calls in all, with 64 counted for each message and 128 more, a quantum adversary beats the ideal signer on a mu never committed to with chance at most 1.02 (Y + 2^-148)^0.9978 + 2^-137, where Y is key-only forgery plus key recovery, or MLWE plus SelfTargetMSIS; at 2^180 classical calls the estimates for ML-DSA-65 put the first term at 2^-5.7 in gates and 2^-1.0 in core-SVP; the figure lies above the chance of a search among challenges, by estimate over 1/2 once quantum calls times layers reach 2^225, or 2^229 at three calls a try, so it is void inside these caps, from about 2^113 or 2^115 calls at full depth (MoulinTracked.Signer.Number.searched). | 910 |
| [`priced`](IdealSigner/Proof/Number.lean#L40) | [`Priced`](IdealSigner/Statement/Number.lean#L13) | Under the premises of Moulin.IdealSigner.in_numbers, a win on a new mu has chance at most 1.25 times the larger of 2^-128 and Y, and at most 3.2 times in the late and in the strong game, each for both of its sums Y of advantages; these bounds too lie above the chance of the search of MoulinTracked.Signer.Number.searched. | 1081 |
| [`solvers_cheap`](IdealSigner/Main.lean#L11) | [`Cheap`](IdealSigner/Statement.lean#L78) | Around a quantum adversary of the usual model with answers coded by type, the four solvers are quantum algorithms with its number of quantum calls, those to their own oracles included; running time is not counted. | 905 |
| [`sampler_charged`](IdealSigner/Main.lean#L12) | [`Masks`](IdealSigner/Statement/Masks.lean#L27) | The table sampler of the wide masks costs a factor exp(2^-88) for each share conversion. | 601 |
| [`to_stock`](IdealSigner/Main.lean#L13) | [`ToStock`](IdealSigner/Statement/Stock.lean#L18) | With random oracles, the key-only forger and key finder built from an adversary reduce to EUF-CMA of the stock signer with a loop bound of 814 to 2^64, through N signing queries, a linear program and, for the key finder, up to 2^17 passes of signing with the key that it found, at a loss that exceeds 1 below about N = 2^37.5. | 711 |
| [`at_stock`](IdealSigner/Main.lean#L14) | [`AtStock`](IdealSigner/Statement/Stock.lean#L20) | With random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, wins against the ideal signer on a mu never committed to are bounded by EUF-CMA of the stock signer, at a stated loss, through two forgers that need about 2^38 signing queries each. | 937 |
| [`shake_classical`](IdealSigner/Main.lean#L15) | [`Classical`](IdealSigner/Statement/Shake.lean#L43) | For classical adversaries the bound on the ideal signer holds with ExpandA computed from SHAKE128 as a random function whose streams are cut at 1,344 bytes, up to a term for streams that run out, and with added losses for the parties' mask sampler and new messages. | 1082 |
| [`shake_quantum`](IdealSigner/Main.lean#L16) | [`Quantum`](IdealSigner/Statement/Shake.lean#L46) | For quantum adversaries the bound on the ideal signer holds with ExpandA computed from SHAKE128 as a random function whose streams are cut at 1,344 bytes, up to a term for streams that run out, and with added losses for the parties' mask sampler and new messages. | 1141 |
| [`shake_cheap`](IdealSigner/Main.lean#L17) | [`Cheap`](IdealSigner/Statement/Shake.lean#L56) | With ExpandA computed from streams of SHAKE128, the four solvers for the ideal signer are quantum algorithms around a quantum adversary, at two calls for each classical call, four for each quantum call in the usual model and 128 (M + 2) for M messages, those to their own oracles included; running time is not counted. | 1057 |
| [`signs`](IdealSigner/Main.lean#L20) | [`Signs`](IdealSigner/Witness/Statement.lean#L30) | A caller meets the premises of the classical bound at both sizes, and a response can be released under a fixed key spread over [-4, 4], on a challenge of weight 49. | 619 |
| [`forges`](IdealSigner/Main.lean#L21) | [`Forges`](IdealSigner/Witness/Statement.lean#L44) | The games on messages and on mu can be won by a forgery alone, and the same caller never wins on a message that it committed to. | 594 |
| [`probes`](IdealSigner/Main.lean#L22) | [`Probes`](IdealSigner/Witness/Statement.lean#L52) | An adversary with one quantum call of H meets the caps on calls that the quantum bounds on the ideal signer ask for. | 143 |
| [`refused`](IdealSigner/Main.lean#L23) | [`Refused`](IdealSigner/Witness/Statement.lean#L35) | Control: a caller that wins only on a released response never wins with no attempt allowed, or with a test on a fixed polynomial of weight 49 that fails the filter and so is not the pick. | 606 |
| [`shake_plays`](IdealSigner/Main.lean#L24) | [`Plays`](IdealSigner/Witness/Shake.lean#L22) | With ExpandA computed from streams of SHAKE128, a caller within 1,050 oracle calls and 7 messages can have a response released, and the game on mu and the game on messages with the parties' mask sampler can be won by a forgery. | 771 |
| [`shake_probes`](IdealSigner/Main.lean#L25) | [`Probes`](IdealSigner/Witness/Shake.lean#L32) | An adversary with a quantum call of SHAKE128 meets the premises of the quantum bound on streams. | 161 |
| [`converts`](IdealSigner/Witness/Moves.lean#L50) | [`Converts`](IdealSigner/Witness/Moves.lean#L12) | Witness: on each state a run of share conversion starts under each new number within the cap, a resharing on a kept key too, and shows s1 less a wide mask, and its sums show the weighted s1 under a wide mask; this restates two lines of the game. | 465 |
| [`blocks`](IdealSigner/Witness/Moves.lean#L57) | [`Blocks`](IdealSigner/Witness/Moves.lean#L18) | Witness: on each state with a kept key a block is made under each new number within the cap, on the shares that the caller names, and shows the residues of its attempts. | 467 |
| [`attempts`](IdealSigner/Witness/Moves.lean#L61) | [`Attempts`](IdealSigner/Witness/Moves.lean#L23) | Witness: on each state a fresh attempt opens on each message within the cap, an opened one is tested on each polynomial and shows v, and one that is accepted on its pick shows the response. | 472 |
| [`counts`](IdealSigner/Witness/Moves.lean#L71) | [`Counts`](IdealSigner/Witness/Moves.lean#L31) | Witness: under fixed hashes a signature that the stock verifier accepts wins if neither its message nor its mu is on the list of closed messages, whatever else is. | 245 |
| [`finds`](IdealSigner/Witness/Moves.lean#L75) | [`Finds`](IdealSigner/Witness/Moves.lean#L35) | Witness: a key with both parts in [-4, 4] and the image t wins at each place of the list of guesses. | 244 |

## IdealSigner/Broken

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`same`](IdealSigner/Broken/Main.lean#L4) | [`Same`](IdealSigner/Broken/Statement.lean#L43) | With the true answers, the game of the control is the ideal signer's game on mu. | 561 |
| [`meets`](IdealSigner/Broken/Main.lean#L5) | [`Meets`](IdealSigner/Broken/Statement.lean#L45) | The caller of the control meets the premises of the classical bound, with one oracle call and seven messages. | 111 |
| [`falls`](IdealSigner/Broken/Main.lean#L6) | [`Falls`](IdealSigner/Broken/Statement.lean#L48) | Control: against a signer that keeps the hidden test and releases on any integer polynomial that it is given as the challenge, a caller that names the constant 930,000 P (0 modulo P, 930,000 modulo q; no output of SampleInBall) finds the key from one response by rounding, with chance at least 2^-17, while the bound at MLWE and SelfTargetMSIS at each order from 2 to 2^16, and so its chance against the true signer, is at most 2^-96. | 780 |

## IdealSigner/ReadsOn

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`step`](IdealSigner/ReadsOn/Main.lean#L4) | [`Step`](IdealSigner/ReadsOn/Statement.lean#L14) | Each game that runs as the ideal signer's game with late approval up to a short answer of H is won with at most that game's chance and the gain of a search at the rate 2^-425, with 34 (M + 2) calls of the game for M messages. | 850 |
| [`lead`](IdealSigner/ReadsOn/Main.lean#L5) | [`Lead`](IdealSigner/ReadsOn/Statement.lean#L17) | The three bounds of Released.secure_classical hold for each such game, with (n + 34 (M + 2)) / 2^425 added. | 996 |
| [`quantum`](IdealSigner/ReadsOn/Main.lean#L6) | [`Quantum`](IdealSigner/ReadsOn/Statement.lean#L25) | The three bounds of Released.secure_quantum hold for each such game, with the gain of a quantum search at the rate 2^-425 added. | 1056 |
| [`marks`](IdealSigner/ReadsOn/Main.lean#L7) | [`Marks`](IdealSigner/ReadsOn/Statement.lean#L34) | Restates the place of H: an answer of H counts as short just if its 256 bytes do not suffice for SampleInBall. | 99 |

## IdealSigner/Released

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](IdealSigner/Released/Main.lean#L18) | [`Claim`](IdealSigner/Statement/Released.lean#L142) | The main claims on the ideal signer with late approval together. | 1363 |
| [`secure_classical`](IdealSigner/Released/Main.lean#L10) | [`Classical`](IdealSigner/Statement/Released.lean#L112) | With random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, classical wins against the ideal signer on messages with no released response are bounded by key-only forgery plus key recovery given all of t, and by MLWE plus SelfTargetMSIS, at a stated loss with a factor 2.545. | 913 |
| [`secure_quantum`](IdealSigner/Released/Main.lean#L11) | [`Quantum`](IdealSigner/Statement/Released.lean#L115) | With quantum calls of random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, wins against the ideal signer on messages with no released response are bounded by key-only forgery plus key recovery given all of t, and by MLWE plus SelfTargetMSIS, at a stated loss with a factor 2.545. | 973 |
| [`to_stock`](IdealSigner/Released/Main.lean#L12) | [`ToStock`](IdealSigner/Statement/Released.lean#L119) | With random oracles, the key-only forger and key finder built from an adversary in the game with late approval reduce to EUF-CMA of the stock signer with a loop bound of 814 to 2^64, through N signing queries each, a linear program and, for the key finder, up to 2^17 passes of signing with the key that it found, at a loss that exceeds 1 below about N = 2^37.5. | 741 |
| [`at_stock`](IdealSigner/Released/Main.lean#L13) | [`AtStock`](IdealSigner/Statement/Released.lean#L121) | With random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, wins against the ideal signer on a mu with no released response are bounded by EUF-CMA of the stock signer, at a stated loss, through two forgers that need about 2^38 signing queries each. | 973 |
| [`base_positive`](IdealSigner/Released/Main.lean#L14) | [`Positive`](IdealSigner/Statement/Released.lean#L126) | The base of the power in the bound at MLWE and SelfTargetMSIS is never negative. | 626 |
| [`in_numbers`](IdealSigner/Released/Main.lean#L15) | [`Figure`](IdealSigner/Statement/Released.lean#L128) | At up to 2^60 opened attempts, 2^64 blocks of four nonces, 2^22 resharings and 2^180 calls in all, with 64 counted for each message and 128 more, a quantum adversary beats the ideal signer on a mu with no released response with chance at most 2.6 (Y + 2^-148)^0.9978 + 2^-137, where Y is key-only forgery plus key recovery given all of t, or MLWE plus SelfTargetMSIS; at 2^180 classical calls the estimates for ML-DSA-65 put the first term at 2^-4.4 in gates and above 1 in core-SVP; the figure lies above the chance of a search among challenges, by estimate over 1/2 once quantum calls times layers reach 2^225, or 2^229 at three calls a try, so it is void inside these caps, from about 2^113 or 2^115 calls at full depth (MoulinTracked.Signer.Number.searched). | 948 |
| [`solvers_cheap`](IdealSigner/Released/Main.lean#L16) | [`Cheap`](IdealSigner/Statement/Released.lean#L138) | Around a quantum adversary of the usual model with answers coded by type, the four solvers for late approval are quantum algorithms with its number of quantum calls, those to their own oracles included; running time is not counted. | 924 |
| [`accept_rate`](IdealSigner/Released/Main.lean#L9) | [`Rate`](IdealSigner/Statement/Released.lean#L105) | The public probability of acceptance is at most 0.607 at each opened value. | 36 |
| [`covers_first`](IdealSigner/Released/Main.lean#L17) | [`Stronger`](IdealSigner/Statement/Released.lean#L140) | Each adversary wins the game with late approval at least as often as the game that counts a message from its commitment. | 598 |
| [`sampler_charged`](IdealSigner/Released/Main.lean#L20) | [`Masks`](IdealSigner/Statement/ReleasedSteps.lean#L19) | In the game with late approval, the table sampler of the wide masks costs at most a factor exp(2^-88) for each share conversion. | 612 |
| [`shake_classical`](IdealSigner/Released/Main.lean#L21) | [`Classical`](IdealSigner/Statement/ReleasedSteps.lean#L33) | For classical adversaries the bound with late approval holds, on mu and with the parties' sampler on messages, with ExpandA computed from SHAKE128 as a random function whose streams are cut at 1,344 bytes, up to a term for streams that run out. | 1121 |
| [`shake_quantum`](IdealSigner/Released/Main.lean#L22) | [`Quantum`](IdealSigner/Statement/ReleasedSteps.lean#L35) | For quantum adversaries the bound with late approval holds, on mu and with the parties' sampler on messages, with ExpandA computed from SHAKE128 as a random function whose streams are cut at 1,344 bytes, up to a term for streams that run out. | 1180 |
| [`shake_cheap`](IdealSigner/Released/Main.lean#L23) | [`Cheap`](IdealSigner/Statement/ReleasedSteps.lean#L43) | With ExpandA computed from streams of SHAKE128, the four solvers for late approval are quantum algorithms around a quantum adversary, at two calls for each classical call, four for each quantum call in the usual model and 128 (M + 2) for M messages, those to their own oracles included; running time is not counted. | 1076 |
| [`further`](IdealSigner/Released/Main.lean#L24) | [`Further`](IdealSigner/Statement/ReleasedSteps.lean#L47) | The step to the parties' sampler and the form with SHAKE128 together, for late approval. | 1520 |
| [`forges`](IdealSigner/Released/Main.lean#L25) | [`Forges`](IdealSigner/Released/Witness/Statement.lean#L31) | The game can be won on a message that was committed to and left, which wins no game that counts from the commitment. | 607 |
| [`leaves`](IdealSigner/Released/Main.lean#L26) | [`Leaves`](IdealSigner/Released/Witness/Statement.lean#L42) | The game with late approval can be won on a message whose attempt showed the masked value v and was left, and the same caller never wins if such an attempt closes the message. | 620 |
| [`meets`](IdealSigner/Released/Main.lean#L27) | [`Meets`](IdealSigner/Released/Witness/Statement.lean#L51) | A caller that runs one attempt to its release meets the premises of the classical bound with late approval. | 285 |
| [`rejected`](IdealSigner/Released/Main.lean#L28) | [`Rejected`](IdealSigner/Released/Witness/Statement.lean#L54) | That caller can win on a message whose attempt was rejected. | 611 |
| [`closed`](IdealSigner/Released/Main.lean#L29) | [`Closed`](IdealSigner/Released/Witness/Statement.lean#L56) | Control: that caller never wins once a response was released, and it does win there if a release closes nothing. | 617 |
| [`own`](IdealSigner/Released/Main.lean#L30) | [`Own`](IdealSigner/Released/Witness/Statement.lean#L68) | In the game on messages with late approval, a caller can win on one committed message after a release for another, and it never wins if one release closes every committed message. | 620 |
| [`plays`](IdealSigner/Released/Main.lean#L31) | [`Plays`](IdealSigner/Released/Witness/Statement.lean#L76) | A quantum adversary with one call of H in superposition meets the premises of the quantum bounds with late approval, and it can win. | 689 |
| [`tight`](IdealSigner/Released/Main.lean#L32) | [`Tight`](IdealSigner/Released/Witness/Statement.lean#L79) | Control: at the smaller size the public probability of acceptance exceeds 0.605 at some opened value. | 36 |
| [`shake_plays`](IdealSigner/Released/Main.lean#L33) | [`Plays`](IdealSigner/Released/Witness/Shake.lean#L17) | With late approval and ExpandA computed from streams of SHAKE128, a caller within 1,050 oracle calls and 7 messages can win after a rejection, and the game with the parties' mask sampler can be won on a message that was committed to and left. | 776 |

## IdealSigner/Strong

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](IdealSigner/Strong/Main.lean#L17) | [`Claim`](IdealSigner/Statement/Strong.lean#L179) | The claims on the strong form for the ideal signer together. | 1379 |
| [`secure_classical`](IdealSigner/Strong/Main.lean#L10) | [`Classical`](IdealSigner/Statement/Strong.lean#L150) | With random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, classical wins against the ideal signer by a signature whose commitment hash was not released for its message, or by two signatures under one hash, are bounded by MSIS plus key-only forgery plus key recovery given all of t, and by MSIS plus MLWE plus SelfTargetMSIS, at a stated loss with a factor 2.545; SUF-CMA is not claimed. | 974 |
| [`secure_quantum`](IdealSigner/Strong/Main.lean#L11) | [`Quantum`](IdealSigner/Statement/Strong.lean#L153) | With quantum calls of random oracles, one key, one fixed honest party, up to 2^60 opened attempts, 2^64 blocks of four nonces and 2^256 oracle calls and messages in all, wins against the ideal signer by a signature whose commitment hash was not released for its message, or by two signatures under one hash, are bounded by MSIS plus key-only forgery plus key recovery given all of t, and by MSIS plus MLWE plus SelfTargetMSIS, at a stated loss with a factor 2.545; SUF-CMA is not claimed. | 1034 |
| [`base_positive`](IdealSigner/Strong/Main.lean#L12) | [`Positive`](IdealSigner/Statement/Strong.lean#L157) | The base of the power in the bound at the lattice problems is never negative. | 679 |
| [`in_numbers`](IdealSigner/Strong/Main.lean#L13) | [`Figure`](IdealSigner/Statement/Strong.lean#L159) | At up to 2^60 opened attempts, 2^64 blocks of four nonces, 2^22 resharings and 2^180 calls in all, with 64 counted for each message and 128 more, a quantum adversary wins the strong game on mu against the ideal signer with chance at most 2.6 (Y + 2^-148)^0.9978 + 2^-137, where Y is MSIS plus key-only forgery plus key recovery given all of t, or MSIS plus MLWE plus SelfTargetMSIS; at 2^180 classical calls the estimates for ML-DSA-65 put the first term at 2^-4.4 or more in gates and above 1 in core-SVP; the figure lies above the chance of a search among challenges, by estimate over 1/2 once quantum calls times layers reach 2^225, or 2^229 at three calls a try, so it is void inside these caps, from about 2^113 or 2^115 calls at full depth (MoulinTracked.Signer.Number.searched). | 1009 |
| [`solvers_cheap`](IdealSigner/Strong/Main.lean#L14) | [`Cheap`](IdealSigner/Statement/Strong.lean#L169) | The five solvers are quantum algorithms around the adversary that make few calls; running time is not counted. | 969 |
| [`covers_late`](IdealSigner/Strong/Main.lean#L15) | [`Stronger`](IdealSigner/Statement/Strong.lean#L172) | Each adversary wins the strong game at least as often as the game with late approval, whatever second signature it names. | 626 |
| [`count_form`](IdealSigner/Strong/Main.lean#L16) | [`Count`](IdealSigner/Statement/Strong.lean#L175) | Among more signatures than releases on a message, one has a commitment hash that was not released for it or two share one; this is a fact on lists, and the step to a game on lists is not stated. | 22 |
| [`meets`](IdealSigner/Strong/Main.lean#L18) | [`Meets`](IdealSigner/Strong/Witness/Statement.lean#L179) | Nine kinds of callers meet the premises of the classical claim at 2^60 attempts, 2^22 resharings and the order 4096. | 382 |
| [`one_loses`](IdealSigner/Strong/Main.lean#L19) | [`Once`](IdealSigner/Strong/Witness/Statement.lean#L111) | Control: after one released attempt, one signature on its message under the released commitment hash never wins, whatever z and hints the caller computes from its view and the oracles. | 629 |
| [`response_signs`](IdealSigner/Strong/Main.lean#L20) | [`Forms`](IdealSigner/Strong/Witness/Statement.lean#L118) | In one attempt of the ideal signer on the empty message, with zero parts of other parties, the released response with its offset and hints verifies whenever three bounds hold, and they can hold; a changed response can be refused within them. | 651 |
| [`two_win`](IdealSigner/Strong/Main.lean#L21) | [`Twice`](IdealSigner/Strong/Witness/Statement.lean#L123) | Two signatures under the released commitment hash can win, and the first alone wins no game with late approval. | 657 |
| [`long_loses`](IdealSigner/Strong/Main.lean#L22) | [`Longer`](IdealSigner/Strong/Witness/Statement.lean#L128) | Control: one fixed caller, whose second signature under the released commitment hash is too long, never wins, and it can win if any second string voids the list of releases. | 644 |
| [`split_loses`](IdealSigner/Strong/Main.lean#L23) | [`Split`](IdealSigner/Strong/Witness/Statement.lean#L132) | Control: one fixed caller, whose first signature is under the released commitment hash and whose second is under another, never wins, though both can be valid; the game tests only the first for a new hash. | 647 |
| [`count_tight`](IdealSigner/Strong/Main.lean#L24) | [`Even`](IdealSigner/Strong/Witness/Statement.lean#L134) | Control: with as many signatures as releases on a message, it can be that each commitment hash was released and no two signatures share one (a fact on lists). | 20 |
| [`other_wins`](IdealSigner/Strong/Main.lean#L25) | [`Other`](IdealSigner/Strong/Witness/Statement.lean#L141) | One signature on the released message under another commitment hash can win, and wins no game with late approval. | 660 |
| [`rank_wins`](IdealSigner/Strong/Main.lean#L26) | [`Ranked`](IdealSigner/Strong/Witness/Statement.lean#L152) | A caller with unbounded time can win with a signature under the commitment hash of each of the 16 ranks, and it never wins if a release excuses all 16. | 672 |
| [`message_wins`](IdealSigner/Strong/Main.lean#L27) | [`Moved`](IdealSigner/Strong/Witness/Statement.lean#L156) | One signature under the released commitment hash on another message can win, and it never wins if a release excuses its hash on each message. | 645 |
| [`rejected_wins`](IdealSigner/Strong/Main.lean#L28) | [`Rejected`](IdealSigner/Strong/Witness/Statement.lean#L160) | One signature under the commitment hash of a rejected attempt can win, and it never wins if the opening excuses that hash. | 643 |
| [`finder_wins`](IdealSigner/Strong/Main.lean#L29) | [`Finds`](IdealSigner/Strong/Witness/Statement.lean#L172) | A caller with unbounded time wins with chance at least 2^-14, by a valid key or by a signature with the nonce 0. | 623 |
| [`solvers_gain`](IdealSigner/Strong/Main.lean#L30) | [`Gain`](IdealSigner/Strong/Witness/Statement.lean#L174) | Around a caller with unbounded time that finds a key, both sums of the solvers' advantages (key-only forgery, key recovery and MSIS; MLWE, SelfTargetMSIS and MSIS) are at least 2^-16, and around a caller that does nothing the second sum is 0. | 793 |
| [`plays`](IdealSigner/Strong/Main.lean#L31) | [`Plays`](IdealSigner/Strong/Witness/Statement.lean#L191) | A quantum adversary that measures the answer to a call in superposition meets the premises and can win at either outcome, and its slot and layer are counted. | 713 |

## Live

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`source_mgf`](Live/Main.lean#L8) | [`SourceMgf`](Live/Statement.lean#L36) | A source value's generating function at l is at most the mean over its seven bits of exp(l² V(n)/2). | 21 |
| [`mixed_mgf`](Live/Main.lean#L9) | [`MixedMgf`](Live/Statement.lean#L38) | Each coordinate of a uniform block of nonces has a generating function at l of at most the 11,264th power of the mean, over a source value's seven bits, of exp(l² V(n)/2), where V(n) is the source value's variance once n bits are set. | 36 |
| [`long_tail_with`](Live/Main.lean#L11) | [`LongTailWith`](Live/Statement.lean#L70) | For a uniform block and independent dithers whose coefficients have a variance proxy S², the chance that some coefficient of the first part of an attempt's nonce over 2g, plus the dither over P and a slack, reaches T is at most Chernoff's bound, for every μ ≥ 0. | 67 |
| [`figure_with`](Live/Main.lean#L12) | [`FigureWith`](Live/Statement.lean#L74) | In the small row, with a uniform block, a slack up to 262 and an independent dither of proxy at most (16,210 P)², which is 2.01 times the variance of the row's chain, the first part of an attempt reaches γ₁ - β with chance at most 2^-27, before the test. | 59 |
| [`figure`](Live/Main.lean#L10) | [`Figure`](Live/Statement.lean#L58) | The same for one lifting party with an exact Gaussian dither of the chain's deviation, about 11,432 P. | 76 |
| [`sampled_proxy`](Live/Main.lean#L13) | [`SampledProxy`](Live/Statement.lean#L80) | The sum of n dithers from the parties' sampler has the variance proxy n (1 + 2^-104.04) times the chain's variance, for every chain. | 44 |
| [`figure_summed`](Live/Main.lean#L14) | [`FigureSummed`](Live/Statement.lean#L83) | In the small row, with a uniform block, n lifting parties that each add a dither of the row's chain from the sampler and a slack of (n + 1)/2 + 197, the first part of an attempt reaches γ₁ - β with chance at most 2^-16 up to 17 parties and 2^-7 up to 40, before the test; no such figure covers the large row. | 85 |
| [`join`](Live/Main.lean#L15) | [`Join`](Live/Statement.lean#L88) | If y lies near x/(2g) as Correct.Nonce gives it for n lifting parties, the offset is at most one unit and c s₁ at most 196, and every coefficient's reach with a slack of (n + 1)/2 + 197 is under 524,092, then y + o + c s₁ meets the verifier's bound. | 22 |
| [`gap_tail`](Live/Main.lean#L19) | [`GapTail`](Live/Gap.lean#L46) | For dithers with a variance proxy and an independent uniform challenge of weight 49, the chance that some coefficient of the second part of an attempt's nonce over 2g plus c (s2 - t0), with the dither over P and a slack, reaches T is at most Chernoff's bound, for every μ ≥ 0. | 85 |
| [`gap_picked`](Live/Main.lean#L20) | [`GapPicked`](Live/Gap.lean#L49) | For a uniform block and independent dithers, the chance that the gap's reach gets to T under some of 16 challenges from fresh answers of the hash is at most 16 times the sum of the chance under one uniform challenge and 2^-400. | 88 |
| [`gap_figure`](Live/Main.lean#L21) | [`GapFigure`](Live/Gap.lean#L53) | For a uniform block, independent dithers of variance proxy at most (2,600 P)², over twice the variance of the smaller row's full dither, a slack of at most 100 and &#124;s₂ - t₀&#124; ≤ 4,100, the gap's reach gets to majority Moulin's bound 261,118 under some of 16 fresh challenges with chance at most 2^-25 at the smaller row and 2^-29 at the larger, before the test. | 93 |
| [`gap_figure_unaided`](Live/Main.lean#L22) | [`GapFigureUnaided`](Live/Gap.lean#L58) | For a uniform block, independent dithers, a slack of at most 100 and &#124;s₂ - t₀&#124; ≤ 4,100, the gap's reach gets to unaided Moulin's bound 228,350 under some of 16 fresh challenges with chance at most 2^-12 at the smaller row for a variance proxy of at most (11,450 P)², which 40 full dithers meet, and 2^-10 at the larger for (17,500 P)², which 128 meet, before the test. | 93 |
| [`gap_join`](Live/Main.lean#L23) | [`GapJoin`](Live/Gap.lean#L63) | If y lies near x/(2g) as Correct.Nonce gives it and every coefficient's reach is under T, then y + c s₂ - c t₀ is at most T in each coefficient. | 26 |
| [`no_pick`](Live/Main.lean#L24) | [`NoPick`](Live/Gap.lean#L69) | All 16 challenges of the pick fail the filter with chance at most 0.35, far above the computed chance. | 32 |
| [`filter_share`](Live/Main.lean#L25) |  | At least 20,301/319,005 of the challenges of weight 49 pass the filter; the computed share is 0.69. | 15 |
| [`lifted`](Live/Main.lean#L16) | [`Lifted`](Live/Statement.lean#L94) | If up to 40 honest parties of the small row lift any sharing of a uniform block's nonce, each with a dither from the sampler, the response fails the verifier's bound γ₁ - β with chance at most 2^-7 before the test, for any offset of at most one unit and any c s₁ up to 196. | 107 |
| [`long_tail`](Live/Main.lean#L17) | [`LongTail`](Live/Statement.lean#L54) | The tail of the first part for one exact Gaussian dither of any positive deviation is at most Chernoff's bound, for every μ ≥ 0. | 74 |
| [`sampled_proxy_second`](Live/Main.lean#L18) | [`SampledProxySecond`](Live/Gap.lean#L29) | The sum of the second parts of n dithers from the parties' sampler has the variance proxy n (1 + 2^-104.04) times the chain's variance in each coefficient, for every chain. | 44 |

## Locks

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`locks_hide`](Locks/Main.lean#L5) | [`Hides`](Statement/Locks.lean#L70) | For up to 2^32 parties, a lock less its seeds is zero when its check value and its polynomial's value are zero, and otherwise uniform over its keys. | 33 |
| [`locks_vanish`](Locks/Main.lean#L6) | [`Vanishes`](Statement/Locks.lean#L75) | The polynomial of a lock vanishes at a cell just when the cell is in the lock's set. | 7 |
| [`locks_one_opens`](Locks/Main.lean#L7) | [`OneOpens`](Statement/Locks.lean#L78) | At both rows at most one of the two locks can open, and each holds seven cells or octets at most; the three loops that pick these sets are cut at seven steps, and the specification's loops end within seven steps by their own tests, which the claim does not state. | 47 |
| [`locks_check`](Locks/Main.lean#L8) | [`Check`](Statement/Locks.lean#L82) | A false reply for v in round 2 makes the check value uniform over the test row's key. | 17 |
| [`locks_sums`](Locks/Main.lean#L9) | [`Sums`](Statement/Locks.lean#L111) | The check message of round 2 and the locks of round 3 less their seeds are additive in the shares, and for sets of at most seven points they sum to the masked check value and to the locks. | 91 |
| [`locks_release`](Locks/Main.lean#L10) | [`Release`](Statement/Locks.lean#L191) | At either row, with one count of up to 2^32 parties for all attempts, ideal preprocessing, one fixed honest party at one place among them, n attempts and q classical calls of a random oracle, that party's last two messages are within n P^-3 + q P^-6 of a simulation that gets the outcome and the response only on a clean reply to an attempt that passed. | 192 |
| [`locks_figure`](Locks/Main.lean#L11) | [`Figure`](Statement/Locks.lean#L198) | At up to 2^60 attempts and 2^180 oracle calls, the bound n P^-3 + q P^-6 on release with locks is below 2^-71.7. | 6 |
| [`shows`](Witness/Locks.lean#L93) | [`Shows`](Witness/Locks.lean#L27) | With one party at the small row, on an attempt that passes an honest coordinator gets the response for certain, in the real and in the ideal game of release with locks. | 197 |
| [`polyNeeded`](Witness/Locks.lean#L163) | [`PolyNeeded`](Witness/Locks.lean#L116) | Without the polynomial in the lock rows, an honest reply to a rejected attempt gives the response for certain. | 208 |
| [`maskNeeded`](Witness/Locks.lean#L217) | [`MaskNeeded`](Witness/Locks.lean#L170) | Without the mask on the check of round 2, a false value gets the response for certain. | 208 |
| [`tight`](Witness/Locks.lean#L269) | [`Tight`](Witness/Locks.lean#L223) | A false value opens a lock with probability at least P^-3 in the real game and never in the ideal one, so the term n P^-3 is met at n = 1 (one party, the small row). | 196 |

## OneBlock

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`repetition`](OneBlock/Main.lean#L4) | [`Repetition`](Statement/OneBlock.lean#L17) | A bound on all events of N independent draws limits the gap of each event on one draw, by Hoeffding's inequality. | 9 |
| [`claim`](OneBlock/Main.lean#L5) | [`Claim`](Statement/OneBlock.lean#L56) | Given the rejection theorem, one block of tests fair at a shift bound up to 0.06273 has real and simulated chances within 1.2/2^31 and accept bits with covariance at most three times that; given Verdict.Fair, so do the real test's accept bits under keys that pass the key test. | 245 |
| [`equal`](Witness/OneBlock.lean#L35) | [`Equal`](Witness/OneBlock.lean#L14) | Two fair coins meet the hypothesis of repetition at any number of draws, with the rejection theorem's bound for 2^64 uses. | 7 |
| [`fairTest`](Witness/OneBlock.lean#L41) | [`FairTest`](Witness/OneBlock.lean#L17) | A test with no shift that accepts with chance 0.6 is fair at the shift bound 0.04; Moulin.verdict has this for the real test at both rows. | 39 |
| [`fails`](Witness/OneBlock.lean#L54) | [`Fails`](Witness/OneBlock.lean#L19) | Coins with chances 1/2 + 2^-30 and 1/2 break the rejection theorem's bound for 2^64 uses at 2^62 draws. | 7 |
| [`needed`](Witness/OneBlock.lean#L62) | [`Needed`](Witness/OneBlock.lean#L22) | On a single draw the rejection theorem's bound for 2^64 uses leaves room for a gap of 0.01, so the repetition is needed. | 6 |
| [`holds`](OneBlock/Whole.lean#L6) | [`Close`](Statement/OneBlock.lean#L30) | On one block of tests fair at a shift bound up to 0.06273, each event has real and simulated chances within 1.2/2^31 and two accept bits have covariance at most three times that; the real test's accept bits do likewise at both rows under keys that pass the key test. | 223 |

## OneCircuit

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`one_circuit`](OneCircuit/Main.lean#L6) | [`Claim`](OneCircuit/Statement.lean#L16) | The definitions of the circuit under the rejection theorem, the verdict and unaided Moulin's ideal signer (key, key test, opened t, conversion, nonce, noise, dither, lift modulo q, digits, filter, pick, linear form, accept bit and public chance) equal those of the model on which the games of majority and helped Moulin and their ties build, at both sizes; majority's narrowed dithers and single rounding, and the games themselves, are not compared. | 551 |

## Rejection

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`rejection`](Rejection/Main.lean#L5) | [`Claim`](Statement/Rejection.lean#L118) | For tests fair at a shift bound up to 0.06273, uniform nonce bits, exact normal noise with 1/160 of the nonce's variance and any number of accepting outcomes, each event over 2^60 adaptive attempts of a classical environment has real probability at most 1.0021 times its simulated probability to the power 511/512, plus 2^-139; over 2^64 attempts the factor is 1.034 and the term 2^-135. | 125 |
| [`nonce_moments`](Rejection/Main.lean#L6) | [`Moments`](Statement/Rejection.lean#L120) | Each coordinate of the nonce has mean 0 and the stated variance. | 30 |
| [`constant_fair`](Witness/Rejection.lean#L26) | [`Fair`](Statement/Rejection.lean#L43) | A test with no shift that accepts with chance 1/2 is fair at the shift bound 0.05; Moulin.verdict has this for the real test at both rows. | 38 |
| [`chance_passed`](Witness/Rejection.lean#L63) |  | The rejection game can be played: under a test with no shift and a constant probability, an attempt passes with that probability. | 93 |
| [`Witness.unfair_fails`](Witness/Rejection.lean#L71) |  | A test that passes with probability 3/5 against a public 1/2 breaks the bound of the rejection theorem. | 95 |
| [`blind_fails`](Witness/Rejection.lean#L133) |  | A large shift with no rejection breaks the bound of the rejection theorem. | 96 |
| [`ratio`](Witness/Tilt.lean#L21) |  | The log ratio that the shared rejection theorem reads is that of the centred normal density at x + v and at x. | 8 |
| [`var_x`](Witness/Tilt.lean#L49) |  | With an orthogonal mixing matrix, each coordinate of a block's nonce, in the units of the shared rejection theorem, has the second moment ρ². | 21 |
| [`x_is_block`](Witness/Tilt.lean#L77) |  | At the real distribution and mixing matrix, the nonce of the shared rejection theorem is the integer block (signs times the Hadamard mix of the drawn values) times ρ/σ_x, where σ_x² is 11,264 times the variance of one value. | 94 |
| [`both_prob`](Witness/Tilt.lean#L139) |  | Under the premise of the shared rejection theorem on the test, its real and simulated processes have mass 1. | 91 |
| [`Ad.unfair_fails`](Witness/Tilt.lean#L187) | [`ConclM`](Model/Renyi/Conclusion.lean#L14) | Control: for any source of nonces, the conclusion of the shared rejection theorem, read at order 512 with factor 1 and no added term, fails for a test with no shift that always passes against a public 1/2; it is not read at the proved constants. | 88 |
| [`theoremG`](Proof/Renyi/Ad.lean#L20) | [`ConclM`](Model/Renyi/Conclusion.lean#L14) | For any finite source of nonces, smoothing 0 < ρ < 1, countably many actions on at most n slots, one accepting outcome and an integer order a ≥ 2, if the test meets the gate, the facts on one attempt, a norm certificate under a flat matrix and the closing inequalities at constants s0 ≥ 1, σ ≥ 1 and ε ≥ 0, each event of an adaptive environment that uses at most M slots, each once, in k blocks has real probability at most (s0^min(k, M) σ^M)^(1/a) times its simulated probability to the power (a - 1)/a, plus min(k, M) ε. | 251 |
| [`specBlock2`](Proof/Renyi/Ad.lean#L15) | [`SpecBlock2`](Proof/Renyi/AdAsm2.lean#L15) | For any finite source of nonces, smoothing 0 < ρ < 1, at most n slots and an integer order a ≥ 2, under the gate, the facts on one attempt, a norm certificate under a flat matrix and the closing inequalities at s0, σ and ε, one block has a part R of its real density whose remainder has the potential ε, and a bound on R^a/Q^(a - 1), for the simulated density Q, that starts at most at s0 and whose mean grows by at most the factor σ in each use. | 229 |
| [`estep_dens`](Proof/Renyi/AdXPot.lean#L15) |  | Given the rules on the likelihood (the proof of specBlock2 supplies them), ρ² < 1 and public probabilities strictly between 0 and 1, one step of the base process on a free slot takes a block's density, in the mean, to the mean over the nonce of the likelihood times the sum of the weights of acceptance and refusal. | 58 |
| [`specIdealA`](Proof/Renyi/AdIdeal.lean#L129) | [`SpecIdealA`](Proof/Renyi/AdSpec.lean#L27) | For 0 < ρ < 1, public probabilities strictly between 0 and 1 and any constant gb, the simulated density of a block is positive and is the Gaussian mean of the smoothed density over the coordinates that no accepted slot shows, the ideal density is the same mean with the density shifted by the accepted tilts and weighted by the failure weights, this form of the ideal density also holds against each measurable function of a free slot with at most exponential growth, and the two ideal weights sum to 1 plus gb times the smoothed clip, which bounds the excess of the tilt over its cap. | 110 |
| [`specPot`](Proof/Renyi/AdPot.lean#L176) | [`SpecPot`](Proof/Renyi/AdSpec.lean#L66) | For public probabilities between 0 and 1, supermartingales and potentials of the base process add and scale by nonnegative constants, a nonnegative function whose mean grows by at most a factor σ > 0 a use becomes a supermartingale once multiplied by σ to the count of free slots, a supermartingale times σ ≥ 0 to the count of used slots grows by at most σ a use, and a measurable, integrable function whose mean step adds at most a nonnegative supermartingale Λ becomes a supermartingale once Λ times the count of free slots is added. | 54 |
| [`specPrim`](Proof/Renyi/AdPrim.lean#L268) | [`SpecPrim`](Proof/Renyi/AdSpec.lean#L103) | For 0 < ρ < 1, positive public probabilities under one bound below 1 that leave room for the clip, tilts of squared length at most β and failure weights of L² norm at most ω ≥ 1, the power -θ of the shifts' likelihood ratio, for each natural θ, grows in the mean by at most the factor exp(θ(θ + 1)β/2) a use; for each measurable G of at most exponential growth and integer q ≥ 1, the ideal moment N of order 2q times that ratio grows in the mean by at most ω^(2q), the simulated moment does not grow in the mean, both moments start at the Gaussian mean of G^(2q) and bound the 2q-th powers of the means, and a nonnegative test function on a free slot, of at most exponential growth, mean at most m1 and L² norm at most m2, costs at most t m1 + m2 √N / t^(q - 1) for each t > 0. | 106 |
| [`specXi'`](Proof/Renyi/AdXi.lean#L89) | [`SpecXi`](Proof/Renyi/AdSpec.lean#L133) | For 0 < ρ < 1, a flat matrix, public probabilities in (0, 1) that leave room for the clip, and bounds on the tilts, the odds of a pass, the failure weights, the clip and the L² norm of the degree-k part on single coordinates, with growth constants that meet stated inequalities, the squared difference of the ideal and the simulated mean of that part has a potential given in closed form. | 110 |
| [`specRhoInc`](Proof/Renyi/AdRho.lean#L188) | [`SpecRhoInc`](Proof/Renyi/AdSpec2.lean#L17) | For 0 < ρ < 1, under the gate, the facts on one attempt, a split of the smoothed density into 1 plus pieces of bounded norms and inequalities on the constants, the squared gap between the majorant and the ideal density, divided by the ideal density, lies under a function with a start in closed form whose mean rises by at most a constant in closed form in each use. | 176 |
| [`specX`](Proof/Renyi/AdX.lean#L214) | [`SpecX`](Proof/Renyi/AdSpec.lean#L184) | Given six lemmas on likelihoods, ideal densities, potentials, growth, primitives and sums of pieces (the proof of specBlock2 supplies them), and under the premises of specRhoInc, the majorant lies within a factor 1 ± η of the ideal density and above the part of the real density inside the caps, the simulated density is a martingale from 1, and the majorant divided by (1 + mc) to the count of used slots, its squared gap to the ideal density divided by the ideal density, and the part of the real density outside the caps have potentials in closed form. | 319 |
| [`unread_fails`](Witness/Unread.lean#L110) | [`Holds`](Witness/Unread.lean#L20) | Control: a test that passes with chance 1/2 whatever the nonce, under any shift with one coordinate of +10 or more in its first part (a deviation of the nonce is about 687,000), breaks the bound of the rejection theorem within 2^48 uses. | 90 |
| [`real_against_unread`](Witness/Unread.lean#L149) | [`Holds`](Witness/Unread.lean#L20) | Witness and control at one real shift, under a key that passes the key test and a filtered challenge of weight 49: the real test at the small row keeps the bound of the rejection theorem over 2^48 uses at any one opened value, and a test that shows the same shift with chance 1/2, without reading θ, breaks it. | 189 |

## SplitRate

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`exists`](Witness/SplitRate.lean#L15) | [`Exists`](Witness/SplitRate.lean#L11) | At both rows the two sets that Moulin.Select picks hold admitted cells alone, share no cell and are not both empty. | 45 |
| [`below`](Witness/SplitRate.lean#L16) | [`Below`](Witness/SplitRate.lean#L13) | The public three-round rate is at most that of four rounds, in the mean. | 56 |

## Streams

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`streams_sealed`](Streams/Main.lean#L6) | [`Sealed`](Statement/Streams.lean#L216) | With static corruption, one attempt a request and ideal seeds, parts, pads and echoes, mask streams and the gate of round 1 realize a sealed sum of the commitment within r^2 2^-513 + 2 r 2^-512 + r 2^-256, for r classical oracle reads, those of honest checks included, and the chance that two attempts are sent on one digest in the ideal game. | 188 |
| [`streams_figure`](Streams/Main.lean#L7) | [`Figure`](Statement/Streams.lean#L221) | At up to 2^180 classical reads the bound r^2 2^-513 + 2 r 2^-512 + r 2^-256 on the sealed sum is at most 2^-76 + 2^-152. | 5 |
| [`streams_hidden`](Streams/Main.lean#L8) | [`Hidden`](Statement/Streams.lean#L230) | In the ideal game, while no attempt opens, the environment's view does not depend on the honest parts. | 143 |
| [`streams_one_output`](Streams/Main.lean#L9) | [`OneOutput`](Statement/Streams.lean#L237) | In the ideal game each output of an attempt is the sum of its honest parts plus the total fixed at loading. | 142 |
| [`outputs`](Witness/Streams.lean#L86) | [`Outputs`](Witness/Streams.lean#L19) | An honest run with two honest parties outputs the true sum. | 181 |
| [`gateNeeded`](Witness/Streams.lean#L143) | [`GateNeeded`](Witness/Streams.lean#L44) | With no gate, split digests show the sum of the parts for certain, while in the ideal game the same coordinator's result does not depend on the parts. | 185 |
| [`clashOpens`](Witness/Streams.lean#L134) | [`ClashOpens`](Witness/Streams.lean#L65) | Control: with two honest parties, if two attempts are sent on one digest, the part that the guard sent for the first opens the seed of the second for certain, before the guard sends on it, while the same coordinator wins with chance 2^-512 at most in the ideal game. | 180 |
| [`checkNeeded`](Witness/Streams.lean#L157) | [`CheckNeeded`](Witness/Streams.lean#L53) | With no check of the seeds, a party outputs two values for one attempt with chance one half at least, which the ideal game never allows. | 183 |

## TwoPhase

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`classical_below`](TwoPhase/Main.lean#L4) | [`Below`](TwoPhase/Statement.lean#L25) | Around a quantum adversary, a solver that meets Hop.Growing acts as the run of its named circuit where the oracles of its game are fixed tables, and if it calls no oracle of its game, a layer with no private oracle may stand below it with the same counts of oracle calls; data lie in quantum-accessible memory, private oracles are random functions, and work and the other calls in the game below are not counted. | 428 |

## Verdict

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`verdict`](Verdict/Main.lean#L4) | [`Claim`](Statement/Verdict.lean#L62) | With uniform coins for the noise, a uniform mask and a true opened value, the real test is linear after the challenge, shows nothing by that value, and performs Gaussian rejection at both rows, whole or split into groups of cells, for filtered challenges and keys that pass the key test. | 236 |
| [`split_exists`](Verdict/Main.lean#L5) |  | At both rows there is a split, for each opened value, of some admitted cells into two disjoint groups that are not both empty. | 24 |
| [`key_passes`](Witness/Test.lean#L74) | [`KeyTest`](Statement/Test.lean#L43) | A key with coefficients spread over [-4, 4] passes the key test. | 21 |
| [`flat_key_fails`](Witness/Test.lean#L82) | [`KeyTest`](Statement/Test.lean#L43) | The key with all coefficients 4 fails the key test. | 18 |
| [`challenge_weight`](Witness/Test.lean#L104) |  | A challenge of weight 49 passes the filter. | 26 |
| [`shift_value`](Witness/Test.lean#L108) |  | At the small row, the key of Moulin.Witness.key_passes and the challenge of Moulin.Witness.challenge_weight give a shift that is not zero. | 46 |
| [`picks_one`](Witness/Picks.lean#L19) | [`Picks`](Witness/Picks.lean#L18) | Witness: a key that passes its test and an environment that uses one attempt on a filtered challenge meet the premises of the verdict theorem's claim on hiding. | 75 |

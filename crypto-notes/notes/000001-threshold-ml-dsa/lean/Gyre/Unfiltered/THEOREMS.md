# Theorems of this folder

Design or topic: Majority Gyre, Gyre on a log.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`circuit_unforgeable`](Main.lean#L7) | [`Unforgeable`](Statement.lean#L349) | For Gyre's unfiltered circuit on ideal shared arithmetic (one key, t given, H a programmed classical random oracle), a forger solves SelfTargetMSIS with two calls of H, the key's MLWE, or one of two MLWE samples per attempt at widths 32 and 128, up to hash terms. | 473 |
| [`circuit_stronglyUnforgeable`](Main.lean#L8) | [`StronglyUnforgeable`](StrongStatement.lean#L112) | In the strong game of Gyre's unfiltered circuit (t given, H a programmed classical random oracle, each accepted attempt's triple counted as given), a forger solves SelfTargetMSIS, MSIS, the key's MLWE, or one of two mask MLWE samples per attempt, up to hash terms. | 562 |
| [`circuit_signs`](Main.lean#L9) | [`Signs`](Signature.lean#L63) | For every hash, an accepted attempt gives a triple that the verifier accepts, apart from its limit of 55 hints. | 367 |
| [`unforgeable`](NoMessage/All.lean#L18) | [`Unforgeable`](NoMessage/Statement.lean#L48) | For Gyre's unfiltered circuit, with H a programmed classical random oracle, a forger within the limit of 55 hints gives a key-only forger of a stock key with t given, or solves one of two mask MLWE samples per attempt (widths 32 and 128), up to hash terms. | 496 |
| [`Unfiltered.canBeWon`](Witness/PlayAll.lean#L5) | [`CanBeWon`](Witness/PlayBase.lean#L20) | Witness: a guess with no call wins the game with positive chance. | 415 |
| [`replayLoses`](Witness/PlayAll.lean#L6) | [`ReplayLoses`](Witness/PlayBase.lean#L35) | Control: an adversary that returns a message given to an attempt never wins, though its triple can verify. | 433 |
| [`copyLoses`](Witness/StrongAll.lean#L6) | [`CopyLoses`](Witness/StrongBase.lean#L28) | Control: a copy of an accepted attempt's triple can verify and never wins the strong game. | 486 |
| [`changeCanWin`](Witness/StrongAll.lean#L7) | [`ChangeCanWin`](Witness/StrongBase.lean#L32) | Witness: an accepted attempt's triple with each hint bit flipped never wins the ordinary game and can win the strong one, whose verifier sets no limit on hints. | 508 |
| [`NoMessage.canBeWon`](Witness/NoMessage.lean#L16) | [`CanBeWon`](Witness/NoMessage.lean#L9) | Witness: a guess wins the game with the limit on hints, and the forger made from it wins its own game, each with positive chance. | 472 |
| [`verify_common`](Proof/Verifier.lean#L6) |  | For each fixed hash, the verifier of this folder gives the verdict of the common verifier; their calls of the hash are not compared. | 249 |

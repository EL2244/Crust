# Theorems that join the two developments

The proofs on machine code do not share their verifier over oracles, their probability library or their game with [the main Lean development](../../lean/README.md). For every program, the theorems in this folder link these three to it. Both developments draw on [note 000014](../../../000014-standards/README.md) for the hash functions and for the parts of FIPS 204 that need no hash. SHAKE128, SHAKE256, cSHAKE256 and the verifier are proved equal to those of [Fips204](../../lean/Fips204/Statement/Algorithms.lean), the verifier at the games' bounds on streams and except for the empty $`M'`$ at ML-DSA-87. Programs are proved to have the same probabilities as in [Common](../../lean/Common/Oracle.lean), which is based on Mathlib's distributions. For static corruption and classical queries, a proved reduction leads from two goals in [the common threshold game](../../lean/Common/Threshold.lean), both of which excuse more than its level 1, to the game on machine code. Via that reduction, the forgery bounds against the program and against the binaries hold for both goals.

## Claims

| Theorem | Statement |
|-|-|
| `sameHashes` | SHAKE128, SHAKE256 and cSHAKE256 with the program's customization string give the same bytes in both developments |
| `sameVerify` | under each oracle function, the verifier of the games returns the value of Verify_internal in Fips204 at 336 turns of RejNTTPoly and 256 bytes for SampleInBall (384 at ML-DSA-87), also where a stream runs out; at ML-DSA-87 it refuses the empty $`M'`$ |
| `standard` | under SHAKE and for $`M'`$ not empty, a signature that Fips204 accepts at any bounds is not refused by the games, and one that the games accept is accepted by Fips204 |
| `sameChances` | each program returns true with the same chance in both developments, over random oracles and under a fixed function |
| `contained` | for each family of machines, an adversary in the common game gives, by a written reduction with at most one move for each of its moves, an adversary in the game of Moulin/Game that wins at least as often; counts of moves carry over, and so does the absence of a kind of move |
| `onProgram` | the same for the program, at the game under `Secure` |
| `counted` | the five counts of moves in `Secure` carry over from the common game |
| `judged` | under each oracle function and for $`M'`$ not empty, the common game counts a signature unless Verify_internal of Fips204 refuses it |
| `binaries`, `verifier`, `sameGame` | the binaries and the verifier meet the premises of `contained`, and the game under `SecureOn` is the game in its conclusion |
| `program` | if the parties run the program, both goals have the bound of `Secure` at the five counts of moves, with the solvers of `secure` on the adversary that the reduction gives, and the solvers keep their caps |
| `binary` | the same if the parties run the binaries for x86-64 and AArch64, with the solvers of `On.secure`, for adversaries whose steps keep the rules on calling programs and sizes in `SecureOn` |

[Statement.lean](all/Bridge/Statement.lean) states the first four claims, [Game.lean](all/Bridge/Game.lean) the next four, [CheckBinaries.lean](all/Bridge/CheckBinaries.lean) the next three and [Bounds.lean](all/Bridge/Bounds.lean) the last two, with one file of figures per program ([quorum-65](quorum-65/lean/Bridge/Bound.lean)). [Check.lean](all/Bridge/Check.lean) lists the first eight with their witnesses and controls; CheckBinaries.lean lists the rest. All rest on Lean's three standard axioms at most. At ML-DSA-65, [`agrees`](../../lean/Fips204/Main.lean#L42) continues `sameVerify` to the algebraic verifier of the main games, for keys of full length and streams that do not run out.

## The common game

The two games are not equal, since the common game has no clones, stored shares or leakage of its own, and it ties approvals to the committees that took the key. [Game.lean](all/Bridge/Game.lean) therefore makes the parties a scheme of the common game. A party runs one step of Moulin/Game on its own secrets and one of its processes, and the adversary sees the same events, leakage included. The instance has these terms.

- **Committees and corruption.** The family of committees and the corrupt parties are fixed ahead, each committee within its bound.
- **Board.** An ideal resource holds the parties' ML-KEM keys and the public parts of stored shares that honest parties wrote. It stands for the operator of Moulin/Game and departs from the common game's rule on ideal resources: a new party starts only on a name that an honest party wrote, the list of these names goes to honest parties alone, and keys and names arrive with no delay, with one key of a corrupt party for all.
- **Coins and clones.** The adversary chooses the coins of runs, never the same twice for one party, and clones no process. A key generation that has reported its key takes no further call.
- **Approvals.** Only a command to sign calls `begin`. A party does not compare the key that the command names with the key of its batch, so a win counts only if no party answered a command that named another key.
- **Goals.** `unexcused` is a valid signature under a key that was born, on a message that no committee of the family excuses at level 1, counted at approval. `atHome` is the common game's own win at level 1, where each approval of the message under the key names the committee that made the key. The plain win at level 1 has no bound here: new parties of a resharing note no key, so the common game counts the signatures of a later committee as forgeries.
- **Adversaries.** They are classical, and each of their draws takes finitely many values with rational chances.

## Limits

No theorem shows that the programs reach a signature in the common game; the theorems on honest runs are stated for Moulin/Game. The adaptive, quantum, timed and sponge forms of the game have no theorem here, although all of them use the same verifier. No theorem here covers ML-KEM, the samplers and encodings used only by the parties, or the statements of MLWE and SelfTargetMSIS, which each development writes for itself.

## Evidence

The bounds of `sameVerify` are attainable (`bounded`); one turn or byte more or less falsifies its equation (`boundsMatter`). [A toy party](all/Bridge/Witness.lean) under an always-accepting verifier satisfies the premises of `contained` (`premises`). With a threshold of three and one corrupt party, a written adversary wins both goals after one approval (`reached`) and loses them after two (`excused`), and commands naming another key void its win (`misnamed`). An old and a new party answer the start of a resharing (`moved`), and the scheme admits the set-up, the four starts and every later call (`admits`). `program` bars no step (`unbarred`). Under some calling program, the rules in `binary` bar no set-up, start or call of the stated sizes ([`moves_open`](../shared/all/lean/MoulinBinary/Witness.lean)). [The list of written changes](../mutants.txt) plants 25 faults in the definitions of both developments and of the scheme. The build rejects them all, 16 at a proof in this folder and nine at a lemma below it ([record](../../results/mutants-machine-planted.txt)).

## Checking

    (cd ../../lean && lake exe cache get)
    for s in build audit basis lock replay; do ../check.sh $s WORK bridge/quorum-65 || break; done

[build.py](../build.py) builds the folder once per program, atop Mathlib's compiled files and the modules of that program, of Common and of Fips204 that the statements and proofs import. The text lives in `all/`; the few lines that differ live in `quorum/`, `chained/` and each program's folder. The build compares Mathlib's revision with [the manifest](../../lean/lake-manifest.json) and trusts its compiled files without scanning, hashing or replaying them. `program` and `binary` import the proofs of the bounds; if the program's folder is built in WORK, the build takes their objects from there. The rest needs at most 3 core-hours from source with replay.

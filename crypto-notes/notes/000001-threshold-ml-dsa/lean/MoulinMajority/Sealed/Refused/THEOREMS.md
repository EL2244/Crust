# Theorems of this folder

Design or topic: Majority Moulin.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`meets`](Main.lean#L4) | [`Meets`](Statement.lean#L26) | In the game of MoulinMajority.Sealed.unforgeable, neither the steps nor the model read the threshold or the parties of the old committee in a command to move a key, and each machine answers such a command with nothing and keeps its state. | 1980 |
| [`stricter`](Main.lean#L5) | [`Stricter`](Statement.lean#L31) | In the game of MoulinMajority.Sealed.unforgeable, each adversary wins at least as often when commands to move a key name a void committee in the log; for an adversary that sends one command and returns a fixed output, a command to an honest member to move the key from its committee to one with no party and threshold 0 gives chance 0 at level 0 in the game as it stands, and on the stricter win any one command leaves the chance as it is with no command. | 2152 |
| [`unforgeable`](Main.lean#L6) | [`Unforgeable`](Statement.lean#L36) | In the game and under the premises of MoulinMajority.Sealed.unforgeable, its bound holds at the same counts also when commands to move a key during play, which the machines ignore, do not make it count as lost (each still counts as a step, the budget on forks stays, and games in which parties reshare are outside), at the adversary behind a program that writes a void committee into them and adds no call and no step; the forms that count forked signers are not restated; as written the work of the reduction is cubic in the steps, over 2^172 at 2^59 steps, which voids a sum over 2^23 keys at the core-SVP estimate of 181.0 bits and the term of one key at 164.3 bits with a quantum sieve, and at 2^128 calls its scans of lists alone void the term of one key at 181.0 bits from about 2^48 steps, with private oracles free (by hand). | 3149 |
| [`unforgeable_quantum`](Main.lean#L7) | [`UnforgeableQuantum`](Statement.lean#L41) | In the game and under the premises of MoulinMajority.Sealed.unforgeable_quantum, its bound holds at the same counts also when commands to move a key during play, which the machines ignore, do not make it count as lost (each still counts as a step, the budget on forks stays, and games in which parties reshare are outside), at the quantum adversary inside a program that writes a void committee into them and adds no call and no step; the forms that count forked signers are not restated; as written the work of the reduction is cubic in the steps, over 2^172 at 2^59 steps, which voids a sum over 2^23 keys at the core-SVP estimate of 181.0 bits and the term of one key at 164.3 bits with a quantum sieve, and at 2^128 calls its scans of lists alone void the term of one key at 181.0 bits from about 2^48 steps, with private oracles free (by hand). | 3227 |

## Witness

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`splits`](Witness/Main.lean#L4) | [`Splits`](Witness/Spec.lean#L13) | Witness: for some set-up that meets Setup.Ok (the other parts of Fits are not shown), some adversary that sends one command to move the key to a committee with no party and threshold 0 and then returns a fixed output has chance 0 at level 0 in the game of MoulinMajority.Sealed.unforgeable, and a chance above 0 at each level on the stricter win, in which commands to move a key do not make it count as lost; the split is shown at level 0 alone, and the positive chance rests on one chosen table and a zero key, with no corrupt party. | 2154 |

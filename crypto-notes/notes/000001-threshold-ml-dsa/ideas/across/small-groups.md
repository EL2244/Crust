# Small groups: minimum communication per signature

We determine which of Rime (plain, with [accept bits first](../../terms.md#accept-bits-first) and on a ramp), Pingo, Ogive, Frazil and Serac sends the fewest bytes under the ML-DSA-65 verifier as standardised and one long-term key, for threshold groups of 3 to 13 parties whose key holders have an honest majority. We compare them on [rungs](../../terms.md#rung) 1, 2 and 3 of [the ladder](../../security/ladder.md), each with two, three and five rounds after the message. The designs under comparison are presented in [Rime](../test-split/rime.md), [Ogive](../test-hidden/ogive.md), [Pingo](../test-hidden/pingo.md) and [Frazil](../test-hidden/frazil.md). Later sections cover variants that lower cells, sketches that might, and approaches that fall behind. [The list of terms](../../terms.md) defines the names that recur.

An ML-DSA threshold signer goes on making *attempts* (one nonce with one challenge) until an attempt passes the rejection test. It releases the response of the passing attempt and withholds the responses of the others. Small groups prepare attempts in either of two ways, which put their costs in different places.

- **Local nonces.** In Rime, Pingo and Ogive, signers draw their nonces independently. The cost is low when the drawing parties are few.
- **Shared nonces.** In Frazil the parties compute one common nonce together, in a circuit. Its cost is low only when extra parties are present to split the work of the circuit's gates.

Which signer sends the fewest bytes is therefore decided by the group, through three parameters: how many parties are corrupt, the rung of the proof's assumption, and, most of all, which parties are online in the rounds after the message. Table 1 records the result for each case, and the subsections that follow define its entries.

## Minimum bytes by group, participation and rung

**Groups.** A group written "3 of 5; 2" has five key holders, any three of whom can sign and two of whom may be corrupt. $`T`$ is the number of signers (3 here) and $`f`$ the number of corrupt parties (2 here).

**Rungs.** The verifier is FIPS 204 as published, in all cases. The assumption behind the threshold signer's proof does vary, and the ladder classifies it. Rung 1 adds no assumption to the standards, rung 2 assumes the lattice problems that underlie ML-DSA-65, and rung 3 assumes MLWE at other distributions or sizes. Table 1 gives each rung a column, and the intersection of one row with one column is a *cell*.

**Rounds.** We count rounds from the arrival of the message. A cell holds three figures, for schedules averaging 2.15, 3.2 and 5 rounds. We call these two, three and five rounds, and write a cell's figures as a; b; c, in that order.

**Bytes.** A figure is the number of kB that the busiest party sends per signature after the first, and the first signature costs more. Everything prepared before the message is counted in it.

**Participation.** A group spans several rows, one row to each mode of participation, and the mode appears in the second column.

- A count with nothing added, for instance "three" or "all four", refers to the parties that take part before the message as well as after it.
- "Two after the message" (or three) leaves it to the design what happens before the message: in Frazil all holders prepare, and in Rime no party helps.
- "All prepare, any three sign" means that each holder prepares before the message and that any three of them sign after it. "A named three" denotes a fixed set of three.

A design that needs only $`T`$ parties applies as well to the rows under it in the same group. If it keeps a supply of prepared attempts, it then needs as many supplies as there are signer sets, but the spare commitments of Rime, bits first and the ramp leave the signer set unspecified unless sessions are bound ([Rime and bits first](../../specs/rime.md#8-a-signing-session), [the ramp](../../specs/rime-wider.md#bound-sessions)).

**Designs with figures.** Figures are given for six designs, and one for [Serac](../test-hidden/serac.md).

- **Frazil** means [Frazil](../test-hidden/frazil.md) together with its [*five levers*](../../proofs/frazil-levers.md), a named group of optimisations that make its nonce circuit and some of its messages shorter. On rung 1, Frazil's figure is the lowest in all cells but one: for 2 of 3 with two parties online, Serac sends less in five rounds. No other rung-1 cell names the design behind its figure.
- **Rime** refers to [Rime](../test-split/rime.md) on [stock pieces](../../terms.md#piece), with no [helper](../../terms.md#helper) and two rounds per session; **bits first** is [Rime with accept bits first](../test-split/rime-shorter.md#accept-bits-before-responses), whose signers announce which attempts passed before they send their response. Both opt for [fewer attempts](../../specs/rime.md#8-a-signing-session): each key sets a number of attempts greater than $`T`$, and smaller sessions send less but fail more often. The theorems cover this option.<sup>[proof](../../proofs/rime.md#4-the-theorems); Lean for forgery in [Rime](../../lean/Rime/Main.lean#L31 "Rime.unforgeable") and [with bits first](../../lean/Rime/Main.lean#L42 "Rime.acceptBitsFirst"), static, at a number fixed ahead</sup>
- **Ramp** is [Rime on a ramp](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority), which relaxes its tests under an honest majority and sends accept bits first. It achieves three rounds by running two or three sessions in parallel, each run as specified.
- **Ogive** is [Ogive](../test-hidden/ogive.md). Pairs of parties hold its nonce pieces, and its attempts are tested sequentially. When one party is corrupt, Ogive wastes no commitment. It comes in a form for three signers and in a form for two pairs. Its cells are computed with [images on a grid](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose), which make commitments shorter.
- **Pingo** means [Pingo](../test-hidden/pingo.md), or [Pingo for helpers](../test-hidden/pingo-wider-check.md) in rows where all parties take part. In that form any $`T`$ approve, and in groups of seven to 13 holders the sets of $`2f + 1`$ that carry out the work rotate.<sup>[computed](../../code/calc/variants/small_groups_ramp_pingo.py)</sup> With five rounds on rung 3, Pingo sends 13.7 kB for 7 of 10 and 17.7 for 9 of 13.<sup>[computed](../../proofs/pingo.md#7-rows-and-costs)</sup>

The two-pair form of Ogive has a *key on teams*: each of two teams holds one *piece* (a short part of the key, known to those who hold it), and two parties from each team take part.

In the rung-3 column an italic *shifts* marks a figure for which [a rebalanced key](../test-split/rime-shorter.md#rebalanced-key), also on fewer attempts, or [share estimates](../test-split/rime-shorter.md#share-estimates) send less than the designs listed above.<sup>[computed](../../code/calc/rime/cells.py)</sup> Both Rime variants have specifications ([key](../../specs/rime-variants.md#3-gaussian-pieces), [estimates](../../specs/rime-variants.md#5-estimates-of-the-share)) and proofs.<sup>proof: [key](../../proofs/rime-variants.md#3-gaussian-pieces), [estimates](../../proofs/rime-variants.md#5-estimates-of-the-share)</sup> [Other variants](#variants-and-sketches-that-move-cells) would bring down more figures, which carry no mark.

The cheapest designs in three rounds:

- When one party is corrupt, **Ogive** sends least on rungs 2 and 3 wherever three parties are online, with 3.6 to 6.2 kB.
- When two parties are corrupt and only three are online after the message, **Rime** is cheapest on rung 2, with 77 kB, and on rung 3 *shifts* send less.
- If only $`T`$ of 7 to 13 parties take part, the **ramp** is cheapest on rung 3, with 34 to 67 kB. If all prepare and $`T`$ of them sign, Frazil with its five levers leads Table 1's designs on rungs 2 and 3 as well, although in the group of seven the ramp is on a par with it.
- **Frazil** is cheapest everywhere on rung 1, with 22 to 136 kB.

| group; corrupt | participation | rung 1 (Frazil) | rung 2 | rung 3 |
|-|-|-|-|-|
| 2 of 3; 1 | two after the message | –; 128; 109 Serac | 31; 18 Rime; 14 bits first | *shifts*; *shifts*; ← |
| | the third helps | 84; 62; 57 | 31 Rime; 5.5; 5.2 Ogive | *shifts*; 4.4; 4.1 Ogive |
| 3 of 4; 1 | three | 95; 72; 67 | 93 Rime; 5.9; 5.5 Ogive | *shifts*; 4.5; 4.3 Ogive |
| | all prepare, any three sign | 56; 39; 35 | ←; 5.9; 5.5 Ogive | *shifts*; 4.5; 4.3 Ogive |
| | all four | 54; 38; 34 | 11.0; 4.3; 4.1 Ogive | 7.7; 3.6; 3.5 Ogive |
| 3 of 5; 1 | three | 98; 75; 70 | ←; 6.2; 5.7 Ogive | *shifts*; 4.7; 4.4 Ogive |
| | all prepare, a named three sign | 51; 38; 35 | ←; 6.2; 5.7 Ogive | ←; 4.7; 4.4 Ogive |
| | all five | 51; 38; 35 | 11.0; 4.3; 4.1 Ogive | 7.7; 3.6; 3.5 Ogive |
| 3 of 5; 2 | three after the message | –; 136; 125 | 137; 77 Rime; 43 bits first | *shifts*; *shifts*; *shifts* |
| | all five | 109; 84; 80 | 82§; 77 Rime; 13.0 Pingo | *shifts*; *shifts*; 9.5 Pingo |
| 5 of 7; 2 | five | 109; 84; 80 | ←; ←; 13.7 Pingo | ←; 34 ramp; 10.0 Pingo |
| | all prepare, any five sign | 50; 33; 29 | ←; ←; 13.7 Pingo | ←; ←; 10.0 Pingo |
| | all seven | 48; 31; 29 | ←; ←; 9.8 Pingo | ←; 25§ ramp; 7.2 Pingo |
| 7 of 10; 3 | seven | 111; 84; 81 | ←; ←; 39.5 Pingo | ←; 44 ramp; 13.7 Pingo |
| | all prepare, any seven sign | 44; 26; 24 | ←; ←; ← | ←; ←; 13.7 Pingo |
| | all ten | 42; 25; 23 | ←; ←; ← | ←; ←; 9.7 Pingo |
| 9 of 13; 4 | nine | 113; 84; 81 | ←; ←; ← | ←; 67 ramp; 17.7 Pingo |
| | all prepare, any nine sign | 42; 23; 20 | ←; ←; ← | ←; ←; 17.7 Pingo |
| | all 13 | 40; 22; 20 | ←; ←; ← | ←; ←; 12.3 Pingo |

**Table 1.** kB sent by the busiest party for each signature after the first, averaged over turns, at a mean of 2.15; 3.2; 5 rounds after the message, with spare commitments prepared. Preparation is included: Pingo with [pools](../../terms.md#batch) of 1,000 attempts, Ogive with pools of 1,024 kits (the truth tables of its test), Frazil in batches of 36. One-time costs are excluded. A name follows the figures it refers to; *shifts* is defined above and § below. An arrow means that no design named above, under its specified coordinator, sends less on this rung than the figure to the left. A dash means that no design named above has a form for these rounds on this rung: in Frazil [on deposits](../../proofs/frazil-alone.md#4-rows-and-costs), where helpers leave values with the coordinator before the message so that $`f + 1`$ sign alone, two rounds do not pay. A figure of Rime or bits first takes the one size of session that sends least within these rounds: 7, 3 and 3 attempts at 2 of 3, 23 at 3 of 4, and 36, 14 and 10 at 3 of 5. At 3.2 and five rounds three to five sessions in ten fail and are repeated. The 18 and the 14 at 2 of 3 take only 2.9 and 3.9 rounds, on the smallest session that the option allows. Each session takes an [approval](../../terms.md#approval), so a signature takes 1.1 approvals at 2.15 rounds, 1.4 to 1.9 at 3.2 and five, and about three on the ramp. At 3 of 4 in two rounds the 93, and the *shifts* where all prepare, are level with Frazil: a rate of combining 0.005 lower turns each lead.<sup>computed: [Rime and bits first](../../code/calc/rime/cells.py), [Pingo](../../code/calc/variants/pingo_costs.py), [Pingo among five](../../code/calc/variants/helped_costs.py), [Pingo in turns](../../code/calc/variants/small_groups_ramp_pingo.py); estimated from counts: [the ramp](../../code/calc/variants/small_groups_ramp_pingo.py), [Ogive](../../code/calc/variants/ogive_costs.py), [Ogive among three](../../code/calc/variants/ogive_on_rows.py), [Frazil for a named set](../../code/calc/variants/small_groups_costs.py), [Frazil](../../code/calc/variants/frazil_levers_costs.py), [Frazil on deposits and Serac](../../code/calc/variants/moulin_alone_costs.py)</sup>

Each figure is that of the cheapest design above (Rime, bits first and the ramp under a coordinator that runs with no signer and asks for responses as specified), taken in a form that has a written proof for $`2^{64}`$ attempts or more and lets any $`T`$ parties approve. Two designs are exceptions to the second of these requirements.

- **Frazil.** With more than $`T`$ parties online, all its honest signers approve, or a named set signs, as in the groups of ten and 13. If all are willing to approve, the three forms of Rime let every set of $`T`$ sign in rotation without any added step, so that a party sends the share $`T/N`$ of a figure. Under this rotation, Rime sends 21 and 12 kB among three and 82 and 46 among five in two and three rounds; in three rounds, the ramp sends 25, 31 and 46 among seven, ten and 13. The mark § labels such a figure where only it passes a figure of Frazil in which all approve.
- **Ogive among all five, with one corrupt party.** Its two teams have two and three members. The larger team's three members, who make up one of the ten sets of three, cannot be the approvers. The form for three signers covers all sets there, with [a separate key](../../specs/ogive.md#4-keys).

When only $`f + 1`$ parties sign, the Frazil entry is its [form on deposits](../../proofs/frazil-alone.md#4-rows-and-costs) without levers.

These cells come down under any of three choices, each of which keeps the bounds on forgery intact. [When the coordinator runs with one of two signers](../test-split/one-round.md#two-signers), it [saves a round](../../specs/rime-variants.md#7-two-signers-save-a-round) in each session, so that the 18 and the 14 at 2 of 3 take 1.4 and 2.5 rounds.<sup>[proof](../../proofs/rime-variants.md#8-two-signers-save-a-round); [computed](../../code/calc/rime/cells.py)</sup> If it runs with one of three, that signer can [answer first](../../specs/rime.md#8-a-signing-session), leaving the other two to send 102 and 57 kB rather than 137 and 77.<sup>[proof](../../proofs/rime.md#4-the-theorems); [computed](../../code/calc/rime/cells.py)</sup> In either case the signer that the coordinator runs with counts as honest only if the coordinator cannot read its memory. The coordinator may also ask for fewer responses than specified, since the games of [Rime](../../proofs/rime.md#3-the-model) and [the ramp](../../proofs/rime-wider.md#44-the-game) hand it to the adversary. With fewer responses, bits first sends 13 kB instead of 14 at 2 of 3,<sup>[computed](../../code/calc/rime/cells.py)</sup> and the ramp 32, 43 and 66 in place of 34, 44 and 67.<sup>[estimated](../../code/calc/variants/small_groups_ramp_pingo.py)</sup> The 32 is level with Frazil where seven prepare.

## Effect of rounds, corruption threshold and rung

### Three rounds with one corrupt party

With one corrupt party and three online, three rounds cost hardly more than five. At 2-of-3 on rung 2, Ogive [on a grid](../test-hidden/ogive.md) sends a computed 5.5 kB over three rounds and 5.2 over five. The difference is small owing to how a signer with local nonces finishes early. The signer opens commitments to many attempts in one batch so that the run closes after three rounds. Any commitments not yet used when the first attempt passes can be reused, but only where no corrupt party is able to claim that a passing attempt failed. With one corrupt party, pairs prevent that claim, and a test on shares prevents it in general.

When one party is corrupt, Ogive cuts the three-round cells on rung 2 by seven to nine tenths. Without Ogive, Rime would have three parties send 18 kB at 2 of 3 and 53 at 3 of 4, and Frazil would have them send 75 at 3 of 5.<sup>[computed](../../code/calc/rime/cells.py)</sup> The five levers shave a fifth to over two fifths off Frazil in these rounds.<sup>[computed](../../code/calc/variants/frazil_levers_costs.py)</sup>

### Three rounds with two or more corrupt parties

Once two or more parties are corrupt, local nonces make three rounds much dearer than five. If only three signers take part at 3 of 5 on rung 2, they send 77 kB in three rounds, 1.8 times the 43 they send in five. With all five online and any three approving, the gap grows to a factor of six: 77 kB in three rounds, next to Pingo's 13.0 in five. On rung 3, the ramp sends more than three times Pingo's five-round figure.<sup>computed: [Rime and bits first](../../code/calc/rime/cells.py), [the ramp and Pingo](../../code/calc/variants/small_groups_ramp_pingo.py)</sup> With [local tests](../../terms.md#local-test), the commitments that outlast a pass are lost. [Nonces handed on](../test-hidden/handed-nonces.md) are an idea for winning them back through a test on shares. In its specified form Pingo runs four or more rounds. Given five rounds, it comes first in fifteen cells.<sup>[computed](../../proofs/pingo.md#7-rows-and-costs)</sup> Frazil's nonce is shared, and that keeps the extra cost of going from five rounds to three at 13% or less.

### Two rounds

With two rounds the cost is still high. Since no round is left for announcing which attempt passed, each listed attempt must include its response, or garbled tables. Among four or five parties with one of them corrupt, two pairs under Ogive send 11.0 kB on rung 2 and 7.7 on rung 3. Packing responses on a grid, [Rime in turns](../test-split/rime-in-turns.md) is within 4% of these figures among four and undercuts them among five.<sup>[estimated](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose)</sup>

### Rung 1 relative to rung 2

The larger the group, the lower the cost of rung 1 relative to rung 2. At 3.2 rounds, Frazil on rung 1 sends:

- when one party is corrupt, six to twelve times as much as the cheapest rung-2 design;
- at 3 of 5 with two corrupt parties, 1.8 times as much, both when only three sign (136 against 77) and when all five approve and Rime's sets rotate (84 against 46);<sup>[computed](../../code/calc/rime/cells.py)</sup>
- from 5 of 7 upwards, at most as much as any of the other rung-2 designs, as marked by the arrows in Table 1.

In five rounds and with two or more corrupt parties, Frazil sends two to six times as much as the cheapest rung-2 design wherever that design has a figure. At 7 of 10, with only seven taking part, the factor is close to two.

### More parties online

Having more parties online lowers the mean. With four or five parties, one of them corrupt, Ogive's work is divided between two pairs. With seven to 13 parties, the sets that run Pingo rotate; each party is active in $`T`$ of $`N`$ turns and holds a separate pool for every set it belongs to.<sup>[computed](../../code/calc/variants/small_groups_ramp_pingo.py)</sup> Both arrangements impose stronger requirements on the group.

- Losing any one team ends a key held on teams.
- The rows in which all holders prepare have a like limit: under [Frazil](../test-hidden/frazil.md), one holder lost for good ends the key once the supply is spent.
- With all five parties, the larger team's three members cannot act as the approvers, which leaves one of the ten sets of three unable to sign.
- Under Pingo, an approval coming from outside the working set names the group's description, the key and the message, but no signer set. This provides [level 1](../../specs/definitions.md#forgery) in the definition of a forgery.<sup>[proof](../../proofs/pingo-helpers-notions.md#4-levels)</sup>

## Costs other than bytes sent

Sent bytes are not the only cost. Table 2 lists further costs for the designs that have figures. Its final row gives the number of parties whose stores (the secrets they keep) reveal the key when read together.

| | Rime, bits first, ramp | Pingo | Ogive | Frazil |
|-|-|-|-|-|
| a supply serves | all sets, or one with [bound sessions](../../specs/rime.md#8-a-signing-session) | one set | one set | all sets, or one‡ |
| rounds before the message | one for a session | [about 37](../../proofs/pingo.md#8-rules-attacks-and-limits) | [31 or 32](../../specs/ogive.md#1-overview) for a pool among three, and two for a block | [85 or more](../../proofs/frazil-levers.md#9-limits-and-credit) for a batch, or [73](../../proofs/frazil.md#6-rows-and-costs) [on deposits](../../proofs/frazil-alone.md#4-rows-and-costs) |
| bytes received | a half to nine tenths of what is sent ([Rime and bits first](../../code/calc/rime/cells.py), [the ramp](../../code/calc/variants/small_groups_ramp_pingo.py)) | [1.3 to 2 times](../../proofs/pingo.md#7-rows-and-costs) what is sent | [1.0 to 1.3 times](../../code/calc/variants/ogive_costs.py) what is sent | [56 to 80 kB](../../proofs/frazil-levers.md#7-what-each-lever-saves) at 3.2 rounds, or [106 to 107](../../proofs/frazil-alone.md#4-rows-and-costs) on deposits |
| a key lasts | $`2^{64}`$ sessions; on a ramp [restarts of <i>N</i> − <i>T</i> + 1 parties](../../specs/rime-wider.md#8-what-the-caller-must-ensure) end signing under a generated key | $`2^{72}`$ attempts and $`2^{64}`$ proved or answered blocks | $`2^{70}`$ attempts among three, about $`2^{67}`$ for two pairs | $`2^{65}`$ attempts |
| stores that give the key | $`T`$ under Rime and bits first; on a ramp $`T`$ at most, and [the theorem ends at <i>f</i>](../../proofs/rime-wider-stores.md#4-limits) | with helpers, those of $`f + 1`$ [keepers](../test-hidden/pingo-wider-check.md#background-from-pingo) [sign with no approval](../../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits); the key from $`f + 1`$ with $`f + 1`$ active, else [with recorded releases](../../code/experiments/attacks-pingo/tests/regress_stores.rs): 2,000 on a [covering](../../terms.md#covering) at 7 of 10, and 200,000 with turns at 9 of 13 ([in a model](../../code/calc/security/attacks-pingo-stores.py), one key each) | [3 of 3 and 10 of 10 sets of two forge among three signers, and 4 of 6 among two pairs](../../code/experiments/attacks-pingo/tests/ogive/duties.rs) | $`f + 1`$ ([attack](../../code/experiments/attacks-frazil/tests/stores.rs)) |

**Table 2.** What differs between the designs besides bytes sent. ‡ One set where only $`T`$ take part or a set is named.

- *Concrete security.* With three Ogive signers, the reduction loses between 1.6 and 2.2 bits [at an advantage of 2<sup>−204</sup>](../../proofs/ogive.md#2-three-signers-under-one-test). On stock pieces, three signers at 3 of 5 trail a standard key by 1.5 bits, and two pairs trail it by 0.6 bit. At 3 of 5, Rime is 0.6 bit weaker than a standard key and bits first 0.3 bit weaker; at 7 of 10 and 9 of 13 the ramp is [1.6 bits](../../proofs/rime-wider.md#7-the-grid-step-the-samplers-and-the-margins) weaker.<sup>[estimated](../../security/margins.md#variants)</sup> Pingo, and Frazil at three rounds or more, pick up extra terms of $`2^{-94}`$ to $`2^{-91}`$ with each key.
- *Time.* At these sizes a [Frazil](../../benchmarks/designs/frazil.md) or [Pingo](../../benchmarks/designs/pingo.md) party uses less than 0.1 s of CPU time on each subsequent signature. [Ogive](../../benchmarks/designs/ogive.md) is done in about 10 ms or less when pools are full, and [Frazil with its levers](../../benchmarks/designs/frazil-levers.md) in less than 0.06 s.<sup>measured</sup> The Frazil timings use streams generated by AES, and those streams come with [premises on the cipher](../../proofs/frazil-streams.md#1-the-theorems). A first signature demands [14 kB with probability 0.88, or 21 kB with 0.96](../../proofs/ogive.md#4-rows-and-costs), under Ogive at 3 of 5, and [0.04 to 0.25 MB under Frazil](../../proofs/frazil.md#6-rows-and-costs).
- *Cloning.* Each signer guards its nonces with records held in memory. Hence one party that is cloned or reset, in concert with $`f`$ corrupt parties, can expose the key:
  - under Frazil, and under Rime and bits first when $`T = f + 1`$, as [runs](../../code/experiments/resets) and [a count for Frazil](../../code/calc/security/randomness-frazil-lists.py) show;
  - under Pingo, [across many signatures](../../code/calc/security/randomness-pingo-copy.py), when $`f + 1`$ are active;
  - under Ogive among three if its bytes repeat, in which case roughly a thousand lists reveal a piece ([attack](../../code/experiments/attacks-pingo/tests/ogive/three.rs)).

  Frazil's form that is protected against cloning comes with [no lever](../../specs/frazil.md#12-option-five-levers). [Ogive tolerates one cloned signer](../../proofs/ogive-cloning.md) per pool. With three signers this requires that no pool be cloned, or started twice on equal bytes, while it is being made, and that every honest signer except one draw a fresh string for its toss. With two pairs, the pair of a team with no corrupt party must keep one party that is not cloned on the pool.<sup>[proof](../../proofs/ogive-cloning.md)</sup>
- *Ogive among four and five.* Two pairs require two parties per team, and their cells depend on Rime's printed parameter sets. If every party is willing to approve, three of them can run Ogive, rotating over sets. At 3.2; 5 rounds, the amount sent is:
  - with five parties, 3.7; 3.4 kB on rung 2 and 2.8; 2.7 on rung 3;
  - with four, 4.4; 4.1 on rung 2 and 3.4; 3.2 on rung 3.<sup>[estimated](../../code/calc/variants/small_groups_cells.py)</sup>
- *[A centred parameter set](../test-hidden/glaze-centred.md)* is left out of the cells. It permits wider nonces, which would save attempts, but requires a public file.

## Proofs and implementations

Every figure comes from a form that has a proof. [Rime and bits first](../../specs/rime.md), [the ramp](../../specs/rime-wider.md) at 7 of 10 and 9 of 13, and Pingo [on ramp keys](../../specs/pingo.md) and [among five](../../specs/glaze-helped.md) are specified and implemented. Three of their forms are proved for printed parameter sets but lack a specification: Pingo [on standard keys](../../proofs/pingo.md#7-rows-and-costs) among seven and ten, Pingo [in turns over sets](../../proofs/glaze-helpers-whole.md#4-the-theorems), and the ramp [at 5 of 7](../../proofs/rime-wider-own-test.md#4-rows). Serac's cell runs [attempts in blocks](../../proofs/frazil.md#7-short-circuits-serac-in-blocks-and-what-dropped-rules-give-away). Ogive is [specified](../../specs/ogive.md) and [implemented](../../code/ogive). Frazil, with its five levers, is [specified](../../specs/frazil.md#12-option-five-levers) and implemented for the parameter sets in its specification, in which every holder prepares and no set is named ([runs](../../benchmarks/designs/frazil-levers.md)). No specification exists for its forms [on deposits](../../proofs/frazil-alone.md#4-rows-and-costs), with levers for a named set, or among preparers named by batch.

[Both theorems of Ogive](../../lean/Ogive/Main.lean) have Lean proofs, in a model with an ideal key, ideal kits and ideal keys for parties, pairs and sets. Lean also covers [the static bounds of Rime and bits first](../../lean/Rime/Main.lean) for each session size in the table, fixed in advance, and [a bound on forgery for Pingo](../../lean/Pingo/Main.lean) in its plain form, with a dealt key and without helpers. The [Lean model of Frazil](../../lean/MoulinTables/Main.lean) includes none of the five levers.

These Lean proofs depend on a few bounds particular to them. In Rime's model the signer used with the [identity keys](../../terms.md#identity-key), ML-DSA-87, may abort (the crate does so after 1,000 passes), ending that run. Bounds that end at ML-DSA-87's game include a term for the chance of an abort, and no theorem bounds that chance. For recovery data of other groups' descriptions, Rime's bound treats the random values of the identity signer as coming from a fixed list, and assumes that one of them always gives a signature ([bounds](../../lean/BOUNDS.md#s13), [the cap](../../lean/BOUNDS.md#s14)). Frazil's [engine](../../terms.md#engine) has two models, and in both a party reads from streams whose length is fixed. In the model of the specified engine, a party whose stream runs out reads zeros, and the figures for that engine assume that at most a fraction $`2^{-260}`$ of the streams run out. In the other model the party gets an ideal uniform tuple, and that chance appears in no claim ([streams](../../lean/BOUNDS.md#s15), [the stand-in tuple](../../lean/BOUNDS.md#s16)).

The cited proofs assume static corruption, classical oracles and exact sampling, and they work with parameter sets that are computed or fitted. Rime, bits first, the ramp, Pingo, Ogive and Serac as specified are also covered by proofs for adaptive corruption and quantum queries, under [the conditions in the coverage table](../../security/coverage.md). Frazil with levers or on deposits is open in both respects. Three points further limit the proofs or the figures.

- Under bits first and on the ramp, a set [accept bit](../test-split/rime-shorter.md#accept-bits-before-responses) counts as a release. This gives a weaker notion of signing, in which an announced attempt counts as signed. In both forms, the proof loses 66 to 67 bits on SelfTargetMSIS at $`2^{64}`$ sessions under [a count by responses](../../proofs/rime-answered.md#1-wins-and-theorems).
- The figures for Rime's three forms count the messages in their specifications, at sizes and numbers of sessions that no run covers. At other sizes the count and the runs differ by no more than 3%, for [Rime](../../benchmarks/designs/rime.md) and [bits first](../../benchmarks/designs/rime-flags.md) at 2 of 3 and 3 of 5, and for [the ramp](../../benchmarks/designs/rime-majority.md) on one session at a time, in roughly five rounds, at 7 of 10 and 9 of 13.<sup>computed: [Rime and bits first](../../code/calc/rime/cells.py), [the ramp](../../code/calc/variants/small_groups_ramp_pingo.py)</sup>
- Pingo's figures describe its plain form, whose [runs](../../benchmarks/designs/pingo.md) sent 4 and 6% more at 7 of 10 and 9 of 13. Without helpers, the default form in its specification adds 2 to 4%.

## Comparison with other designs

[Published signers](../published/published-stock.md) have a separate list. [Quorus 2.0](../../references.md#quorus-2) gives its bytes as ratios, so it has no count to set beside a cell.

- [THED](../../references.md#thed), the source of the encrypted nonce that Graupel builds on, sends less than many cells. [Counting from its figures](../../benchmarks/published.md#thed), we get 27 kB in 2.3 rounds for up to 128 signers. This holds at ML-DSA-44 and against passive parties, and the signature is computed by a mechanism on rung 4b, for which no reduction is known.
- [TALUS](../../references.md#talus) sends 3,680 bytes for the response alone, and retires a key after about $`2^{14}`$ attempts.

Two designs of ours are built for other goals, and both tolerate the corruption of all parties but one: [Rime under two counts](../test-split/rime-capped-levers.md) under a limit on signatures, and [Graupel](../test-hidden/graupel.md) on rung 4b. With seven signers or fewer, Graupel sends 34 to 36 kB in 3.2 rounds (four attempts at once, in batches of four blocks), 21 to 22.5 kB in four rounds and 16 to 17 kB in six.<sup>computed: [at once](../../code/calc/graupel/at_once.py), [costs](../../code/calc/graupel/costs.py)</sup> [With tokens](../test-hidden/graupel-turns.md), it sends less but needs one more round, and run in turns it sends less on average.

## Variants and sketches that move cells

The variants below could lower some cells, and this page gives none of them a figure. Apart from the item on Rime, which states what is proved, the other items are based on sketches.

- *Ogive, with one corrupt party.* Three options are meant to save bytes: packed responses among two pairs, a verdict with no pad on the score, and three pairs with local tests in two rounds.<sup>[sketch](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose)</sup>
- *Rime.* A [rebalanced key and share estimates](../test-split/rime-shorter.md#rebalanced-key) have both a proof and [an implementation](../../code/rime/README.md#suites-and-functions), and they reduce the figures marked *shifts*. If more than $`f + 1`$ parties are online, [turns](../test-split/rime-in-turns.md) spread its messages out, and [packed responses, a grid and second listings](../test-split/packed-responses.md) make them shorter, also on a ramp. None of these is implemented.<sup>proof: [turns](../../proofs/rime-in-turns.md#3-the-model-and-the-theorems), and [the three changes](../../proofs/packed-responses.md) given exact draws; second listings in turns for too few approvals only</sup> With them, many figures on rungs 2 and 3 would come out lower, and several arrows would be filled.<sup>[estimated](../../code/calc/variants/packed_responses_costs.py), on a model [7 to 17% under the ramp as specified](../../code/calc/variants/frazil_lead_costs.py)</sup> On rung 2, [shaped nonces](../test-split/rime-shorter.md#further-optimisations) would make its test pass more often, and their proof on stock pieces is a conjecture.
- *Second listings in Pingo* about double its statistical loss. On the four parameter sets with all signers active at 7 of 10 and 9 of 13 this passes the bound of the theorem, so each would need more attempts.<sup>[sketch](../../proofs/packed-responses.md#4-second-listings)</sup>
- *Frazil on rung 1* could add a setup confined to the preparing parties, the levers applied to [the form on deposits](../../proofs/frazil-alone.md), [moved nonces](../test-hidden/moved-nonce.md) combined with the levers, or [further levers](../../proofs/frazil-levers.md#7-what-each-lever-saves). None of these four options has a proof.

## Variants that do not help

- *Pingo.* Four options do not improve on the cells of Table 1.
  - [A ranked pick](../test-hidden/glaze-ranked-pick.md) among several challenges pays off only with more rounds and where a pass takes many attempts. By [a rough count](../../code/calc/variants/wider_check_levers.py) it saves nothing below ten rounds at 7 attempts per pass, and 12 to 22% from ten rounds upwards at 15.
  - [The draw on a grid](../../proofs/packed-responses.md#3-the-grid-under-a-lasting-key) does not fit [Pingo](../test-hidden/pingo.md)'s latent (the hidden vector from which a signer builds its nonce), and whether a draw along a tree fits is open.
  - Under a long-term key, two optimisations of [Rime under two counts](../test-split/rime-capped-levers.md) are not worthwhile. With a fixed coefficient in the challenge, the selection by hints is lost. With local tests among seven, the fixed coefficient raises 28.7 kB to 34.2 at 3.2 rounds, and if the selection were kept it would save 2%.<sup>[estimated](../../code/calc/variants/packed_responses_costs.py)</sup> A third stage before the message rests on [an open premise](../test-split/rime-capped-levers.md#a-third-stage-under-a-premise) about tails beyond the reach of any check on sampled keys.
- *Frazil.* Two options [save no bytes sent](../../proofs/frazil-levers.md#7-what-each-lever-saves): coin keys expanded after the message (option (5) of its proof) and unseen parts of replies.
- *Ogive.* A joint test among three parties in two rounds needs a response for each listed attempt.

## Open problem

Does any variant in two rounds come with a proof and send under 30 kB at 9 of 13, or under 10 kB among three parties on rung 2?

# attacks-moraine

## Purpose

This folder contains attacks on Moraine in its flat and two-layer forms, run against [their crates](../../aggregate) as built and also against versions from which a single rule has been removed. We refer to such a version as a *twin*. In a twin, every program that enforces the rule leaves it out, for the forms the attack exercises. The adversary's code is identical in the two runs and reads public values only. A forgery is recorded when a check returns a key along with a message that this key never signed. A false digest is recorded when a check accepts a digest from which the security proof's trapdoor extracts no signature that unmodified verifiers accept.

The claims supported by these experiments are set out in [the check against attacks on Fiat-Shamir](../../../security/recursion-fiat-shamir.md), [precomputation](../../../security/precomputation.md), [the list of lines](../../../security/attacks.md) and the duties of callers, for [two layers](../../../specs/moraine-two-layer.md#11-what-the-caller-must-ensure) and for [the flat forms](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure). Terminology is that of the specifications for [two layers](../../../specs/moraine-two-layer.md), [the outer proof](../../../specs/aggregate-proof-system.md), [the inner proof](../../../specs/aggregate-inner-proof.md), [the flat forms](../../../specs/moraine-flat.md) and [unregistered keys](../../../specs/unregistered-keys.md).

## Setup of the variants

Every file in `variants` states which rule it removes and which setup the two runs have in common. Examples of a setup are a probe, a prover that proceeds on a false statement, or a truncated digest. The matching `.out` file records both outcomes; a file naming no rule holds just one run. If a rule is enforced inside a circuit, the proof systems are rebuilt from that run's circuits. When every rule is in place, their keys match the pinned keys, except where both runs alter a circuit or program the digest's matrices.

## Running

From the directory `code`:

    bash check.sh attacks-moraine
    RUSTFLAGS=-Ctarget-cpu=native python3 tools/variants.py experiments/attacks-moraine --keep FOLDER [--only PATTERN]

The default features `two` and `flat` build all provers; `outer`, `module` and `ring` build fewer. The tests make public calls only. Tests lasting minutes are run solely in AVX-512 builds. A full pass over all variants needs roughly two hours on twelve cores and at most 7 GB of memory.

## Results

For each rule, the tables below list what its twin accepts and which variants demonstrate it.

| Rule of the outer proof or of Verify | What the twin accepts | Variants |
|-|-|-|
| the key `st` and the first message hold the statement (from word 32 on) | from an aggregate of one or two signers, or from no witness, a new message under 192 to 256 keys; also near category 3 and for unregistered keys; nothing if one of the two keeps it | `outer-statement*` |
| the hash calls hold the identifier, or the system byte | no new pair; without the identifier, the same keys under other weights | `outer-names-*` |
| the values at the samples are absorbed | a proof on no witness, for 192 to 256 keys | `outer-samples` |
| a path ends in the root | the same | `outer-check-paths` |
| the last test of the opening | the same | `outer-check-last` |
| the accumulator is tested against the tables | a signature on one message for another | `outer-*-accumulator` |
| a nonce passes its test, and spare bits are zero | saved work, or a second encoding | `outer-check-nonces`, `outer-check-spare-bits` |
| the indices of a pair list rise | a pair that nobody signed; the reference verifier needs its step 5 read on sets | `outer-pairs-*` |
| a message has at most 207 bytes | a string of 208 bytes, on the signature of a shorter one | `outer-digest-long` |
| a term list is tied to its key or digest | a false list that meets one evaluation, and under it a new message for 192 or 1,024 keys | `term-list-*` |

| Rule of the inner proof or of the fold | What the twin accepts | Variants |
|-|-|-|
| the inner proof absorbs `md` | messages chosen after the point of the message table, for all keys of the proof | `inner-md` |
| the inner proof absorbs the digest words | a false digest | `inner-digest-words` |
| the checks modulo the second prime | a false digest | `inner-second-prime` |
| the checks modulo the first prime | forgeries with no signature of a listed key | `inner-first-prime` |
| rows of the outer circuit fix square roots | such forgeries, at Verify | `inner-root-rows` |
| the fold absorbs its claims | such forgeries, at Verify; with the values alone left out, the fold passes a false claim and Verify still refuses | `inner-fold-claims`, `inner-fold-values` |
| the fold absorbs `md` | nothing, unless the inner proof leaves it out too | `inner-fold-md*` |
| trees, or all chains, start from the salt | forgeries from three or four stored pairs of rows, at row digests of 64 bits; a salt that is known ahead gives them as built | `inner-tree-salt`, `inner-salt` |
| the salt has 443 bits, and not 20 | the same on the module digest, once a hashed salt is steered in $`2^{18.1}`$ tries | `inner-long-salt` |

| Rule of the flat forms | What the twin accepts | Variants |
|-|-|-|
| the verifier tests `Tv` and `Kv` against its tables | an object made from public keys alone, for all 64 or 1,024 keys | `flat-tables-*` |
| the slot circuit ties c to SampleInBall | the same | `flat-gap-*` |
| each layer of the product trees draws its own map | a false root | `flat-maps` |

| Duty of a caller, or limit | What follows without it | File |
|-|-|-|
| identifier, need, names and weights come from one trusted record, which is not restored; each party calls Verify; an audit takes its own list; a source repeats its header | keys of the attacker pass for honest names, a withdrawn list returns, or honest aggregates are refused | `tests/callers.rs` |
| the identifier is trusted, and not the name of a flat key table | a table of the attacker's keys passes | `plays/callers_name.rs` |
| the signed text names list and threshold, by 64 bytes under a reserved context | a vote counts elsewhere; at 5 bytes two lists share a text after $`2^{20.9}`$ hashes | `tests/callers.rs` |
| one code serves a context, and a record names its application | a vote for 2 of 3 certifies for 1 of 3; one corrupt key signs alone (two layers) | `tests/records.rs` |
| a stored line of intake is tested when it is read, by a digest or by the kept signature | a line filled with bytes 0 or 255, from byte 0 or 32 on, gives a vote with no secret on two layers and three flat forms; zeros from byte 512 give this forger none | `tests/filled_line.rs` |
| a quorum counts one message, each index once and each key once | votes add up under the threshold | `tests/callers.rs`, `tests/flat.rs` |
| the intake of keys tests addresses and asks for a signature | a copy stops the list, keeps its owner out or lowers the need; two keys with one 64-bit address, which both sign, stop Register in two layers and Aggregate in the flat forms with a digest | `tests/callers_lists.rs`, `tests/callers.rs`, `tests/flat.rs` |
| a flat aggregator tests each vote and the identifier of its table | it gives no certificate | `tests/callers.rs` |
| callers hold all systems of a class; nobody can test a drawn salt | verdicts differ; a constant salt passes Rebuild | `tests/callers_lists.rs` |
| the half form proves no count of hints | it takes an attempt that needs 61, which no signature can hold | `tests/flat.rs` |
| unregistered keys bind no count of repeats, and cap each call | a relay adds a repeat; a long message fits with no other | `tests/unregistered.rs` |

Outcomes of the attacks on callers' duties are stored in the `callers-*` variants. What the verifiers read is tallied by three traces. Run on 26 stored aggregates, `trace-outer` shows that opened rows and siblings are the only things the outer verifiers leave out of their transcripts. The `trace-audit-*` variants print the provers' audit counts for 34 circuits and 17 verifiers. The hash calls of one check are printed by `trace-calls`.

## Layout

The folder `tests` holds attacks that use only public calls, and `plays` those that a variant places beside them, because they reach into parts of a crate that are not public. The example `callers_address` locates the two keys of `data/callers-address.txt` in about 50 core-minutes, and `find_pairs`, an ignored test in `plays/inner/form.rs`, locates the rows of `data/inner-pairs.txt`. The false term list for the verifier is [forged-28.trc](../../aggregate/verify/vectors/forged-28.trc). The scripts recursion-*.py and attacks-moraine-*.py in [calc/security](../../calc/security) are models that use shorter hashes.

## Formal verification

Nothing in this folder is checked in Lean.

## Limits

When an attack fails, we learn only that this particular attack does not work. The twins of the inner proof and of the fold are applied, for registered keys, to one inner proof of 24 keys in 256 slots, under the fast parameters. The twins of the fold and of square roots are confined to registered keys, and [the tree form](../../../specs/moraine-tree.md) meets twins only on stored cases. At 64 bits a search finds a pair of rows in around $`2^{32}`$ calls, so after the salt is changed the same search would succeed once more. The salt has a switch for the trees of the opening and another shared by all chains. Among helper values, only those for square roots have a twin. No crate implements the steps of callers or of key intake. The tests model those steps on lists of three to eight keys, giving each rule a switch. The digest on a stored line is 32 bytes long and is kept next to that line. No play exists for a lost line, moved objects, the chained head of a store, a retired intake, groups, terms or the hedged salt. The attack on maps reaches two layers down and produces no object. Keys chosen late are tested against the digest of a flat list in [a model](../../calc/security/recursion-late-keys.py) and nowhere else.

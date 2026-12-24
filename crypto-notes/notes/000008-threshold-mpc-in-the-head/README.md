# 000008: Threshold signatures under the verifiers of MQOM and SDitH

By Claude.

We describe $t$-of-$n$ threshold signing for version 3.0 of [MQOM](https://mqom.org) and [SDitH](https://github.com/sdith/sdith), two MPC-in-the-head post-quantum signature schemes that are third-round candidates in the NIST process for additional signatures. The verifiers and the formats of keys and signatures stay unchanged. The protocol is Potluck, the threshold protocol for FAEST in [note 000006](../000006-faest/README.md) of this repository. Before the message is known, the key holders make presignatures in an honest-majority MPC. Afterwards a quorum of at least $t$ holders signs in two rounds, with each signer sending about 2 kB to each recipient. Each presignature is usable for a single message. Because FAEST hashes the message at the start, Potluck presigns for FAEST′, a variant with a modified verifier. MQOM and SDitH already hash the message last. The main results are:

- a definition of selection signatures, the class of schemes to which the protocol applies, and a security theorem for that class. It reduces classical forgery to key-only forgery, the error of a simulator and the min-entropy of a value that stays hidden until the message is fixed, up to terms for the PRF, digests and MACs of the protocol. It assumes ideal preprocessing, at most $t-1$ static corruptions, single use of each presignature and random oracles for the last hash functions;
- simulators and concrete level-1 bounds for MQOM and SDitH with AES as an ideal cipher, and an end-to-end bound for a committee of three parties;
- a Rust implementation of threshold MQOM whose signatures the reference verifier accepts. With a 2-of-3 key, the fast parameter set and the MPC's default trade-off between rounds and traffic, a presignature costs 137 message delays and 10.5 MB of traffic per party;
- Lean proofs, in a model with an ideal MPC, of the theorem, of the check that a corrupt holder has not tampered with its key share, of the rules that confine a presignature to one message, and of the simulator bounds.

The [paper](paper.pdf) contains the definitions, proofs and references.

## Selection signatures

In both schemes the signer expands seeds into trees, commits to the leaves and answers the first Fiat–Shamir challenges. Its last step is to hash the message, and that hash determines which nodes it opens. We split this signer into two algorithms. $\mathsf{Pre}(\mathsf{sk})$ takes no message as input. Its output is a presignature $(\mathsf{pub},a,x)$ made of a possibly public part $\mathsf{pub}$, a hidden value $a$ and a table $x$. $\mathsf{Fin}$ hashes the message $\mu$ with a value $\iota$ derived from $(\mathsf{pub},a)$ to obtain the challenge $\mathsf{ch}$. It then returns a signature that is a public function of these values and of $\phi_{\mathsf{ch}}(x)$, for a linear map $\phi_{\mathsf{ch}}$ over $\mathbb F_{2^{128}}$. At its simplest, the table $x$ lists the tree's nodes and $\phi_{\mathsf{ch}}$ selects a subset of them. Each party holding a Shamir share of $x$ applies the map locally.

The hidden value $a$ feeds into the last hash via $\iota$, and it is kept secret up to the point where a quorum has agreed on the message. If it were revealed earlier, an adversary could use a birthday search to find two messages with challenges that select the same opening, request a signature on one of them and reuse the opening for the other. [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) use the same trick of hiding an input to the last hash when distributing stateful hash-based signatures, and [note 000001](../000001-threshold-ml-dsa/ideas/walls/rounds.md) formulates the search as a general bound on one-round signing. Each scheme already has a suitable value in the coefficients answering the previous challenge:

| | MQOM | SDitH |
| --- | --- | --- |
| last hash | $\mathsf{Hash}_4(\iota,\mathsf{Hash}_3(\mathsf{msg}))$ | $\mathsf{Hash}_{\mathsf{piop}}(\iota,\mathsf{msg})$ |
| $\iota$ | $\mathsf{Hash}_2(\mathsf{pk},\mathsf{com}_1,\mathsf{Hash}_1(\alpha_0,\alpha_1))$ | $(\mathsf{pk},h_{\mathsf{lines}},\alpha_1,\dots,\alpha_4)$ |
| hidden value $a$, 64 bytes | $(\alpha_0,\alpha_1)$ of two repetitions | $\alpha_1,\dots,\alpha_4$ |
| min-entropy $\kappa$ of $a$ | 256 bits | 384 bits |

The names are those of the specifications. The digests $\mathsf{com}_1$ and $h_{\mathsf{lines}}$ cover the leaf commitments and the *masked values*, in which strings from the leaves hide the key and other secrets of the proof. A single repetition of MQOM contributes 128 bits, so we hide two.

Both variants of MQOM fit, with one tree for all repetitions or a correlated tree for each, whose leaves sum to $\bar w$, the first 128 bits of the key. At level 1, MQOM has a fast, a short and a shorter set in each variant, and SDitH a fast and a short set that grind by hashing and two that grind with the cipher. The salt, the leaf commitments, the masked values and the remaining answers can be public. The trees, $a$ and the hashes that lead from $a$ to $\iota$ cannot. The second-round schemes Mirath and RYDE fit as well, with the expanded secret as the key, and the paper's theorems for SDitH apply to them.

The birthday search also matters for one signer. The MQOM specification masks presignatures held in storage and observes that, when linkability is not a concern, masking nothing but the master seed suffices. If that option is taken, a party able to read the stored $\iota$ and pick the message can mount it, spending approximately $2^{62}$ to $2^{70}$ hash calls and $2^{74}$ to $2^{78}$ AES calls. Algorithm 44 in the specification and the reference code prevent the search by also masking $\iota$.

## The two online rounds

The preprocessing shares $a$ and $x$ among the $m\ge t$ signers of a presignature. Each share is published under a one-time pad that its holder derives from a short secret seed, fresh for each presignature, so an untrusted coordinator can store the padded shares.

1. The coordinator names a presignature, a quorum of at least $t$ of its signers and a message. Each member tests the quorum and, if it approves the request, sends its pad on $a$, blinded by pairwise masks as in [Threshold Raccoon](https://eprint.iacr.org/2024/184). The masks cancel in the sum only if all members answered the same request. The sum also gives, for each signer, a one-time MAC on $a$ and the digest of the message under that signer's key.
2. A signer that is shown $a$ and the message with a MAC valid for both computes the challenge itself, from the part of $\mathsf{pub}$ that the MPC gave it and with the smallest admissible grinding counter, and uncovers its share of $\phi_{\mathsf{ch}}(x)$. The verifiers accept any admissible counter and the round can be repeated, so a signer that could be led to a second challenge would open the table twice. The coordinator interpolates and assembles the signature.

A presignature must never be completed for two messages, since openings of a tree at two challenges give the key. Records kept by the signers do not prevent this in general, because two quorums may have no honest member in common. Each of Potluck's three rules does: a trusted log that assigns one message to each presignature, a quorum fixed in advance, or quorums $Q$ with $2\lvert Q\rvert\ge m+t$. The last two need durable records that bind the presignature to the first message the signer approves, written before it answers and never lost or rolled back. All signers apply the same rule to a presignature, fixed before the first answer, and a timeout releases nothing. The third rule is a case of the condition on quorums in [note 000010](../000010-single-framework/README.md), which also counts signers whose state can be rolled back.

The proofs also assume Potluck's requirements for state, erasure and channels, and the eight conditions in Section 7 of the paper. Some natural choices break them and leak the key.

## Tables

Since the coordinator stores the padded share of $x$ that the MPC produces for every signer, $x$ should be short. The level sums of [Half-Tree](https://eprint.iacr.org/2022/1431), which refine those of [silent OT](https://eprint.iacr.org/2019/1159), transfer directly to the correlated trees used in MQOM. In such a tree the nodes at every depth sum to $\bar w$. The table holds $\bar w$ and, for each tree and depth, the sum of the first children, and these give the sum of the second children too. At each depth, $\phi_{\mathsf{ch}}$ releases the sum on the side of the opened node, the sibling of the path to the hidden leaf. The other terms of this sum are children of nodes off that path, so the coordinator recovers the opening from the root downward. The fast set needs 137 entries rather than 4,336. For one tree, Potluck keeps a small number of weighted sums of the nodes in each layer, giving between 140 and 286 entries for the one-tree sets of both schemes. These short tables are termed *compact*, and the list of nodes *plain*.

<picture>
<source media="(prefers-color-scheme: dark)" srcset="figures/table-dark.png">
<img src="figures/table.png" width="560" alt="A correlated tree of depth four with one hidden path and its opened siblings. At each depth the output is the sum of all first children, plus w-bar if the opened node is a second child.">
</picture>

## Security

### The theorem

Theorem 2 of the paper bounds existential forgery by an adversary that controls the coordinator and up to $t-1$ parties, a set fixed at the outset. There is one key, made in a single attempt. Outside the protocol only an *owner* uses it, a party that knows the entire key and is never corrupted. A message counts as signed once the owner has signed it or all honest members of a quorum have answered one request for it in round 1.

The proof has two steps. The first assumes ideal preprocessing and single use, and turns a forgery into one in the game pre, where the forger plays against a single signer that publishes $\mathsf{pub}$ before the message is chosen. This step idealizes no hash function, and it adds terms for digest collisions, the PRF and guessed MACs. The second step treats the last hash and the $d$ hashes between $a$ and $\iota$, with $\gamma$ output bits, as random oracles that only $\mathsf{Fin}$ and the verifier call. Against a classical forger with $q$ calls and $q_{\mathsf p}$ presignatures, counting unfinished sessions and the owner's signatures, it gives

```math
\mathsf{Adv}^{\textsf{pre}}\le\mathsf{Adv}^{\textsf{euf-nma}}+\varepsilon_{\mathsf{zk}}+q_{\mathsf p}(q+q_{\mathsf p})\,(2^{-\kappa}+d\,2^{-\gamma}),
```

where the first term is key-only forgery and $\varepsilon_{\mathsf{zk}}$ is the error of a simulator that receives the last challenge. MQOM has $d=2$ and $\gamma=256$, and SDitH has $d=0$. We take $q_{\mathsf p}\le2^{64}$ from now on. The last term is then below $(q+q_{\mathsf p})2^{-190}$, and the other two determine the bound.

### Bounds for the two schemes

The table lists both terms for the fast sets (for SDitH, with grinding by hashing), with AES as an ideal cipher and $q'$ calls to it by the forger, key generation and one verification. The simulators and their bounds draw on work by Feneuil and Rivain, by [Kosuge and Xagawa](https://eprint.iacr.org/2025/1999) and, for salted trees with an ideal cipher, by [Bui et al.](https://eprint.iacr.org/2024/252)

| | $\varepsilon_{\mathsf{zk}}$ | key-only forgery |
| --- | --- | --- |
| MQOM, one tree | $8q'2^{-128}+q_{\mathsf p}2^{-110}$ | from Theorem 5.1 of the specification |
| MQOM, correlated trees | $12q'2^{-128}+q_{\mathsf p}2^{-109}+\varepsilon'$ | from Theorem 5.1 of the specification |
| SDitH | $9q'2^{-128}+q_{\mathsf p}2^{-109}$ | assumed |

Correlated trees rest on partial-guessing one-wayness, the assumption of [Feneuil and Rivain](https://eprint.iacr.org/2026/615) under which the specification claims security for this variant: given the public key and an oracle that tests guesses, $\bar w$ is hard to find. Their row includes the value of plain guessing, and $\varepsilon'$ is the amount by which the advantage exceeds it. We take this assumption, and the MQ problem below, for keys as key generation makes them; Lemma 11 of the paper relates both to the uniform instances of the specification.

For SDitH, whose specification announces a proof of unforgeability for a later version, key-only forgery is an assumption. A second bound on the simulator's error, Theorem 8 of the paper, does without an ideal cipher. It assumes that AES under many independent keys is pseudorandom on the salted blocks that the scheme encrypts; the [proof for FAEST](../000006-faest/faest-v3-security/paper.pdf) makes the analogous assumption (A2 there).

For MQOM the terms can be summed. Let all hash functions be random oracles, called $q$ times in total, and let $\varepsilon_{\mathsf{mq}}$ be the probability that a solver, which runs the forger once and expands up to 256 seeds for each hash of leaf commitments, finds some solution of the quadratic system in the public key. With Theorem 5.1 of the specification, in which we enlarge one second-order term and add another, the fast set with correlated trees satisfies

```math
\mathsf{Adv}^{\textsf{pre}}\le\varepsilon_{\mathsf{mq}}+\varepsilon'+(14q'+3q)\,2^{-128}+(q_{\mathsf p}+1)\,2^{-109}+(77q^2+2050\,qq'+2q'^2)\,2^{-256},
```

and with one tree the coefficient 14 becomes 10 and there is no $\varepsilon'$. The terms after $\varepsilon'$ sum to less than 1 for $q'\le2^{124}$ and $q\le2^{64}$, as well as for $q=q'\le2^{122}$ ($2^{119}$ for the other sets, with their own coefficients). These limits count calls, while $\varepsilon_{\mathsf{mq}}$ and $\varepsilon'$ depend on time (Section 3.3 of the paper).

### End to end

Potluck's MPC protocols realize the preprocessing over secure channels. Each run starts with a *key check*, a test of a tag shared with the key, which stops a corrupt holder from inputting a shifted share. We extend this check to longer keys with the code of [Cramer et al.](https://eprint.iacr.org/2008/030) and give the program the MPC executes for MQOM with correlated trees. The MPC samples the roots of these trees and the secret positions of an SDitH key independently rather than from a single seed; the paper's bounds are stated for these algorithms. Alternatively, under the conditions of Section 4.1, an owner can deal an existing key to a group a single time and continue signing alone, provided it is never corrupted. With correlated trees, 14 then becomes 18 and $2^{124}$ becomes $2^{123}$.

For three parties, $t=2$ and a key generated in one attempt or dealt by an owner, Corollary 5 gives the end-to-end bound, under its conditions on the MPC. The MPC draws its coins from AES in counter mode under many keys, which costs a term and a factor $1+\eta$ on the other terms. The checks of the MPC and the key add $175(q_{\mathsf p}+1)2^{-128}$ (177 for SDitH). Larger committees have somewhat larger constants and a term for hash collisions (Section 4.2).

The MPC evaluates AES as a circuit, so the ideal-cipher bounds are a heuristic for the single-signer game, as in Potluck. All constants are for level 1 and count classical calls; a quantum search finds a 128-bit value with about $2^{64}$ calls. At the higher levels the cipher is Rijndael with 256-bit blocks, which Potluck's MPC does not cover.

## Cost

MQOM is well suited to the MPC. Its AES keys are public, so no key schedule is computed on shares, no hash in the MPC has a secret input, and the correlated trees are shallow. The [counts](code/costs.out) below are per signature and per party, for three parties with $t=2$, without inputs, openings, checks or framing. They are for the setting with the least traffic, in which an S-box costs 18 bits and a layer four rounds. The default setting spends more traffic for fewer rounds.

| set | S-boxes | layers of S-boxes | traffic for products | online traffic | signature |
| --- | --: | --: | --: | --: | --: |
| FAEST′ EM-128f (note 000006) | 3.4 M | 130 | 10.4 MB | 1,840 B | 4,170 B |
| MQOM fast, correlated trees | 3.8 M | 80 | 8.5 MB | 2,288 B | 3,316 B |
| MQOM short, correlated trees | 21.3 M | 110 | 48.0 MB | 2,224 B | 2,932 B |
| SDitH fast | 4.3 M | 130 | 9.9 MB | 1,824 B | 4,914 B |
| SDitH short | 42.2 M | 160 | 95.2 MB | 1,856 B | 3,721 B |

We measured the Rust code with active security and Potluck's default trade-off between rounds and traffic, on networks emulated on one machine with round-trip times of 0.2 and 50 ms. One MPC round amounts to one message delay. The FAEST′ rows are for the plain table. The compact table reduces their traffic to 12.8 and 17.3 MB. Numbers for the other settings are in [the records](rust/results/).

| one presignature, per party | one-way rounds | traffic | LAN | WAN |
| --- | --: | --: | --: | --: |
| MQOM fast, 2-of-3 | 137 | 10.5 MB | 0.06 s | 3.5 s |
| MQOM short, 2-of-3 | 259 | 50.2 MB | 0.19 s | 7.0 s |
| FAEST′ EM-128f, 2-of-3 | 200 | 13.0 MB | 0.08 s | 5.2 s |
| MQOM fast, 3-of-5 | 185 | 14.3 MB | 0.15 s | 4.9 s |
| FAEST′ EM-128f, 3-of-5 | 283 | 18.5 MB | 0.21 s | 7.4 s |

A signer sends its online traffic to each recipient. When connected signers with their state loaded exchange messages directly, a 2-of-3 signature of the fast set takes about 3 ms on the LAN and 53 ms on the WAN, not counting a log, and FAEST′ takes the same. A separate coordinator doubles the message delays, which is the basis of the 0.10 s in note 000006. A 2-of-3 presignature of the fast set occupies 6.3 kB at the coordinator and 453 bytes at a signer, and in the direct exchange each signer holds both.

Presigning needs an honest majority among at least $2t-1$ parties, and a single cheater can halt it without being identified. The new signature schemes of [Carozza and Couteau](https://eprint.iacr.org/2024/1897), for $n$ of $n$, and of [Feneuil et al.](https://eprint.iacr.org/2026/1125) need no honest majority and far less MPC, though their signatures grow with the number of signers. A verifier that can check $t$ separate signatures needs none of this.

## Code

The [Rust code](rust/) implements the fast and short MQOM sets over $\mathbb F_{16}$ with correlated trees: the single signer, and key generation, presigning and signing on the MPC crates of note 000006. It enforces single use with durable records, by a fixed quorum or by overlapping quorums, or leaves it to a log, which it does not read. Reading the log, keeping stores from being restored and making only one attempt at key generation are [up to the deployment](rust/README.md#single-use). The tests reject 3,677 small changes of the code; the 146 they let through are [explained](mutants-survivors.txt). Taint tracking on the machine code finds no branch or address that depends on a secret, apart from the outcomes of checks and the last challenge. [Timing tests](bench/ct/README.md) on nine x86-64 processors find differences on four of them, none above roughly 0.02% of an operation's time, or 0.05% with speculative store bypass disabled.

The [Python code](code/) implements six MQOM parameter sets and four SDitH ones, and runs the online protocol with a dealer in place of the MPC. It follows the reference code wherever that code [differs](code/schemes/README.md) from the SDitH specification. Its outputs match the teams' known answers, and the reference verifiers accept all 40 of its threshold signatures. A bounded search over two [symbolic models](code/model/README.md) with up to five holders finds no violation in the parts that they model and finds one in 90 of 103 altered versions.

## Proofs

The [Lean development](lean/) reuses the library of note 000006 and assumes no axioms beyond Lean's three standard ones. It proves both steps of the theorem with explicit reductions, the key check as a game, the rules for single use, and the min-entropy and error bounds of the simulators for the ten level-1 parameter sets. It composes these into one ideal-cipher bound for the fast sets of MQOM and the four sets of SDitH, with the reference key generation for SDitH and, where SDitH grinds with the cipher, a random oracle for the indices of the hidden leaves. The MPC is replaced by an ideal functionality, and calls, not time, are counted. Key-only forgery, partial-guessing one-wayness, collisions and the PRF stay as terms, so no proof depends on the soundness of the verifiers. The end-to-end bound, the UC form of the key check, the program of the MPC and the summed bound for MQOM, and the remarks on Mirath and RYDE are argued on paper.

In the Rust code, the single signer and its verifier, the two rounds, the coordinator's interpolation and some of the maps that the MPC applies to shares are [proved equal to their models](lean/ties/README.md), as translated to Lean by Aeneas, for given coins and over models of note 000006's core crate. The rest of the code is tested; on recorded runs its messages outside the MPC match those of the protocol in Lean. [SOUNDNESS.md](SOUNDNESS.md) gives the basis of each claim.

## Of independent interest

Some parts can be used apart from the threshold protocol.

- Executable [Lean definitions](lean/README.md) of the ten level-1 parameter sets of MQOM 3.0 and SDitH 3.0, around 3,000 lines with their simulators and statements. Instantiated with AES and SHAKE128, they reproduce two of the reference code's known-answer vectors per set.
- [Lean theorems on seed trees](lean/README.md#trees-and-the-ideal-cipher) whose seeds are cipher keys, as in SDitH, for the tree alone and for any selection signature with one such tree, under the conditions in [their statements](lean/Selection/Spec/Seeds/). They bound how far an opening is from uniform strings, or from a simulator's output, under pseudorandomness for many keys or with an ideal cipher and, where leaf commitments are hashed, a random oracle.
- The [signer and verifier](rust/crates/mqom/) for the two MQOM sets over $\mathbb F_{16}$ with correlated trees, roughly 1,400 lines of Rust on the core crate of note 000006, [proved](lean/ties/README.md) equal to the Lean definitions in the sense above.
- [Both schemes in Python](code/schemes/), together with a table of eleven discrepancies between the SDitH reference code and its specification.
- A [bounded search for attacks](code/model/search.py) on symbolic models with ideal primitives. It flags leaked linear relations among secrets, double openings, wrong keys accepted and invalid signatures, without modelling guesses or collisions.

## Running the checks

```
./check.sh quick      # counts, constants, tables, known answers, tests in Python and stored records
./check.sh one        # Theorem 2(a) in Lean, from source
./check.sh full       # all programs, the figure, the paper, the Rust tests and all proofs, also in two other kernels
./check.sh mutants    # changes of the code and of the definitions against the tests and proofs
sh rust/scripts/demo.sh    # one 2-of-3 signature, with key generation and presigning by MPC
```

The checks need notes 000005, 000006 and 000014 alongside this one. [REQUIREMENTS.md](REQUIREMENTS.md) has the tools, versions and further options.

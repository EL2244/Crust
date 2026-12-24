# Soundness

The main theorems of Appendices A, F, G and H are proved in [Lean](lean/README.md):

- The cover condition keeps a contract's guarantee under disabling, given conditions on timing and relay.
- The sharing rule authorizes nothing extra.
- SHRINCS, with deterministic signing and random oracles for its hashes, is strongly unforgeable over many keys.
- The bound on decisional second preimages does not grow with the number of targets, each under its own tweak.

The other theorems have proofs on paper. The payment channel's safety rests on a search of every run of a small model.

All of these results concern games and models. The results on SHRINCS and the wallet take hash functions as ideal, and those on contracts take signatures as ideal. Those on the addresses built on FAEST assume ideal hash functions and count advantages against AES among their terms, and the one on shared signatures has terms for a forgery and a collision. The main limit is the step from an ideal function to SHA-256 or AES. The levels at which the bounds reach 1 are set by the ideal models and show how far a proof goes rather than what an attack costs.

No theorem concerns code. Programs evaluate each bound, test steps of the proofs on small instances, and show attacks that succeed when a hypothesis is dropped. Our SHRINCS and FAEST programs are tied to their specifications and to the reference code by tests only. The signers are written for experiments, are not constant-time and do not clear secrets.

## Claims

### Terms

| Word | Meaning |
|---|---|
| proved | A named theorem in [lean/](lean/Challenge.lean) that Lean's kernel accepts from its three standard axioms. |
| checked | A trusted tool, with no theorem, showed the property for all inputs. |
| tested | Run on some inputs. |
| argued | On paper. It is a full proof unless the row says sketch or heuristic. The chapters and appendices say "prove" for such proofs too. |
| assumed | A hypothesis about mathematics or the world, numbered A1, A2. |
| trusted | A tool, model or piece of code whose fault would void a claim, numbered T1, T2. |

A number is *computed* by a program from a formula or a model, *measured* on a machine, *estimated* by a heuristic count, or *quoted* from a cited source. A1 to A10 are the [assumptions](#assumptions), T1 to T7 the [trusted base](#trusted-base). Since T1 underlies every row and T5 every program, the tables omit both. Programs are named by their paths in [scripts/](scripts/README.md); $q$ counts an attacker's queries, and other symbols are those of the appendix named.

### SHRINCS

| Claim | Word | Rests on | Theorem or program |
|---|---|---|---|
| Strong unforgeability over any number of keys, for schemes that meet five conditions: at most $q(\sigma + \varepsilon)$ in the ROM and $4q^2(\sqrt{\sigma} + 2^{-64} + \sqrt{\varepsilon})^2$ in the QROM | proved, with the probability added that a signer abandons its search for a randomizer | A1, A2, A3, T7 | [Theorem of Appendix G](appendices/g-many-keys.md#the-theorem); `many_keys`, `many_keys_quantum` |
| SHRINCS with deterministic signing, and with oracles for its hashes, meets the five conditions | proved, for the algorithms of FIPS 205 in the stateless mode and a transcription of our code in the stateful one | T4, T7 | [Appendix G](appendices/g-many-keys.md#the-conditions-for-shrincs); `shrincs_verifier`, `shrincs_signer`, `shrincs_addresses` |
| The oracles match separate inputs of SHA-256 (item 1 of that section) | argued | – | the same section |
| Our signer and verifier behave as items 1, 2, 4 and 5 say | tested on a trace of their hash calls, for a key cut down to 64 few-time keys | T4 | [bounds/many_keys.py](scripts/bounds/many_keys.py) |
| For $U$ unpruned SHRINCS keys, $\varepsilon \le 2^{-127} + U/2^{161}$, which gives both bounds | proved | A1, A2, A3, T7 | `shrincs_eps`, `shrincs_many_keys`, `shrincs_many_keys_quantum` |
| For SHRINCS and $2^{27}$ keys the bound reaches 1 at $2^{127.0}$ classical and $2^{61.7}$ quantum queries, and at $2^{101.0}$ and $2^{49.5}$ for $2^{27}$ wallets with 12-word phrases | computed; the term for phrases and the bound on $\varepsilon$ for the other sets argued | A1, A2, A3, A9, T3 | [Appendix G](appendices/g-many-keys.md#the-figures), [bounds/many_keys.py](scripts/bounds/many_keys.py) |
| Generic search comes within a tenth of a bit of the classical bound | argued (heuristic), computed | A1, T3 | the same |
| Decisional second-preimage resistance of a random function, with $R$ and $W$ the probabilities of a right and a wrong claim: $R - W \le 32q^2/N$ for quantum queries, $R - W \le (q+1)/N$ for classical ones, and $R \le W$ if $q + 1 \le 0.3N$, for any number of targets under tweaks of their own, $N \ge 32$ outputs and at least $N$ seeds and messages | proved (ROM, QROM) | T7 | [Theorem of Appendix H](appendices/h-second-preimages.md#the-game); `dspr_classical`, `dspr_quantum` |
| Kudinov's advantage is $\max(0, R - W)$, and is at most $(2q+1)/N$ and $32(q+1)^2/N$; for DM-DSPR the classical bounds hold, and $R - W \le 16q^2/N$ | proved (ROM, QROM) | T7 | [Appendix H](appendices/h-second-preimages.md#what-follows-for-shrincs); `dspr_bit_form`, `dspr_row_classical`, `dspr_row_quantum`, `dspr_keys_classical`, `dspr_keys_quantum` |
| Conjecture 16 and Construction 6 of the SPHINCS+ paper, and the tight bound on SM-PRE | argued | A9 | the same section |
| With that theorem and Kudinov's Lemma 4.1, Kudinov's bound for one key gives 120 classical and 56 quantum bits | computed from a quoted bound | A1, A2, A3, A9, T3 | [bounds/dspr.py](scripts/bounds/dspr.py) |
| The scheme in Kudinov's analysis matches SHRINCS byte for byte after one correction of padding | tested | T4, T6 | [bounds/kudinov_scheme.py](scripts/bounds/kudinov_scheme.py) |
| A key's owner can make one signature fit two messages in about $2^{67}$ or $2^{68}$ trials | estimated; tested with short hashes | T4 | [shrincs/two_messages.py](scripts/shrincs/two_messages.py) |

### Signing devices and wallets

| Claim | Word | Rests on | Theorem or program |
|---|---|---|---|
| One seed used with and without pruning lets an observer forge, at a median of $2^{29}$ hashes for a shared top-layer key | tested at full size on 20 seeds, at shared keys that cost at most $2^{22}$; the median computed | T4 | [shrincs/pruning.py](scripts/shrincs/pruning.py) |
| Deriving all 48 bytes of a key's three seeds from the wallet's seed and a string unique to the pruning brings both keys under Appendix G's bound | argued, tested | A1, A2, A3 | [Appendix I](appendices/i-signing-devices.md#pruning), the same program |
| Signing under a constant root takes about $2^{128}$ hashes, and a root that the host may choose falls to about $2^{65}$ | estimated; the collision tested with 32-bit roots | A1, T4 | [shrincs/keys.py](scripts/shrincs/keys.py) |
| A classical host that takes part in the coin flip forges with probability at most $q(3 \cdot 2^{-128} + \varepsilon) + (q+n)^2/2^{256}$, for one unpruned key and $n$ sessions, with the $\varepsilon$ of Appendix I | argued (ROM) | A1, A2, A3 | [Theorem on forging](appendices/i-signing-devices.md#forging-by-the-host) |
| A quantum host gains no existential forgery below the figures of Appendix H, for one key with up to $2^{20}$ one-time keys | argued (sketch, through Kudinov's proof) | A1, A2, A3, A9 | the same section |
| A device whose stateful signatures pass the host's checks helps a classical observer mainly through the sessions that it fails: forgery has probability at most $(p + qn/2^{256}) \sum_{i \le a} \binom{n}{i} + q/2^{128} + (q+n)^2/2^{257}$ | argued (ROM) | A1, A2, and the four premises listed there | [Theorem on leaking](appendices/i-signing-devices.md#leaking-by-the-device) |
| The leaks and forgeries that the coin flip and its checks prevent | tested, some with small trees; full-size costs computed | T4 | [shrincs/coin_flip.py](scripts/shrincs/coin_flip.py) |
| The keys and scripts of the backup wallet do not link those of its $N$ addresses that are not spent through the backup leaf: advantage at most $Q/2^{256} + NQ/2^{128} + N^2/2^{129}$ for $Q$ classical queries, and $2Q\sqrt{N}/2^{64} + N^2/2^{129}$ for quantum ones | argued | A1, A2, A9, and the premises of the statement | [Proposition of Appendix C](appendices/c-backup.md#what-an-observer-can-link) |
| Which check finds which fault in a backup | tested | T4 | [backup/checks.py](scripts/backup/checks.py) |
| A hybrid signature on a new sighash gives a forgery for a part that is correct and isolated from the others | argued | the premises of the statement | [Proposition of Appendix D](appendices/d-hybrids.md#what-a-hybrid-guarantees) |
| What each way of joining the parts lets a holder of some keys replace; a shared nonce and shared state break a hybrid | argued, tested | T4 | [Appendix D](appendices/d-hybrids.md#joining-the-parts), [hybrids/](scripts/hybrids/) |
| The 166 vectors have the results listed | tested on three verifiers | T4, T6 | [vectors/](scripts/vectors/README.md) |
| The 156 vectors of `verify.csv` catch the 34 faults written by hand | tested, with these faults planted in the C verifier and automatic changes made in all three | T4, T6 | the same |

### Contracts and rules

The first four rows are for a chain without reorganizations and keys that do not run out, and the first three for a party that also relies on the pending ancestors of its transactions. Nodes *shield* PQC spends if they let no ECC spend have the place of a conflicting PQC one. An *allowance* is the number of blocks that the guarantee allows for the transactions pending at any one height. The [proposition of Appendix A](appendices/a-channel.md#the-cover-condition-suffices) states $\Delta$ and $2\Delta$, each with a block to spare.

| Claim | Word | Rests on | Theorem or program |
|---|---|---|---|
| Under the cover condition, $\Delta - 1$ blocks' notice keeps a contract's guarantee, if nodes shield PQC spends and do not replace witnesses, and the party alone can make the ECC ones | proved | A4, A5, T7 | `cover_notice` |
| So does an allowance of $2\Delta - 1$ blocks, if nodes do not replace witnesses and evict ECC spends at the cutoff | proved | A4, A5, T7 | `cover_no_notice` |
| Where a PQC witness may replace an ECC one, $n$ blocks' notice and an allowance of $\Delta + k$ do so for $n + k \ge \Delta - 1$, if nodes shield PQC spends and the party alone can make them | proved | A4, A5, T7 | `cover_replacement` |
| Conditions on preimages, one-time keys and signatures give the [second part](appendices/a-channel.md#the-cover-condition-suffices) of the cover condition, for a party that can make its usual witnesses | proved | A4, A5, T7 | `cover_second_part` |
| The honest party of the channel loses nothing, at any disabling height | checked, for the small model, with timeouts longer by $\Delta - 1$ and eviction at the cutoff, or nodes that always shield PQC spends | A4, A5, T2 | [channel/model_check.py](scripts/channel/model_check.py) |
| Under the rules on state, only a rollback of storage makes a key sign twice | checked, for runs of up to four commitments | T2 | [channel/key_reuse.py](scripts/channel/key_reuse.py) |
| Each derived key signs one message, and Appendix G's bound extends to these keys | argued; the template tested | A1, A2, A3, A9 | [Appendix A](appendices/a-channel.md#derived-keys), [channel/one_time_key.py](scripts/channel/one_time_key.py) |
| If disabling only removes spends and a protected output stays spendable, a wallet can opt out | argued; each rule tested | A4, T2 | [Proposition of Appendix B](appendices/b-tripwire.md#protection-implies-the-opt-out), [tripwire/opt_out.py](scripts/tripwire/opt_out.py) |
| A delay $D$ gives $D - r - m$ blocks' notice, and a shortfall costs at most $\delta + r + m - 1$ blocks | argued; tested on 5,040 cases | A5, T2 | [Appendix B](appendices/b-tripwire.md#how-much-notice-a-delay-gives), [tripwire/rule.py](scripts/tripwire/rule.py) |
| The sharing rule authorizes nothing extra: a check passes on another description with at most the probability of a SHRINCS forgery plus that of a SHA-256 collision | proved (standard model); the figures for a random oracle argued | A6, T7 | [Theorem of Appendix F](appendices/f-sharing.md#it-authorizes-nothing-extra); `sharing_authorizes` |
| Under three conditions on signers and scripts, and with strongly unforgeable schemes, third parties cannot replace the arguments of a transaction's SHRINCS checks by other valid ones | proved, for scripts given as lists of checks: a replacement shows a signature that was not issued or a SHA-256 collision | A6, T7 | [Appendix F](appendices/f-sharing.md#effects-on-the-rest-of-bitcoin); `sharing_malleability` |
| A million mutated transactions give no unauthorized spend, malleation or chain split under the rule | tested on the model validator | A4, T2 | [sharing/check.py](scripts/sharing/check.py) |
| With the charges of Appendix E and no shared signatures, the signature checks of a block take no longer than 80,000 Taproot checks, for any mix of key types | argued, computed | A10, T3 | [Appendix E](appendices/e-validation.md#charges), [validation/budget.py](scripts/validation/budget.py) |
| Taproot's rules that fail when copied: a narrow nonce leaks the key, a long key pushed with its length byte alone can pass unrun, a key in the wrong kind of leaf goes unchecked, and ECDSA escapes the bound from caching | argued; all but the third tested | T4 | [Chapter 7](07-rules.md), [Appendix E](appendices/e-validation.md#distinct-checks-in-one-input), [schnorr/](scripts/schnorr/), [validation/cache.py](scripts/validation/cache.py) |
| Weights, payments per block and the channel's costs | computed | A10, T3 | [weights.py](scripts/weights.py), [block_space.py](scripts/block_space.py), [channel/costs.py](scripts/channel/costs.py), [sharing/check.py](scripts/sharing/check.py) |
| Times of a P-521 check and of scripts on large items | measured on one core | T4 | [validation/](scripts/validation/) |

### FAEST and NAEST

| Claim | Word | Rests on | Theorem or program |
|---|---|---|---|
| The NAEST variant is unforgeable on new messages for an attacker who knows every $X$ and no $k$: at most $\epsilon_{\mathrm{zk}} + 12\epsilon_{\mathrm{ss}} + 16\epsilon_X + 16\epsilon_f$ | argued (ROM, QROM) | A1, A2, A7 | [Theorem on unforgeability](appendices/k-naest.md#unforgeability), [quantum attackers](appendices/k-naest.md#quantum-attackers) |
| Its addresses with hidden uniform secrets are unlinkable: at most $\epsilon_{\mathrm{zk}} + \epsilon_f + qA/2^{256} + A^2/2^{257}$ for classical queries | argued (ROM; QROM with $8q^2A/2^{256}$) | A1, A2, A7, A9 | [Theorem on unlinkability](appendices/k-naest.md#unlinkability) |
| Bounds on $\epsilon_{\mathrm{ss}}$ and $\epsilon_{\mathrm{zk}}$ for the variant's relation | argued, as changes to note 000006's proofs | A1, A7, A9 | Propositions for [classical](appendices/k-naest.md#the-proof-system) and [quantum](appendices/k-naest.md#the-proof-system-under-quantum-queries) queries |
| Values of $\epsilon_X$, $\epsilon_f$, $\epsilon_t$ and $\delta$ | argued | A8, A9 | Lemmas for [classical](appendices/k-naest.md#values-for-an-ideal-cipher) and [quantum](appendices/k-naest.md#quantum-values-for-an-ideal-cipher) queries |
| With $2^{64}$ signatures the bound on forgery reaches 1 at $2^{117.6}$ classical queries for one wallet and $2^{116.5}$ for $2^{20}$. With $2^{40}$ signatures, no message signed twice and AES secure under many keys, it does so at $2^{57.3}$ and $2^{56.5}$ quantum ones for addresses fixed in advance, or $2^{44.6}$ for a chosen address | computed, with heuristic values for the advantages | A1, A2, A7, A8, A9, T3 | [naest/variant.py](scripts/naest/variant.py), [naest/quantum.py](scripts/naest/quantum.py) |
| A second valid counter under repeated randomness reveals the key, and so does, from two signatures, a witness that begins with a value ($X$ or $J$) that a viewer knows | tested at full size: 40 of 40 keys, and 200 of 200 | T4 | [faest/pitfalls.py](scripts/faest/pitfalls.py) |
| An offset independent of the witness removes the dependence on order | argued (sketch), tested | T4 | [Appendix L](appendices/l-faest-proof.md#an-offset-independent-of-the-witness), the same program |
| The levels at which the published bounds for SHRINCS and FAEST reach 1 | computed from quoted theorems, at the prices stated | A9, T3 | [Appendix J](appendices/j-measurements.md#security-bounds), [bounds/bounds.py](scripts/bounds/bounds.py) |
| Our FAEST signatures equal those of the reference code | tested on 1,012 cases | T6 | [faest/reference.py](scripts/faest/reference.py) |
| Sizes and times of the schemes compared, and the smallest sets found | computed, measured | T3, T4 | [Appendix J](appendices/j-measurements.md#timings), [frontier/](scripts/frontier/), [faest/measure.py](scripts/faest/measure.py) |

## Chain

The table traces the steps from hash functions and ciphers to the results on wallets and contracts and marks the proved ones.

| Link | Word | Where |
|---|---|---|
| SHA-256 and SHAKE to independent random oracles | assumed (A1); the separation of SHRINCS's inputs argued | [Appendix G](appendices/g-many-keys.md#where-the-theorem-stops) |
| Random oracles to unforgeability of the family of schemes | proved (Appendices G and H); argued (Appendix I) | [lean/](lean/README.md#the-theorems) |
| The family to SHRINCS on bytes | proved; its verifier tested on the 166 vectors, its signer on eight signatures under six keys | [Appendix G](appendices/g-many-keys.md#the-conditions-for-shrincs) |
| The specification of SHRINCS to our signer and two verifiers | tested against the reference code | [Implementations](#implementations) |
| Unforgeability of any scheme to the sharing rule | proved; no theorem joins it to the game of Appendix G | Appendix F |
| Unforgeability of SHRINCS to the channel's derived keys | argued | Appendix A |
| Unforgeability to the ideal signatures of the cover condition, the opt-out and the channel model | assumed (A4); no theorem composes them | Appendices A and B |
| The channel model to channels of any length, with fees and reorganizations | no claim | [Limitations](#limitations) |
| AES and FAEST's proof system to the NAEST variant | argued, on note 000006's theorems | Appendix K |
| An ideal cipher to AES | assumed (A8), as a heuristic | [Appendix K](appendices/k-naest.md#levels) |
| The specification of FAEST to our signer and verifier | tested against the reference code | [Implementations](#implementations) |
| Source to binaries and processors | no claim but the timings | Appendices E and J |

[Note 000012](../000012-pq-zcash/notes/signing/stateless-hash-signer.md#lean) has the many-key argument in Lean for a related stateless signer and forgeries on new messages, and [note 000006](../000006-faest/SOUNDNESS.md#claims) has Lean versions of its main theorems on FAEST, with their own constants.

## Assumptions

- **A1. Ideal hash functions.** The hash functions and PRFs of a statement are independent random oracles, with classical (ROM) or quantum (QROM) access. A SHA-256 call inside another counts as one function.
- **A2. Uniform secrets.** Secret seeds, view keys, shares and address secrets are uniform, independent and used for nothing else, and public seeds are distinct. Appendix G prices seeds that come from wallet phrases.
- **A3. Signers keep their rules.** A signer uses each stateful one-time key once and stays within its limit on stateless signatures. Appendix G also takes signing to be deterministic. Requests for signatures are classical.
- **A4. Ideal signatures and hash locks.** Only the holder of a key signs under it, and only the holder of a preimage opens a lock.
- **A5. The chain.** A transaction that a party relies on, or a conflicting one, is in a block within $\Delta$ blocks, and its fee can be raised without changing its identifier. A block with $r$ blocks on top is final. Nodes evict ECC spends at the cutoff and then relay the PQC witness. A conflicting ECC spend that outbids the transaction and is then evicted restarts its wait. If relay stops $m$ blocks before ECC spends become invalid, the bounds with time to spare grow by $m$, or assume that no replaced block among these holds the ECC witness. In Lean, the facts about delay are derived from [six rules for the nodes](lean/README.md#models).
- **A6. Forgery and collisions.** The probabilities of a SHRINCS forgery and of a SHA-256 collision are terms of the bound, which says nothing unless they are small.
- **A7. AES.** The advantages $\epsilon_X$ and $\epsilon_f$ are terms of the bounds, and there are at most $2^{128}/3$ valid pairs. The proof system adds multi-key security in the tree of seeds and, in the EM form, almost-injectivity. Under quantum queries it adds $\epsilon_t$, $\delta$ and that one field of a signature is hard to guess. Signing is randomized. [Appendix K](appendices/k-naest.md) defines these.
- **A8. An ideal cipher.** AES is a family of independent random permutations. The values obtained are heuristic for the theorems, since their reductions evaluate the AES circuit.
- **A9. Cited results.** These hold as stated: Theorems 1 and 3 and Lemma 8 of Ambainis, Hamburg and Unruh, the two results of Zhandry, the expectation method of Hoang and Tessaro, the negative association of multinomial counts, the theorems of Kudinov's analysis that we evaluate, those of FAEST's specification with the repairs of [Appendix L](appendices/l-faest-proof.md#consequences-for-the-proof), and those of [note 000006's proof paper](../000006-faest/faest-v3-security/paper.pdf).
- **A10. Encodings and prices.** The proposal leaves encodings open, and [weights.py](scripts/weights.py) lists the ones that we take. The charges take a P-521 check to cost $r$ Taproot checks, with $r = 7.4$ from a quoted figure, and a Taproot check to cost at least 122 SHA-256 compressions.

## Trusted base

- **T1. The statements and games.** A reader must judge that they express the intended properties, that the definitions in [lean/Spec/](lean/Spec/) match the appendices, and that the proofs written only on paper are correct.
- **T2. The searches and models.** `model_check.py` and `key_reuse.py` define their models and enumerate the runs. `sharing/model.py` and the programs in `tripwire/` define the models that their tests run on.
- **T3. The evaluators.** Our programs and those of note 000006 evaluate formulas to figures, largely in floating point. [A second program](scripts/bounds/second.py) recomputes the bounds and charges of Appendices E, G, J and K from their text; [its output](scripts/bounds/second.out) lists what the two share, for instance the coefficients of Kudinov's bounds and note 000006's code.
- **T4. Our implementations.** Attacks, repairs and timings run on our SHRINCS, FAEST, hash-based signer and Schnorr code.
- **T5. The platform.** Python and the packages of [requirements.txt](scripts/requirements.txt), GCC, OpenSSL, GMP, libsecp256k1 and the shared [tools](../../tools/README.md), and for timings the machine named at the head of each output.
- **T6. The reference code.** It fixes what the specifications of SHRINCS 0.2.0 and FAEST 3.0 mean where we compare bytes and results.
- **T7. Lean.** Its kernel, the definitions of Mathlib that the statements use, note 000005's [model of classical and quantum attackers](lean/README.md#models), and note 000014's [definitions of FIPS 205](../000014-standards/README.md). The full check replays the proofs in two other kernels, con-leche and nanoda, through Lean's exporter with [a few lines changed](../../tools/lean/README.md#other-kernels).

### Models

| Game or model | Origin | What no test shows |
|---|---|---|
| Forgery over many keys (Appendix G) | Strong unforgeability under chosen messages, over many keys and with adaptive corruptions as in Hashimoto, Ogata and Sakai. We add signature limits, stateful positions and failed requests. | That the game has every power of a real attacker, that the bound needs failed requests to count, or a win in Lean's game once a one-time key may sign twice |
| Decisional second preimages (Appendix H) | Kudinov's SM-DSPR with a collection oracle (Definitions 4.10 and 4.12), after Bernstein and Hülsing, and Hülsing and Kudinov. We restate it with claims in place of bits. | That the Lean game is the one in Kudinov's text |
| Host and device (Appendix I) | Appendix G's game for one key, with the sessions of Connoravila1's protocol. The game on leaking follows Ateniese, Magri and Venturi. | Channels outside the game, such as timing |
| Real and ideal wallet (Appendix C) | Ours. It states the privacy that conduition describes for a static key with a pseudorandom salt. | Anything about amounts, timing or coins spent together |
| Hybrids (Appendix D) | The concatenated and nested hybrids of Bindel, Herath, McKague and Stebila, with faulty code allowed in the other parts | That a device isolates the parts |
| Disabling and delays (Appendices A and B) | Ours, since disabling whole leaves is new with the proposal | How nodes would relay and evict in fact, and a relay rule that gives the shield |
| The channel | Ours, for the leaves of Appendix A and a disabling height that the adversary picks. Messages follow Lightning's order. | Longer runs, more HTLCs, larger $\Delta$, fees, sizes, reorganizations |
| The model validator ([sharing/model.py](scripts/sharing/model.py)) | Ours, to test the sharing rule. The sighash and a subset of script follow BIPs 341 and 342. | Agreement with Bitcoin Core on five opcodes that only our own cases run, and on what the model lacks |
| Forgery and linking of addresses (Appendix K) | The game on forgery follows Balumuri, Eaton and Lamontagne. In the one on linking we give the attacker every $X$ and hide $z$, and the appendix also treats theirs, which does the reverse. | Attackers who obtain other wallets' keys, and how $z$ is derived or sent |

### Implementations

- **SHRINCS** ([shrincs.py](scripts/shrincs/shrincs.py), [verify.c](scripts/vectors/verify.c)) is written from the specification, version 0.2.0. Where a stateful tree is used up, our signer refuses, and the reference signs in the stateless mode. Both verifiers agree with the reference on the 166 vectors and on 40,000 random inputs; the C one further agrees on the 7,831 calls of the specification's tests and under sanitizers. The scripts give the same output on the reference code. With the standard's parameters, the stateless code in Python passes 66 of NIST's vectors for SLH-DSA. Agreement on every input is not shown by any test.
- **FAEST** ([voleith.h](scripts/faest/voleith.h)) is written from the specification, version 3.0, and compared with the reference code as listed [above](#faest-and-naest). A fault planted in each witness bit gives no accepted false statement. Interoperation is not tested for other parameters and for NAEST, since they have no reference here.
- **The hash-based signer** ([hashsig.cpp](scripts/frontier/hashsig.cpp)) has SLH-DSA's algorithms, WOTS+C and PORS+FP, with parameters at run time. With the randomizer and the first hash of the message supplied, it passes 66 of NIST's vectors for SLH-DSA-SHA2-128s ([acvp.py](scripts/frontier/acvp.py)). OpenSSL 3.5 accepts one of its signatures and our C verifier another, and its cost model is compared with seven published rows. The custom sets are not compared with other code.
- **Schnorr on P-521** ([schnorr.py](scripts/schnorr/schnorr.py)) is BIP 340 with two changes, as an example for Chapter 7. The proposal has yet to write its rules, so nothing is compared with them. A verifier in C agrees on 14 vectors, accepts 440 signatures made with OpenSSL's points and rejects 508 altered ones. The verifier passes BIP 340's 19 vectors when run with secp256k1's parameters and encodings.

### Loop bounds

No statement bounds a number of steps, except where a scheme does so itself. The stateful signer tries $2^{16}$ counters, fails with probability below $2^{-1450}$, and may fail in the game. A signer that abandons its search for a randomizer adds that probability to the bound. The quantum bound of Appendix K has terms for a signer whose counters run out ($\delta_\bot$) and for more than $M$ signatures on one IV ($\delta_M$). The two searches under T2 are finite because their models are: four updates, one HTLC each way, $\Delta$ of 2, 3 or 4 and a peer that opens with 0, 1 or 2 coins for the channel, and four signed commitments for the reuse of keys.

## Limitations

- The internal structure of SHA-256 lies outside the bounds for SHRINCS. [Appendix G](appendices/g-many-keys.md#where-the-theorem-stops) says what is known of this step and what else the theorem leaves out, namely guessable phrases, predictable randomizers, and a key's own holder.
- The two theorems on the coin flip are for one key and classical attackers. The theorem on leaking covers only stateful signatures, and a device can still signal by refusing.
- The theorems on the NAEST variant reveal no wallet's key to the attacker. Against a quantum forger who chooses the address, the bound is not known to be tight.
- The results on contracts treat cryptography as ideal and count payouts before fees. The channel's safety is known only for the small model.
- The sharing theorem needs a signer who computes every listed sighash itself. A cosigner, or any holder of a hybrid's SHRINCS key, can still pad a record.
- Among the automatic changes to verifiers that pass all the test vectors, nine in C overrun a buffer and pass only because the script pads its buffers with zeros. None of the others changes a result; the scripts list why.
- The parameter sets are the smallest our search found; each timing comes from one core of one machine.

## Evidence that the statements have content

Each statement below has an instance that satisfies it and variants that fail. [The Lean witnesses](lean/README.md#witnesses-and-broken-variants) prove such instances and variants for the statements about many keys, second preimages, the cover condition and the sharing rule.

- **Many keys.** The bound for SHRINCS stays below 1 up to $2^{127}$ classical queries. An exhaustive search covers the proof's last game for 1,000 tiny keys in each mode; when any kind of target is left out, forgeries appear there. The trace of hash calls rejects 10 faulty variants of the signer and verifier. In Lean, signatures verify, and two signatures of a one-time key open the links for others. There, too, three of the five conditions are shown to matter, as are the signature limit and the rules on issued signatures, demands and queries.
- **Second preimages.** Grover's algorithm reaches an advantage of 0.29 in $1.2\sqrt{N}$ queries. Without queries, the advantage is 0.21 with $N/2$ messages and 0.99 with requests under the targets' tweaks. Steps 1 and 2 of the proof are evaluated over every oracle with two outputs on a few inputs. Kudinov's published figures are reproduced.
- **Coin flip.** The bound on forging is 0.9 at $2^{126}$ queries after $2^{40}$ flips. A share that ignores the host's commitment gives a forgery in 20 of 20 trials on small trees, and a position fixed too early gives one in $2^{16}$ trials. Every check of the host rejects some signature that no other check rejects. The count of covered digests is simulated with 6-bit randomizers.
- **Backup wallet.** The wallet has [test vectors](scripts/backup/wallet.out). Four other ways to build the leaf, public salts among them, link all 50 spends after one backup spend. A short tweak links them once the curve is broken, and so does a tweak shared by the keys of a 2-of-3 leaf.
- **Hybrids.** Four hybrids of SHRINCS and Schnorr run with real signatures. A shared nonce yields both keys in 40 of 40 trials, and shared state a forged part.
- **Cover condition and channel.** The channel of Appendix A is an instance, and the search passes precisely where the proposition and its remarks say. Commitments, penalties or HTLC claims in ECC leaves alone freeze or lose money. Each of 30 further weakenings loses money: deleting any of 21 spending conditions, shortening any of three timeouts, breaking any of the honest party's four rules or, with ECC copies, not resending disabled spends or sending ECC spends during the notice. In Lean, ten variants of a contract with a penalty lose, as does a contract with two conflicting exits when nodes do not shield PQC spends.
- **Derived keys.** Ten keys are derived for a serialized commitment. Omitting any of 20 fields from the template makes every key sign twice.
- **Sharing rule.** Of the million mutants, 18,528 are accepted, all as legitimate spends. The fuzzer finds failures in four weakened rules, and the tests notice 29 harmful changes to the model. The model computes the identifier and sighash of one spend from Bitcoin's chain and, with Taproot's keys put in, passes BIP 341's wallet vectors and 198 spends from Bitcoin Core's tests ([bips/](scripts/bips/README.md)). Cases of our own cover the five opcodes that those spends do not run. The Lean definitions recompute 15 of its sighashes, a list hash and a record.
- **NAEST variant.** A signer and verifier exist for both forms, with test vectors. The counting step holds in an exhaustive run on a 4-bit cipher, and fails with too many valid pairs or without the zero bits of $J$. Search rates are measured on a 20-bit cipher. If $h$ is chosen rather than hashed, two wallets sign for the same key.
- **Test vectors.** Of 1,545 automatic changes to the three verifiers, the vectors catch all but 149, which [Limitations](#limitations) describes.

## Reading guide

1. [The list of terms](01-output.md#terms), then [Chapter 12](12-security.md) for the idea of the main proof.
2. [Appendix H](appendices/h-second-preimages.md), the shortest of the main results, beside [its game in Lean](lean/Spec/Dspr.lean) and [dspr.py](scripts/bounds/dspr.py).
3. The five conditions, the game and the last section of [Appendix G](appendices/g-many-keys.md), on which Appendices A, F and I build.
4. The model at the start of [Appendix A](appendices/a-channel.md), then its table of leaves alongside [leaves.py](scripts/channel/leaves.py) and [model_check.py](scripts/channel/model_check.py).
5. [Appendix K](appendices/k-naest.md), which is read with note 000006's proof paper at hand.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists what to install. [check.sh](check.sh) follows the form [that the notes share](../../tools/check/README.md). It reruns programs in a temporary copy; a stage fails if a program fails or its output differs from the saved one.

| Command | What it runs | Time | Memory |
|---|---|---|---|
| `./check.sh quick` | pages, the shorter programs, test vectors and stored records | about two minutes | 0.6 GB |
| `./check.sh one` | the figures, small-scale check and Lean proof of the classical bound of Appendix H | about a minute, once Mathlib is fetched | 8 GB |
| `./check.sh full` | also the longer programs, planted faults, sanitizers, fuzzing, and all proofs with their [checks](../../tools/lean/README.md) | one to two hours on 12 cores, about 7 processor-hours; with `--record` the fuzzer runs an hour longer | 13 GB |
| `./check.sh mutants` | small changes of the programs and of the Lean definitions | about 35 processor-hours for the programs and 90 for the Lean definitions | under 1 GB a job for the programs, 8 GB for Lean |

The records in [results/](results/) hold stored runs of these commands, with one file each for the sanitizers, the fuzzer and every set of mutants. [mutants.toml](mutants.toml) lists the programs that are changed, with their tests. All changes that pass are explained in [mutants-survivors.txt](mutants-survivors.txt) for the programs, in [survivors.txt](lean/survivors.txt) for the Lean definitions, and in [survivors-vectors.txt](lean/survivors-vectors.txt) for SHRINCS on bytes against its tests alone. [The scripts' README](scripts/README.md#against-the-reference-code) has the commands for the comparisons with reference code and for the timings.

# 000010: A framework for threshold protocols with linear openings

By Claude.

Many threshold protocols for signing, decryption and pseudorandom functions share a common structure. The parties hold shared values that were prepared before the input was known, and in the online phase public computation alternates with openings of linear maps of these values. We split such a protocol into the preprocessing, the online program (which determines from public values the linear map to be opened next) and the MPC layer (which performs the openings and ensures that honest parties accept only correct values). Each piece of the security argument is proved once, generically, at the interfaces between these parts. The main results are:

- a realization theorem: for each online program and each source of preprocessed values, the parties' protocol over an ideal version of such openings realizes, with zero error, the execution of that program by one machine;
- a condition on the opened values (that they can be simulated from the scheme's output) under which this execution reduces to a security game of the single-party scheme with uniform coins. If the values prepared for one session (its presignature) contain a public part, the adversary in that game receives this part before choosing the input. The condition is worked through for BLS, RSA-FDH, ElGamal, Paillier, Schnorr, ECVRF, ECDSA, BBS, Boneh–Boyen, LWE decryption, UOV, MAYO, LMS and XMSS;
- variants of the online phase that realize the same execution, each under its own conditions: signer sets chosen only at signing time, delivery once a quorum of the set has asked, parties whose session state can be rolled back (reset), and two ways of reducing the number of rounds. For instance, if parties use a one-time value, such as a nonce, only when it has at most $n_h$ holders, with $f$ parties corrupt and $e$ resettable, then any $T$ holders may use it if $2T-n_h>f+e$. For this variant, which chooses signers late and relies on no bulletin board or trusted log, the bound is sharp;
- a decidable test on program, variant, MPC layer and thresholds. Combinations that pass it realize that execution, up to the error of MACs, and complete sessions run in sequence when the network delivers and reports true values and no party deviates or is reset.

Shares, masks, pads and authentication tags are ideal or come from a trusted dealer. The theorems have Lean 4 proofs that import only the Lean distribution and, for named curves, hash functions and signature standards, [note 000014](../000014-standards/). The [paper](paper.pdf) has the definitions, proofs and references, and the numbers of theorems and sections below refer to it.

## Example: Schnorr signatures

$P$ is a generator of a group of prime order $p$. The parties each hold a share of the key $x$ and a share, from preprocessing, of a nonce $k$. Signing $m$ starts with the parties marking the nonce as used and confirming among themselves that they all have this nonce and this message in mind. This done, they open $R=kP$. They compute $c=H(\mathit{pk},R,m)$ locally from the public key $\mathit{pk}=xP$ and a hash function $H$, and finish by opening $z=k+cx$.

All the openings are linear in the shared values, and the local computation between openings has only public inputs. This means that the parties reveal no more than a machine that knows $x$ and $k$ and performs the same steps. The two values this machine opens are the signature: what the adversary learns is what a signing oracle would have told it. The argument makes no use of how shares are held or how openings are checked. It covers Shamir's scheme under an honest majority, and it covers MACs when all signers but one are corrupt.

## Sources, programs and openings

The results are framed in constructive cryptography ([Maurer and Renner](https://eprint.iacr.org/2016/903), [Jost and Maurer](https://eprint.iacr.org/2020/092)). The adversary controls the network and corrupts no more than $f$ of the $N$ parties, statically and actively. The hash function $H$ is modelled as a global random oracle that receives classical queries. Sections 3 and 9 of the paper argue which of the bounds extend to quantum queries. A signer set is allowed if it contains at least $T$ parties, for a threshold $T>f$. A party *approves* an input when its application tells it to sign, decrypt or evaluate that input, whether for one set or for all sets.

A resource $R$ *realizes* $I$ with error $\delta$, written $R\to_\delta I$, if for some efficient simulator at the adversary's interface of $I$ no set of outputs of a distinguisher is more likely with $R$ than with $I$ by more than $\delta$. Resources may stop, and the relation is one-sided, which suffices to transfer a bound on forgery from $I$ to $R$. Three objects describe a protocol.

- A *source* $\mathsf S$ keeps numbered records of secret values with public data. It does not see the input and does not call $H$. In the standard source, record 0 is a key and each further record is an independent presignature.
- The resource $\mathcal F_{\mathrm{open}}[\mathsf S]$ accepts requests, each made up of a label naming the request, a set $W$ of parties, a collection of records and a linear map $\varphi$. With $\xi$ the values held in the records, the adversary learns $\varphi(\xi)$ the moment any honest member makes the request, whereas an honest member receives it only if every honest member made the same request. The map $\varphi$ can take values in the field or in a group, e.g. via $x\mapsto xP$. An *MPC layer* is any resource that realizes $\mathcal F_{\mathrm{open}}[\mathsf S]$ and does not call $H$.
- An *online program* $\Gamma$ runs on *slots*, which are all one-time or all reusable; a slot names some records and, together with their public data, determines a set $W$ of parties. A deterministic algorithm computes the next linear map from the input, the public data, the values opened so far and $H$, or stops, for instance at a public test (a *guard*). The depth $d$ is the largest number of maps.

In the parties' protocol $\pi_\Gamma$, a party checks that the slot's set $W$ is allowed and contains it, that it approved the input and that the session (the slot, with the input if slots are reusable) is new. On a one-time slot it then runs an echo among $W$: a request for the zero map under a label that names the slot and the input. After that it requests the maps in order. The *ideal execution* $\mathsf{Exec}(\Gamma,\mathsf S)$ is one machine with no shares and no messages. It binds a slot to an accepted input, a one-time slot to one input only, and at each call applies the next map and gives the value to the adversary. On a one-time slot an input is accepted once every honest member of some allowed set has approved it, and on a reusable slot once one of them has.

In the levels of unforgeability of [Bellare, Tessaro and Zhu](https://eprint.iacr.org/2022/833), extended to several rounds, the reusable case is TS-UF-0, and the one-time case is TS-UF-1 when approvals apply to all sets and TS-UF-4 when they name their set. Our games are weaker than theirs (Section 2.7). Signers count at approval, the weakest of the three ways of counting them in [note 000001](../000001-threshold-ml-dsa/specs/definitions.md#forgery); $f$ parties may be corrupt rather than $T-1$; and approvals add up across sessions unless inputs include a session identifier.

## The realization theorem

Whatever the source, program and corrupt set,

```math
\pi_\Gamma(\mathcal F_{\mathrm{open}}[\mathsf S]\,\|\,H)\;\to_0\;\mathsf{Exec}(\Gamma,\mathsf S).
```

The proof uses echo broadcast and determinism, and no algebra. The echo lets at most one input through on a one-time slot. By induction the honest requests for the $j$-th value coincide, since the parties agree on the input and on the true earlier values. So the simulator obtains each opened value from one call of the ideal execution ([Lean](lean/Frm/RunMain.lean)). The echo, the test of the approval and the rule that a session runs once are each needed: without any one of them some program over a finite ring $\mathbb K$ has error at least $1-1/|\mathbb K|$, in the sense of Section 3.1 ([Lean](lean/Frm/RunMutKey.lean)). An MPC layer with error $\delta$ and a reduction of the ideal execution with error $\varepsilon$ compose to error $\delta+\varepsilon$.

A *round* is two flights of messages, from the parties to an untrusted coordinator and back. If an opening takes one round and the network delivers, a session takes $d+1$ rounds on a one-time slot and $d$ on a reusable one, under the conditions of Proposition 6 ([Lean](lean/Frm/RunLiveTop.lean)). No party needs the last value, so for signatures it can go out as unchecked shares, and verifying the signature checks it.

## From the ideal execution to the single-party game

The remaining claim concerns one machine. Let $\mathsf{Sim}$ be an efficient algorithm that returns all opened values of a session, up to statistical distance $\varepsilon$, from the public key, the public part of the presignature, the input and the output of the single-party scheme. It calls $H$ and does not program it. If each presignature serves one session, then under the conditions of Definition 7 and Theorem 8 the ideal execution with $n$ presignatures realizes the single-party scheme, as an oracle on accepted inputs, with error $n\varepsilon$, for each key and with one simulator for all keys ([Lean](lean/Frm/StdKeyAt.lean)). There are two cases.

- *Presignatures have no public part.* The distance is taken over the draw of the presignature. A forgery against the threshold protocol is, up to $\delta+n\varepsilon$, an EUF-CMA forgery ([Lean](lean/Frm/EvJoin.lean)). Games that hide a bit in one challenge, among them pseudorandomness and a variant of IND-CCA, transfer with loss $2(\delta+n\varepsilon)$ under the conditions of Corollary 10 ([Lean](lean/Frm/GameSec.lean)).
- *Presignatures have a public part.* The target is the *game with presignatures*, in which the adversary sees a public part before it names the input for it ([Lean](lean/Frm/Joins.lean)), and which can be easier to win than EUF-CMA. Definition 7 requires the bound on the distance for each presignature, so two presignatures with the same public data and the same law of the output but different opened values, masks and noise included, force $\varepsilon\ge1/2$ ([Lean](lean/Frm/PreFloor.lean)). For the realization and the bound on forgery, an average over the presignatures with a given public part suffices ([Lean](lean/Frm/PreAvg.lean)).

Such a simulator exists for six classes of schemes. The table gives one or two instances of each, all with uniform nonces.

| class | instance | slot | openings, in order | $\varepsilon$ |
|---|---|---|---|---|
| evaluation | BLS, ElGamal | key only | $xH(m)$; $xC_1$ | 0 |
| Fiat–Shamir | Schnorr | $k$ | $kP$, then $k+cx$ | 0 |
| inversion | ECDSA | $k,\ k^{-1},\ k^{-1}x$ | $kP$, then $s$ | $t/(p-1)$ |
| | Boneh–Boyen, $(x+m)^{-1}P$ | $\omega,\ \omega x$ | $\omega x+m\omega$ and $\omega P$ | 0 |
| noisy evaluation | LWE decryption | noise $\nu$ | $\nu-\langle\mathbf a,x\rangle$ | $B_0/B$ |
| linear systems | UOV, MAYO | salt, $\mathbf M$, $\mathbf v'$ | salt, then $\mathbf v'+\mathbf M\mathbf t$ | 0 |
| selection | LMS, XMSS | $\alpha$, a table | $\alpha$, then the selected entries | 0 |

Here $C_1$ and $\mathbf a$ are first components of ciphertexts, $(r,s)$ is the ECDSA signature and $\omega$ is a uniform mask. Table 1 of the paper has 22 rows of instances, 17 of them with Lean proofs, and [SOUNDNESS.md](SOUNDNESS.md#instances) lists what each proof leaves out.

For ECDSA, at most $t$ nonces share an $r$, with $t=4$ for P-256 and secp256k1, and the error doubles against the standardized signer, which retries at a zero value. A UOV or MAYO signature is affine in $\mathbf t=H(m,\mathit{salt})$, with stored coefficients $\mathbf M$ and $\mathbf v'$; for MAYO, $m$ is the digest of the message. In LMS and XMSS, with one tree and a dealer, the hash of the randomizer $\alpha$ and $m$ selects chain values, and the reduction ends in a game where every leaf signs once, in an order that the adversary picks. The online steps of Potluck, the threshold protocol of [note 000006](../000006-faest/) for a variant of FAEST, fit this pattern, which the paper only sketches; that protocol also serves in [note 000008](../000008-threshold-mpc-in-the-head/) for MQOM and SDitH.

For decryption the result is the realization of a decryption oracle. The value $xC_1$ is opened after a test that $C_1$ lies in the group of order $p$. With this test alone ElGamal is not secure against chosen ciphertexts, nor are Paillier and plain LWE encryption, so the result helps where only honestly generated ciphertexts are approved. Flooding noise over $B$ integers hides a decryption error of size at most $B_0$, at the cost in the table for each coordinate. Ciphertexts with a larger error add a term that the transfer of games that hide a bit does not cover (Section 4.4).

Schemes with rejection sampling need another argument, since aborted attempts reveal values that no output explains. For ML-DSA, [note 000007](../000007-verified-ml-dsa/) proves what a rejected attempt may show, and [note 000001](../000001-threshold-ml-dsa/) gives reductions for threshold signers.

### Commitments that are public before the message

A value that does not depend on the input is not for that reason safe to reveal early. If $R$ is public before the message, the [ROS attack](https://eprint.iacr.org/2020/945) breaks Schnorr signatures once many presignatures are open ([Lean](lean/Frm/SigRos.lean)). A stored seed restores a reduction to key-only forgery. Each nonce comes with an independent uniform seed $\gamma$, which is opened after the message is fixed, and the challenge is computed on $R+\gamma P$. Under the conditions of Lemma 11, the reduction from the ideal execution loses $q(q_H+q+1)/p$ for $q$ openings and $q_H$ queries to $H$. For the parties, $\delta$ is added, and each call of the adversary that makes a party take a step counts in both $q$ and $q_H$. This is the presignature re-randomization of [Groth and Shoup](https://eprint.iacr.org/2021/1330) and of [Shoup](https://doi.org/10.62056/ahsgvurzn). We prove it for all linear identification schemes ([Lean](lean/Frm/SigSeed.lean)), and note 000001 adapts it to [ML-DSA in two rounds](../000001-threshold-ml-dsa/ideas/test-hidden/moulin-two-rounds.md).

### Locally sampled nonces

In FROST and protocols like it, signers draw their nonces locally, with no shared presignature and no MPC layer. If a trusted dealer shares the key by a scheme such as Shamir's, a change of variables on the shares reduces these protocols to one machine that holds the key, under the conditions of Theorem 13 ([Lean](lean/Frm/ConSplitKey.lean)). The game against this machine is still interactive.

- Commit-and-reveal signing in four or three rounds reduces to key-only forgery, and with proofs of knowledge to EUF-CMA security, under the conditions of Theorem 14 ([Lean](lean/Frm/ConComStd.lean)). Its commitments and tags are ideal, which asks for more than hiding and binding.
- For binding factors in the style of FROST2 the bounds are cited. For FROST2 itself this route reaches only TS-UF-0, and the analyses rewind the adversary with a square-root loss.
- For lattice signers that hold short independent pieces of the key and hide them by local rejection or noise flooding, the bounds are cited as well. If a signer sums several short pieces, the machine must draw those known to the adversary ([Lean](lean/Frm/ConDrawn.lean)), because an adversarially chosen piece can defeat local rejection ([Lean](lean/Frm/ConDrawnEx.lean)).

In the last two cases the paper only sketches how the cited analyses apply to the resulting game. A signer that can be made to forget that a local nonce was used can be made to disclose its share.

## MPC layers and online variants

A source is *dealable* if its records keep their values once created and reading them draws no coins (Section 6.2); the standard source qualifies. Let a dealer share each value of such a source by a uniform polynomial of degree $f$ over a finite field $\mathbb K$, where $N<|\mathbb K|$. A *tag* authenticates a message, and an ideal one passes only if the sender is corrupt or has tagged that message. On these shares we build three kinds of layer.

- *Shamir openings.* Request and share carry ideal tags, and the receiver tests the tags, its own share and the consistency of all shares (Section 6.3). Among $2f+1$ parties this realizes $\mathcal F_{\mathrm{open}}$ with error 0.
- *MAC openings.* With the same tags and tests, and pairwise MACs of $\lambda$ field elements, $f+1$ parties suffice, at error $|\mathbb K|^{-\lambda}$ for every delivery that a party tests.
- *Sums* use uniform pads that are fresh for every request and add up to zero over the set. No one learns a sum before the last honest party has contributed, so a sum whose label names the slot and the input can take the place of the echo. A sum is *plain* if nothing checks it, *verified* if the members can check the reported value using MACs, and *conditional* if its value is released only when the claimed values of other linear maps are correct. The layer for conditional sums accepts values and claims in $\mathbb K^\ell$ rather than in a group, and each of its masks belongs to one request of one fixed set (Section 6.4).

A variant takes the place of $\pi_\Gamma$ and realizes the same ideal execution, under the conditions of Proposition 16. With *late signer sets* the set is chosen at signing time among the holders of a slot, and parties test that a one-time slot has at most $n_h$ of them. Only the variants with late signer sets admit resets, which copy or roll back a party's session state, not its approvals or its state in the MPC layer. A *quorum* $V\subseteq W$ is a subset whose requests are enough for a delivery; quorums count as allowed sets, and $V=W$ in the table if there are none. Under *conditional release*, the variant on conditional sums, the parties act on the coordinator's unchecked reports of earlier values. A *masked* step is then an unverified sum hidden by a mask of its own, whose value $\mathsf{Sim}$ has to produce too, and a *claimed* step makes no request and takes the report as a claim.

| variant | slots | needs | condition | rounds |
|---|---|---|---|---|
| echo | one-time | openings | | $d+1$ |
| no echo | reusable | openings | one approval accepts; late signer sets and resets need no bound on the holders | $d$ |
| late signer sets, resets, quorums | one-time | openings; for quorums, Shamir openings with $`\lvert V\rvert\ge2f+1`$ | $`2\lvert V\rvert-n_h>f+e`$, with $n_h$ tested | $d+1$ |
| sums in place of the echo | one-time | a sum first, verified if $d>1$ | fixed set, one honest member | $d$ |
| late signer sets with a sum first | one-time | a verified sum first | $`2\lvert W\rvert-n_h>f+e`$, with $n_h$ tested | $d$ |
| conditional release | one-time | plain and conditional sums | fixed set of $2f+1$, later steps conditional, masked or only claimed, each request claiming all earlier reported values | at most $d$ |

The inequality says that any two sets or quorums share an honest party that cannot be reset, which ties a slot to one input with no agreement protocol. For these variants it cannot be relaxed. For any numbers with $`f<T\le n_h`$ that violate it, and the worst placement of corrupt and resettable parties, a slot opens on two inputs ([Lean](lean/Frm/LateExact.lean)), which for Schnorr signatures gives a forgery ([Lean](lean/Frm/LateForge.lean)). At $f=T-1$ the inequality forces $n_h=T$ and $e=0$: with one honest signer, the signer set of a one-time slot is fixed when the slot is prepared.

Each statement is for one variant on all slots of a source. The bounds on forgery extend to the variants. For games that hide a bit this is only argued, and not for conditional release (Section 8.2).

## Extensions

Four extensions change what the program runs on, under the conditions of Proposition 17.

- *Openings moved to preprocessing*, for maps that do not depend on the input, save a round and make the value public before the input is chosen, with the consequences described above.
- *Resharing* opens the key under a mask. The old parties keep their shares.
- *Derived keys* $x+\tau$, for a public tweak $\tau$, use affine maps and end in a related-key game. For BLS and Fiat–Shamir signatures $(R,k+cx)$ this game is won immediately if the hash input depends on neither the derived key nor the tweak. If the input includes the derived key, the game reduces without loss to EUF-CMA security on pairs of tweak and message, as Section 7.1 states ([Lean](lean/Frm/KeyRelGame.lean); argued for BLS with an asymmetric pairing). For ECDSA, unrestricted tweaks let one call of the signer win the game, and we have no bound for restricted tweaks.
- *One pool of presignatures for many keys.* Its slots must be independent of the key (which rules out the ECDSA slot with $k^{-1}x$) and serve one input across all keys, and approvals must name the key. A dealer shares each slot once for all keys ([Lean](lean/Frm/KeyPoolDealt.lean), for Shamir and MAC openings). When presignatures are public, the pool ends in a game that we have not bounded.

## Adaptive corruption

The realization theorem survives adaptive corruption, and the bounds on forgery carry over with no guess of the corrupt set. This does not extend to decryption or PRFs, nor to late signer sets, resets, quorums, conditional sums or the extensions. The MPC layer remains. Let all values be dealt at the start, with no public image, such as a multiple of $P$, of a single share, as in Proposition 18. Then Shamir openings in the field among $2f+1$ parties, with ideal tags, are adaptively secure, by a simulator that runs Gaussian elimination. For openings in a group, for instance $kP$ for a nonce $k$, a simulator of this layer with small error would compute discrete logarithms ([Lean](lean/Frm/AdWallAllInst.lean), for a source with one record), an obstacle described by [Groth and Shoup](https://eprint.iacr.org/2022/506). There are two ways around it.

- A stored seed puts all online openings of Schnorr signatures in the field, at the bound of the reduction to key-only forgery above. This reduction also performs the elimination. The solver in Lean is cubic in the number of slots and needs more than $2^{128}$ steps for $2^{42}$ used slots among three parties, which is why at budgets of this size the bound depends on a slot-by-slot elimination in linear time, argued on paper.
- Sums under ideal pads give, with all signers but one corrupt, BLS signatures in one round ([Lean](lean/Frm/AdPadLev.lean)) and, with MACs and ideal tags, Schnorr signatures in two, at error $1/|\mathbb K|$ per delivery ([Lean](lean/Frm/AdPadTop.lean)). The simulator alters these pads, so a PRF cannot supply them.

## Choosing a configuration

A configuration names a variant, an MPC layer, some properties of the program and the numbers $N,T,f,e,n_h$, the degree of Shamir's scheme, the quorum size, the MAC length and a cap on deliveries. A [short decidable test](lean/Frm/ArrDef.lean) checks conditions like those above. With a dealer of uniform sharings and ideal tags, and under the further premises of Theorems 20 and 21, which the test does not check, a configuration that passes realizes the ideal execution with error 0, or with the error of its MACs up to the cap ([Lean](lean/Frm/DlArr.lean)), and opens its values on a network that delivers and reports true values ([Lean](lean/Frm/ArrComplete.lean)). Some consequences for dealt presignatures:

- Schnorr, ECDSA, BBS, UOV and MAYO support signing with late signer sets and $e$ resettable parties if $2T-n_h>f+e$, using MAC openings, or Shamir openings with $T\ge2f+1$;
- BBS with $(x+\theta)^{-1}$ stored for the exponent $\theta$ of the signature, $(x+m)^{-1}P$ and ECDSA with a public $R$ run in one round for a fixed set with $f=T-1$; the target for ECDSA is the game with presignatures, and for $(x+m)^{-1}P$ we have no bound if $m$ is chosen adaptively and not hashed;
- Schnorr signatures with one honest signer take three rounds, or two with verified sums (a separate theorem, outside the test), and with ideal tags their bound is the single-party EUF-CMA bound plus the MAC error.

RSA-FDH and Paillier decryption have integer keys, lie outside the test and use replicated shares. All of this concerns the online phase. Whether a configuration is useful depends on the cost of the presignatures, which the framework takes as given.

## What is proved and where it stops

The development has about 97,000 lines of Lean and uses no axioms beyond Lean's standard three. [Claims.lean](lean/Claims.lean) fixes the statements of 383 security results. [Evidence.lean](lean/Evidence.lean) does the same for 617 supporting results: sessions that complete, premises that can hold, variants that break once a condition is dropped, call counts, and tests of the definitions on small systems. A further 503 tests run the layers, variants, extensions, schemes and simulators on small systems. `./check.sh full` builds everything and replays it in three kernels in 20 to 45 minutes on 12 cores. [SOUNDNESS.md](SOUNDNESS.md) lists the claims and what they depend on.

These limits matter to anyone who applies the results.

- *Preprocessing.* No protocol among parties for generating keys or presignatures is analysed. Presignatures without a public part for ECDSA, BBS, BBS+ and Boneh–Boyen are derived from an ideal arithmetic black box, in the cases given in [SOUNDNESS.md](SOUNDNESS.md#limitations).
- *Computational security.* The layers above have statistical errors. A computationally secure layer or source can serve as a premise, since the bounds on forgery and secrecy use its error only against distinguishers built from the adversary. This is proved for $\pi_\Gamma$ (Lean: [forgery](lean/Frm/RunFor.lean), [with guards, restricted approvals or session identifiers](lean/Frm/RunForAll.lean), [secrecy](lean/Frm/GameSecTwo.lean)) and argued for the variants, extensions and adaptive corruption.
- *Efficiency.* The model has no running time. When the public key determines the key, a simulator that inverts it works for every program that Theorem 8 admits. So the results rest on the simulators in the theorems, $\mathsf{Sim}$ among them, being efficient, which is seen by reading their code.
- *Completeness.* Realization is one-sided, in that a system that stops realizes every interface. Separate theorems show that configurations that pass the test, and most of the other systems, keep running and complete their sessions. They assume a network that delivers, sessions in sequence, no resets and corrupt members who follow the protocol, and they hold up to the first false claim in a claimed step. The round counts are for this network and are not lower bounds, and that an opening takes one round is read off the protocols.
- *Properties.* The ideal execution gives values only to the adversary and may run an accepted input many times. Nothing follows about output delivery under active faults, identifiable abort, or strong or one-more unforgeability.
- *Schemes.* Among schemes with public presignatures, only the form with a stored seed is reduced to a standard notion here. Notes 000006 and 000008 take this step for selection with random oracles, to ordinary and to key-only forgery. A hash or cipher of a secret together with the input (deterministic EdDSA nonces, SLH-DSA, FAEST as specified) enters the model only as a circuit.

Appendix A of the paper lists what an implementation has to add, such as atomic and durable marks on one-time values, unique encodings, labels and local approvals. Several natural ways of filling in these details lose the key.

## Of independent interest

Two parts of the Lean development can be reused. [lean/Base](lean/Base/) is a library of roughly 2,600 lines for constructive cryptography in core Lean: finite distributions and arithmetic, programs with oracles, resources, simulators, and serial and parallel composition, with a statistical, one-sided realization and no running time. The MPC layers (Shamir openings, MAC openings and sums under pads) are proved to realize the resources for openings or sums without reference to any online program, which lets another protocol in the same model be built on them by composition. That protocol inherits the layer's conditions on dealer, tags, pads and set sizes, and its error, which MACs, tags from dealt keys (Section 6.2) and integer shares make nonzero. The files of the layers import other parts of [lean/Frm](lean/Frm/), which holds the framework's proofs, so reusing them pulls in the whole package. The [Lean README](lean/README.md) is a guide to the development.

## Related work

The three-part split has appeared before. [Groth and Shoup](https://eprint.iacr.org/2023/1175) give a detailed account of it for Schnorr signatures, as does [Shoup's toolkit](https://doi.org/10.62056/ahsgvurzn), which contains a comparable program running on an ideal MPC engine. Chapter 4 of [Beaver's thesis](https://arxiv.org/abs/2101.12143) reduces a sequence of secure subprotocols on robustly shared values to one trusted host that returns each intermediate result. Assuming security against rushing, [Laur and Pullonen-Raudvere](https://doi.org/10.3390/cryptography5030022) reduce general MPC programs to a model where the adversary observes the published values and can alter only what the storage permits it to alter. Both [Acay, Gancher, Recto and Myers](https://arxiv.org/abs/2401.04131) and [Wys\*](https://arxiv.org/abs/1711.06467) relate distributed programs to their sequential source. [Meier's](https://eprint.iacr.org/2022/821) group reconstruction circuits are programs composed of staged homomorphisms, and a single protocol runs all of them. Simulation from the signature goes back to the work of Gennaro, Jarecki, Krawczyk and Rabin on [threshold DSS](https://doi.org/10.1007/3-540-68339-9_31) and [RSA](https://doi.org/10.1007/s001459910011).

[Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) found the attack behind the condition $2T-n_h>f+e$, and [PRAWNS](https://eprint.iacr.org/2026/2142) uses the condition for one-time keys. [Mallick and Chebolu](https://arxiv.org/abs/2610.07759) give the same inequality for signed votes, when replicas may forget a vote on recovery. In note 000001 the condition is [proved necessary](../000001-threshold-ml-dsa/proofs/lower-bounds/copies.md#4-twin-runs-and-the-tie) for ML-DSA nonces prepared before the message. Notes [000006](../000006-faest/) and [000008](../000008-threshold-mpc-in-the-head/) apply it to presignatures, and in note [000009](../000009-hash-based-ppss/) the one-time recovery values (tickets) fall under the case $f=T-1$.

Here the realization theorem also covers the echo, one-time slots, allowed sets and a random oracle, many classes of schemes fall under one condition, the variants and extensions share one ideal execution, and the theorems are proved in Lean. Section 10 of the paper gives the full discussion along with a table comparing the terms used here with those of notes 000001, 000006 and 000008.

## Contents

- [paper.pdf](paper.pdf), with its source in [writeup/](writeup/)
- [SOUNDNESS.md](SOUNDNESS.md): the claims and their basis
- [REQUIREMENTS.md](REQUIREMENTS.md): tools, versions and commands, and how to replay the proofs in two other kernels
- [lean/](lean/): the definitions and proofs, together with a reading guide
- [check.sh](check.sh): the checks of the text and the proofs, with stored runs in [results/](results/)

```sh
./check.sh quick   # links, Lean names and figures in the text, stored records
./check.sh one     # the realization theorem, from source
./check.sh full    # clean build, audit and replay of all proofs
./check.sh mutants # changes of definitions and statements
writeup/build.sh   # rebuild the paper
```

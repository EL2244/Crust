# Nunatak for two signers

Here we describe a two-party variant of [Nunatak](nunatak.md). Without a helper, a phone and a server, either of which may be corrupt, jointly sign under a standard ML-DSA-65 key (unmodified FIPS 204). No programming of the hash is used in the security argument. Readers are expected to know [Nunatak on oblivious transfer](nunatak-ot.md) and [the stored value](stored-value.md).

Each signer in Nunatak holds its part of the response as a residue modulo $`8q`$. The range of residues is divided into eight intervals, each containing $`q`$ values. The sum of the two parts can be written as $`q\mathbf{g} + \psi`$ with $`0 \le \psi < q`$. Here $`\psi`$, the wrapped response, is opened and subjected to the public test. The interval index $`\mathbf{g}`$ has to be computed with neither party revealing its part. Computing it is the only secret computation in Nunatak, namely a binary addition of the two parties' secret values. Nunatak brings in a third party to assist with each batch. In this variant the two parties compute it without assistance, and either of them may deviate from the protocol.

With both parties following the protocol, the addition is inexpensive. Achieving active security by checking every product inside it is the expensive part. Nothing inside the addition is checked here. The gain from an incorrect bit is instead bounded by three mechanisms:

- **Dither lock**: an incorrect carry becomes visible at the end in two small congruences. Because the phone releases its masks only under a key that the server can compute if both congruences hold, a deviation leaks no more than one bit about the signing key.
- **Audit**: opening and recomputing a random part of the preprocessed work puts every deviation at risk of detection.
- **Records**: a failed audit or dither lock leaves a record on that party's disk. A party holding a fixed number $`\varphi`$ of records against a partner stops signing with that partner.

In exchange, the design keeps state: records must persist and must never be rolled back.

## Passively secure addition

The part held by each party is an integer called its *index*. For each coefficient, the parties add their indices bit by bit without revealing them. At each bit position $`A`$ (the phone) holds a bit $`a`$ of its index and $`B`$ (the server) a bit $`b`$. The incoming carry is XOR-shared as $`\gamma = \gamma^A \oplus \gamma^B`$, which keeps it hidden from both parties. The outgoing carry is the majority of $`a`$, $`b`$ and $`\gamma`$, written here as

```math
a\gamma^A \oplus b\gamma^B \oplus a(b \oplus \gamma^B) \oplus b\gamma^A .
```

Each party computes one of the first two terms locally. The last two terms each multiply a bit of one party by a bit of the other, using one random oblivious transfer apiece. The party holding the first factor sends a *choice*, namely its bit masked by the transfer's random choice bit. The other party answers with a *correction*, which is its own bit masked by both messages of the transfer. With two products of two bits each, four bits are sent per bit position.

As an example, consider $`q = 41`$ with no key, so that values are residues modulo $`8q = 328`$. If $`A`$ holds 120 and $`B`$ holds 250, their sum 370 is congruent to $`42 = 41 \cdot 1 + 1`$, giving $`\mathbf{g} = 1`$ and $`\psi = 1`$.

Every bit an honest party sends is masked by a pad its partner does not hold, regardless of what the partner sent earlier. The interval index $`\mathbf{g}`$ is the top of the sum. That is, it is the top bits of the honest party's index, which are uniform and never seen by the partner, plus a function of the lower bits. Hence $`\mathbf{g}`$ is uniform even if a corrupt party made the carries incorrect. Next, $`\mathbf{w}_1`$ and $`\psi`$ are opened the same way as in Nunatak, along with a low part bound to $`\psi`$ by the stored value. Under MLWE, short masks hide them.

By an *attempt* we mean one nonce used with one challenge. Five out of six attempts end without releasing their masks. Since such an attempt reveals nothing whether or not its carries are correct, checking it would be wasted work. Correct carries are needed only in attempts that release their masks.

## Checking the sum modulo q and modulo 8

For odd $`q`$, a value $`X_j`$ modulo $`8q`$ is determined by the pair of its residues, $`\xi_j`$ modulo $`q`$ and $`\mathbf{u}_j`$ modulo 8. The second residue consists of three low bits and is the *dither* of $`X_j`$. The values 120 and 250 used earlier have dithers 0 and 2.

If $`\mathbf{g}`$ is correct and $`\psi`$ passes the public test, the equation $`X_A + X_B + 8c\mathbf{s}_1 = q\mathbf{g} + \psi`$ holds modulo $`8q`$. The check of this equation has two parts.

Modulo $`q`$ the term $`q\mathbf{g}`$ disappears. Linear MACs from VOLE (vector oblivious linear evaluation) check what is left. The owner of a value $`x`$ has the tag $`K + x\Delta`$, and its partner knows $`K`$ and the VOLE key $`\Delta`$. An incorrect opening gets through only if its sender guesses $`\Delta`$. Tags also extend to linear combinations of tagged values.

Modulo 8 the term $`8c\mathbf{s}_1`$ is zero, and as $`q \equiv 1 \pmod 8`$ the equation reduces to a congruence between the two dithers and the opened values:

```math
\mathbf{u}_A + \mathbf{u}_B \equiv \psi + \mathbf{g} \pmod 8 .
```

The earlier values make the left side $`0 + 2`$ and the right side $`1 + 1`$. If $`\mathbf{g}`$ is wrong, the two sides disagree. Parts of the commitment are reduced modulo $`16q`$ and carry dithers $`\mathbf{u}'_j`$ of four bits. As $`q \equiv 1 \pmod{16}`$, the same steps check $`\mathbf{w}_1`$ through $`\mathbf{u}'_A + \mathbf{u}'_B + o \equiv \psi' + \mathbf{w}_1 \pmod{16}`$, where $`\psi'`$ is the opened low part and $`o`$ a public centring constant. This congruence and the one modulo 8 are the two small congruences.

If both congruences hold and the committed masks are within their ranges, an attempt that passes the public test is an accepted iteration of the standard's signing loop, no matter how the interval indices were computed.

## The dither lock

In the two-party case, more can be done. From the dither it holds, each party can work out the dither the other must hold, since $`\psi`$ and $`\mathbf{g}`$ are public. For the earlier values, $`A`$ expects $`1 + 1 - 0 = 2`$, and $`B`$'s dither is indeed 2. This makes it possible for the phone to send its masks first:

1. The server proves in zero knowledge, on values tagged under the phone's VOLE key, that its masks lie within their ranges and that their low digits equal the dithers the phone expects. Such a proof consists of a short list of field elements, which the phone would check with one equation in its key. The server keeps back the last element.
2. From that equation the phone works out what the last element must be, and encrypts its masks under it. A true claim means the server holds this value, and a false one leaves the value hidden behind the phone's key.
3. After decrypting, the server checks the phone's masks against their commitments and the stored value, and the two small congruences in the clear. It shows one verdict, whichever test fails. Only if all pass does it output the signature and send the phone a hash of the last element under a label of its own, on which the phone clears its record.

The server fixes the tagged values in the batch, by committing to a hash of their differences from random tagged values. Before step 1 the server checks the phone's tags and its commitment to the stored value, and runs the public test. Before step 2 the phone checks the server's tags and commitments, runs the public test and recomputes the challenge from its own message. Without the last check the server hashes another message and forges.

The last element is not sent at any point. A corrupt phone that had all of the proof could test candidate dithers offline and find the server's without leaving a record.

## Leakage from incorrect carries and the audit

The sender of an incorrect bit learns nothing beyond whether the dither lock opens. The incorrect bit ties this outcome to a bit of the honest party's index. Such a [tested bit](nunatak-ot.md#selective-failure-and-the-packed-adder) carries information about the key, since $`\psi`$ is public.

The run can be simulated while the locks keep opening. Any lock, however, may be the first to stay shut, and the reduction, lacking the key, has to guess which. If aborting at the first failure is the only measure, the reduction loses a factor equal to the number of signatures, as happens in the two-party ECDSA of [Lindell, 2017](../../references.md#lindell17).

The audit puts a limit on this factor. The *items* that a batch produces are new nonces and new attempts on earlier nonces, and each involves one run of the addition, not shared with any other item. At the end of a batch, a coin that the parties generate jointly selects one item in 16. The two parties discard and open the selected item, and each of them recomputes all the carry shares that the other committed.

- Tags on the random choice bits of the transfers mean that an audit always detects an incorrect choice.
- An incorrect correction is detected half of the time, because it is multiplied by a bit of the honest party's index.

Put together, each deviation is caught with probability at least 1/32 before it can test anything. For each record that is never cleared, the reduction loses a factor of about 31, or approximately five bits of security.

The audit is this strong only if the parties keep to these rules:

- A party takes all its choice bits from its index and never uses one of its carry shares as a choice bit. A partner could otherwise make a carry nearly constant, and an error on that carry would seldom be detected.
- Outputs are committed before the coin, and a party opens its own only after its audit of the partner has passed. Without this, a corrupt party could abort without penalty whenever its guess turned out wrong. Nonces are generated one batch early, because rounding $`\mathbf{w}`$ cannot proceed without the interval index computed for its nonce.
- A party writes its record before it reveals its share of the coin, and before it sends or tests a dither lock. It clears the record when the check has passed, and in no other case. If the steps ran the other way round, a corrupt party would see the outcome first and abort. Even after a crash, a partner can clear the record, provided it stored what it owes. The stored data must be protected as carefully as the share, even after erasure. Before the coin, these data include $`\xi_j`$, and once $`\psi`$ is opened the share follows from $`\xi_j`$ and the party's part of $`\psi`$.

A batch has one coin, also after a crash: each party commits to its share of the coin, stores it with the partner's commitment, and tests the partner's opening on that commitment. A partner could otherwise toss again until an audit passes, or pick a coin that opens a nonce whose part of $`\psi`$ has been shown.

The audit cannot be the only safeguard. Incorrect carries that slip past it release views that reveal bounds on $`c\mathbf{s}_1`$. The dither lock limits this leakage to one bit.

## Security

The result lets a pair of signers sign with no helper. Either party may be corrupted, and the hash is not programmed. The two signers may be any two members of a group of $`N`$ ($`T = 2`$ of $`N`$), of which at most one is corrupt and controls the network. The cap of 16 on $`(N - 1)\varphi`$ gives $`N \le 17`$. $`\Phi`$ denotes the number of records that are never cleared. While records persist, $`\Phi`$ cannot exceed $`(N - 1)\varphi`$. The argument is given as a sketch along the lines of Nunatak's, and it leaves $`H`$ unprogrammed. It gives up a factor of roughly 31 on every such record. The bound on forgery is then about $`31^\Phi`$ times the probability of forging against the standard signer, with MLWE terms for every attempt, one MSIS term and statistical terms added. Oblivious transfers, VOLE, links and key generation are ideal in the argument. Its scope is limited to parties whose records originate in runs of the protocol.

The MSIS term accounts for the key share. At the start of a session a signer binds its share to tags, and no test is ever applied to the share. When the carries are correct, a wrong share clears the dither lock only if $`c`$ times its difference from the true share is zero, or if that product is a short vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$.

In sum, the core depends on the standards, on the MLWE and MSIS problems of ML-DSA-65 and on the premise that ExpandA gives typical matrices. The hashes other than $`H`$ are random oracles, which the argument reads and programs. Over many attempts the short masks erode the margin on the MLWE problem of ML-DSA-65, as they also do in Nunatak. Each session's base transfers bring in further MLWE terms, with the result that sessions, failed ones among them, eat into this margin too. The margin comes back only if MLWE is assumed at the masks' own widths. The oblivious transfers and VOLE have two instantiations: silent OT and VOLE from LPN, or conventional OT extension, whose security comes from ML-DSA's lattice problems, for a key on which no party has allowed silent OT or VOLE.

The noise weights for LPN of this kind at 192 bits or over a 23-bit prime do not come from a published parameter set. They are an open choice, and no security level is claimed for any choice of them. A partner who breaks an LPN instance later on learns past nonces as well as the key.

The argument addresses static corruption and classical adversaries, and leaves out strong unforgeability and resharing. One honest approval signs if the partner cheats. Signatures can be told from a single signer's, and $`\mathbf{t}_0`$ is shown.

## State requirements

- **Records must be durable.** With no stop, a partner tests the key in one attempt after another and learns it. Restoring a disk from an old copy forgets records and so allows a cheater further failed checks, at five bits each. Refreshing the shares does not reset the records. When counts restart, $`\Phi`$ grows by $`\varphi`$, and if seeds repeat as well, the share is disclosed.
- **Only the owning signer may write to the disk.** A party with write access that watches whether a load succeeds can read out the stored secrets one byte at a time, [as for Nunatak's store](../../proofs/nunatak-resets.md#2-stores-restarts-and-several-processes).
- **Losing the store ends the pair.** The pair cannot go on after a store is lost or refused. A partner can also force this end, by falling silent at the right moment or by losing its disk at that moment.
- **A spent nonce is never used again.** A signer marks a nonce spent before it sends any bit of its part of $`\psi`$, and an audit spends the nonce of each item that it opens. Two challenges on one nonce give the share by one division. A nonce also has one attempt at a time: a signer joins a batch only if each nonce that it names stands once, is not spent and has no open attempt. Otherwise one attempt could show the part of $`\psi`$ and an audit of another $`\xi_j`$, which together give the share.
- **Items are kept in memory.** A failed check of a tag, an opening, an audit or a lock ends the session with its keys and items. A clone of the process answers two challenges on one nonce, thereby disclosing its share, and so does a random source that repeats.
- **One process at a time works on a stored share.** It ends its sessions when it relinquishes the share or when its disk is restored. A second live process on the share is outside the argument's scope, and if the disk is also restored under it, a cheater loses nothing by failing audits.

## Comparison

Relative to Nunatak, the pair trades the helper for persistent records. When the proof is allowed to program the hash, two signers can test locally and need no adder, as two designs do. One is [Rime](../test-split/rime.md) with accept bits first, where each signer tests the piece it holds. This variant accepts a weaker notion of signing, in which an announced attempt qualifies as signed. The other is Mithril by [Celi, del Pino, Espitau, Niot and Prest, 2026](../published/published-stock.md), which serves groups of up to six parties.

With three signers no party can determine a partner's dithers. A short joint test therefore replaces the dither lock. [An idea for many signers](nunatak-many.md) develops that test further. Short masks cannot be traded for [a band](band-opening.md) here: a band opens masks on failed attempts.

## Related work

The paradigm of [Hazay, shelat and Venkitasubramaniam, 2020](https://eprint.iacr.org/2020/139) is to run a passively secure protocol and to check its output with a smaller actively secure one, accepting one bit of leakage. Audits of runs that do not depend on the inputs have their origin in covert security, and [Mohassel and Riva, 2013](https://eprint.iacr.org/2013/051) pair such audits with one bit of leakage. The addition's gates on XOR shares, with an oblivious transfer for each product, are those of [Goldreich, Micali and Wigderson, 1987](https://doi.org/10.1145/28395.28420), in the form described by [Asharov et al., 2013](https://eprint.iacr.org/2013/552) (section 2.4).

# Staged openings on three helpers: specification

The late form of the stored value on helpers is the subject of this file. Three helpers hold an ML-DSA-65 key in Nunatak's three pieces, and they prepare batches for any named set of $`T`$ or more signers. From top bits and the stored value, the signers then compute signatures that verify under FIPS 204 exactly as published. This file fixes the data, the steps, the checks and the duties of the callers. It makes the tests that [section 3 on the stored value](../proofs/stored-value.md#3-three-helpers-with-the-stored-value-late) and Tables [A](../proofs/nunatak-helpers.md#2-setting) and [B](../proofs/nunatak-helpers.md#3-a-batch) of Nunatak by three helpers ask of the late form. [The idea page](../ideas/test-opened/stored-value.md) explains the design and [sketches](../ideas/test-opened/stored-value.md#security) how [the theorem for three helpers](../proofs/nunatak-helpers.md#6-the-theorem) carries over to it. This specification extends Nunatak's, [specs/nunatak.md](nunatak.md), which the rest of this file calls the *base*. "Base section 4" points to section 4 of that file, and "section 4" with no prefix points to a section of this one.

## 1. Setting

There are three *helpers*, numbered 0, 1 and 2, any number of *signers*, and an untrusted *coordinator* that relays all messages. The helpers are the three parties of base sections 1 and 7. Piece $`i`$, the pair key $`K_i`$ and a signer's seed $`k_i`$ belong to the two helpers other than $`i`$. A batch fixes roles: the dealer $`D`$ and the *evaluators* $`E_1`$ and $`E_2`$, which are the base's first and second signer in the adder and sign nothing here. Pieces $`A`$, $`B`$ and $`C`$ are named by the roles as in the base, and $`J`$ stands for 0, 1 or 2 where one of them enters a byte string as a role ($`A`$ is 0, $`B`$ is 1, $`C`$ is 2). $`D`$ holds $`A`$ and $`B`$, $`E_1`$ holds $`A`$ and $`C`$, and $`E_2`$ holds $`B`$ and $`C`$.

An adversary may corrupt one helper from the start, the coordinator, the network apart from the links that sections 3 and 9 have the callers authenticate (offers, replies, requests to remove and reports), and signers as they register, up to $`T - 1`$ on the list of each honest helper. $`T`$ is a number that each helper keeps and enforces. A signer has a *name* of 32 bytes, which the callers bind to its identity key and to those of the three helpers (section 9).

Symbols of ML-DSA-65, $`G`$, places of coefficients, the test and its windows are those of the base. The aborts are those of base section 1, with these meanings added. Order also covers a name that is not listed, a set below $`T`$ and a nonce that a signer does not hold. Mac also covers an echo, a token or a verdict that fails. Used also covers an approval that has ended and a nonce with another attempt's mark. Verify is the coordinator's alone. Where two checks of a step fail, either reason may be given.

## 2. Primitives

$`F`$, $`\mathsf{Own}`$, $`\mathsf{MAC}`$, the samplers, $`\mathsf{pack}`$ and $`\mathsf{le}_{32}`$, $`\mathsf{le}_{64}`$ are those of base section 2. A reader of $`\mathsf{pack}`$ refuses (Malformed) another length and a padding bit that is not zero, and a reader of $`\mathsf{pack}(\cdot, 23)`$ a value of $`q`$ or more. A label in quotation marks that starts with a slash stands for "nunatak-helpers" followed by it, so "/pool" is "nunatak-helpers/pool". $`\mathsf{cS}(\mathsf{label}; x)`$ is cSHAKE256 with that customization on $`x`$, and $`[n]`$ after a stream takes its first $`n`$ bytes. A number of an attempt, a nonce, a place, a position, a helper or a piece takes one byte, unless it is the last argument of $`F`$ or stands in the base's encoding of a plan.

**The field.** $`\mathbb{F}`$ is $`\mathbb{E}_q = \mathbb{Z}_q[x]/(x^{11} - 2)`$ of base section 5. An *element* is drawn by 11 calls of BelowQ. Inside $`\mathsf{pack}(\cdot, 23)`$ it counts as its 11 coefficients, lowest first, and elsewhere it has the 33 bytes of the base. For $`\mathbf{a} \in R_q^5`$ and $`\mathbf{b} \in R_q^6`$, $`\langle\langle \mathbf{a}, \mathbf{b} \rangle\rangle \in \mathbb{F}^{256}`$ holds at place $`n`$ the element with coefficients $`\mathsf{NTT}(\mathbf{a}_0)[n], \dots, \mathsf{NTT}(\mathbf{a}_4)[n], \mathsf{NTT}(\mathbf{b}_0)[n], \dots, \mathsf{NTT}(\mathbf{b}_5)[n]`$, for the NTT of FIPS 204 (Algorithm 41). $`\langle K, x \rangle`$ is the inner product over $`\mathbb{F}`$, $`K \ast \mathbf{v}`$ the product place by place on the first 256 places, and $`\langle \hat{c}, \sigma \rangle = \sum_n \mathsf{NTT}(c)[n]\sigma_n`$.

**Names.** With $`\mathsf{t0p} = \mathsf{pack}(2^{12} - \mathbf{t}_0, 13)`$ (2,496 bytes, for $`\mathbf{t}_0`$ in $`(-2^{12}, 2^{12}]`$):

| Name | Value | Bytes |
|-|-|-|
| run | SHA3-512("/run" ‖ pk ‖ t0p ‖ the piece hashes of pieces 0, 1 and 2) | 64 |
| fingerprint $`h`$ of a seed $`k`$ | Own($`k`$, "/fingerprint", 0)[64] | 64 |
| pid | SHA3-512("/pool" ‖ pool) | 64 |
| bd | SHA3-512("/body" ‖ request) | 64 |
| rid | SHA3-512("/request" ‖ pid ‖ bd) | 64 |
| hedge of a helper | Own(tk, "/hedge", 0)[32], for its token key tk | 32 |

**Streams.** For a signer at place $`j`$ of a pool and its seed $`k`$ for piece $`J`$, $`[\mathsf{a}]_{j,J}`$ is read from $`F(k; \mathsf{id}, \mathsf{label}, \text{number})`$ as in Table 1. The sum over all places of the pool is $`[\mathsf{a}]_J`$, which both holders of $`J`$ compute. An attempt has the number $`t`$ in its batch rid. The *name of a nonce* is $`(\mathsf{rid}', n)`$, the batch that made it and its number there.

| Value | id | Label | Number | Read as |
|-|-|-|-|-|
| $`[\xi]`$ | $`\mathsf{rid}'`$ | "/xi" | $`n`$ | 1,280 values by BelowQ |
| $`[R^u]`$ | $`\mathsf{rid}'`$ | "/ru" | $`n`$ | 1 element |
| $`[R^m]`$, $`[R^\eta]`$ | rid | "/rm", "/reta" | $`t`$ | 1 element each |
| $`[s]`$ | rid | "/s" | 0 | 1,280 values by BelowQ |
| $`[K]`$, $`[M]`$ | rid | "/key", "/view" | 0 | 259 and 2 elements |
| $`[\sigma, p]`$ | rid | "/sigma" | $`p`$ | 256 elements |
| $`[\tau, p]`$ | rid | "/tau" | $`256p + t`$ | 1 element |
| subkey $`\varkappa_{j,J}`$ of attempt $`t`$ | rid | "/subkey" | $`t`$ | 32 bytes |
| keys of verdicts | rid | "/verdict-first", "/verdict-second" | 0 | 32 bytes each |

**Table 1.** The streams of a seed. A value with the number $`t`$ serves attempt $`t`$ only. The number $`p`$ names a part (section 5).

**The hash** $`\mathsf{G}`$ is cS("/g"; ·) on one ASCII letter for its use, then the values below, with a seed $`R \in \mathbb{F}`$ in 33 bytes.

| Value | Input | Read as |
|-|-|-|
| $`\mathsf{G}_\eta(\mathsf{rid}, t, J, R)`$ | "e" ‖ rid ‖ $`t`$ ‖ $`J`$ ‖ $`R`$ | 1,536 calls of Small(4) |
| $`\mathsf{G}_u(\mathsf{rid}', n, J, R)`$ | "u" ‖ $`\mathsf{rid}'`$ ‖ $`n`$ ‖ $`J`$ ‖ $`R`$ | 1,280 calls of Small(3) |
| $`\mathsf{G}_m(\mathsf{rid}, t, J, R)`$ | "m" ‖ rid ‖ $`t`$ ‖ $`J`$ ‖ $`R`$ | $`-171 +`$ Below(342, 9), 1,280 times |
| $`\mathsf{G}_V(\mathsf{rid}, t, J, j, \varkappa)`$ | "V" ‖ rid ‖ $`t`$ ‖ $`J`$ ‖ $`j`$ ‖ $`\varkappa`$ | 1,536 values by BelowQ |

$`[\mathbf{V}]_{j,J}`$ is $`\mathsf{G}_V(\mathsf{rid}, t, J, j, \varkappa_{j,J})`$. The *hash of a view* $`\delta \in \mathbb{F}^2`$ is two elements from cS("/view"; rid ‖ $`t`$ ‖ $`\mathsf{le}_{64}(\lvert M' \rvert)`$ ‖ $`M'`$ ‖ pack($`R'`$, 23) ‖ pack($`\psi'`$, 23) ‖ pack($`\psi`$, 23)). It reads $`M'`$ itself and not $`\mu`$, since the proof asks nothing of $`H`$.

## 3. Keys and registration

**Helpers.** The helpers run key generation, or the import of a key that its owner splits, as in base section 7, with all its duties. A helper starts from its share, the number $`T`$ with $`1 \le T \le 255`$ and a *token key* tk of 32 uniform bytes, new for each share, that nobody else learns. It keeps its two pair keys, its two pieces of $`\mathbf{s}_1`$, pk, $`\mathbf{t}_0`$ and the name *run*, which it forms from the share alone: it computes the piece hashes of its own two pieces and holds the third. It then has no use for the salts and the pieces of $`\mathbf{s}_2`$, and keeps run as a value. Its list of signers is empty, and it has no registration or batch in work. So pieces, pair keys and name are taken up in one step, and a helper on a new share keeps nothing of the old one. Put $`\mathbf{t} = 2^{13}\mathbf{t}_1 + \mathbf{t}_0 \bmod q`$.

**Registration** gives a signer three new seeds and each helper two of them. The caller of each sender authenticates each *offer* and each *reply* whole, under the sender's identity key, and the caller of the receiver checks this before the step (section 9). KEM is ML-KEM-1024, as in base section 7. Below, $`i`$ is a helper, and $`J`$ runs over the two pieces that it holds, as helper numbers and in increasing order.

```text
Hello, the signer, with its name, 32 fresh secret bytes s and its clock:
 1. own ← cS("/own"; s ‖ le64(clock) ‖ name)[32]; send hello ← Own(own, "/hello", 0)[32]

Offer, helper i, on hello, with the name that its caller admits, 32 fresh secret bytes s and its clock:
 1. refuse (Malformed) unless len(hello) = 32; refuse (Order) a name that the helper lists
 2. own_i ← cS("/own"; s ‖ le64(clock) ‖ name ‖ hedge)[32]
 3. for each J: (d ‖ z) ← Own(own_i, "/kem", J)[64]; (ek_J, dk_J) ← KEM.KeyGen_internal(d, z)
 4. offer_i ← "/offer" ‖ run ‖ i ‖ name ‖ hello ‖ the two ek_J; od_i ← SHA3-512(offer_i)
 5. drop what waits under the name from an earlier try; keep od_i and the two dk_J under it; send offer_i

Reply, the signer, on the three checked offers:
 1. refuse (Malformed) an offer of another length than 3,286 bytes; refuse (Order) unless offer_i starts
    with "/offer" ‖ run ‖ i ‖ name ‖ hello, for one value run in all three and its own name and hello
 2. oa ← SHA3-512(offer_0 ‖ offer_1 ‖ offer_2); k_J ← F(own; oa, "/seed", J)[32] for J = 0, 1, 2
 3. for each i and J: (ss, ct) ← KEM.Encaps_internal(ek_J of offer_i, F(own; od_i, "/coins", J)[32]);
    refuse (Malformed) if ek_J fails FIPS 203, 7.2; box ← ct ‖ (k_J ⊕ F(ss; od_i, "/seed-pad", J)[32])
 4. reply_i ← "/reply" ‖ od_i ‖ the two boxes (3,285 bytes)
 5. send reply_0, reply_1, reply_2 and the fingerprints h_0, h_1, h_2; keep name, k_0, k_1, k_2; erase own

Take, helper i, on the checked reply_i of the name that its caller gives:
 1. refuse (Order) unless a try of the name waits for its reply
 2. refuse (Malformed) another length; refuse (Order) unless reply_i starts with "/reply" ‖ od_i;
    then take the try, whose dk_J serve step 3 only and are erased
 3. for each J: ss ← KEM.Decaps(dk_J, ct); k_J ← the padded seed ⊕ F(ss; od_i, "/seed-pad", J)[32]; h_J ← its fingerprint
 4. keep both seeds under the name, as waiting (Offer dropped any that waited before); send Echo(J, i, 3 - i - J) for each J

List, helper i, on two echoes for the name that its caller admits, one for each J from the other holder o = 3 - i - J:
 1. refuse (Order) unless seeds of the name wait
 2. refuse (Malformed) unless the input has 64 bytes, and (Mac) unless each is Echo(J, o, i) on its own h_J
 3. list the name with both seeds and fingerprints; the seeds wait no more

Echo(J, from, to) = MAC(F(K_J; run, "/echo", 0)[32], "/echo-register", run ‖ from ‖ to ‖ name ‖ J ‖ h_J)
```

Tries of different admitted names may run side by side, and then share the four rounds. A refusal ends the step for its name alone. From the first List on, the callers admit no further name until each of the three helpers has written its own lasting state to its own store (section 9). A helper's state is its number, $`T`$, run, tk, pk, $`\mathbf{t}_0`$, pair keys, pieces of $`\mathbf{s}_1`$ and the list, stored as one string under authentication and secrecy. An offer names its sender, its receiver and, through hello, this try. A reply names the same through $`\mathsf{od}_i`$, which reads the one-time keys, so a reply serves no other name, helper or try. A signer that registers again is a new signer: its caller first erases the old seeds with all batches and approvals. A refusal in Offer, Take or List changes nothing. A helper's caller may *remove* a name at any time, which drops its entry, its try and its waiting seeds. A removal ends the admission: the caller gives the name to no Offer and no List until the three callers have admitted it anew. Reply uses up own, so a hello serves one Reply.

## 4. Pools, plans and requests

A *pool* fixes all that the batches on one stock of nonces share. It is the byte 1 (the *form* of this file) ‖ the roles' byte of base section 4 ‖ run ‖ pk ‖ t0p ‖ one byte $`n`$ ‖ $`n`$ entries name ‖ $`h_0`$ ‖ $`h_1`$ ‖ $`h_2`$, which is $`4515 + 224n`$ bytes. The signer of entry $`j`$, from 0, has *place* $`j`$, and the set $`S`$ is all $`n`$ of them. Each party refuses (Malformed) a pool of another length, with $`n = 0`$, with a roles' byte that names no roles, or with names that do not rise strictly as byte strings, and (Order) a pool of another form.

- A *helper* also refuses (Order) unless run, pk and t0p are its own, it has the role that the step asks for, $`n \ge T`$, and each name is on its list with the pool's fingerprints for the two pieces that it holds.
- A *signer* also refuses (Order) unless its name is there with its own three fingerprints.

A *plan* is that of base section 4, with its encoding and its checks. Each party refuses (Order) a plan whose roles are not the pool's. An old nonce is named in the plan by (bd′, $`n`$), the value bd of the batch that made it, and each party forms its name with $`\mathsf{rid}' =`$ SHA3-512("/request" ‖ pid ‖ bd′) for the pid of the present pool. So an old nonce has the form, key, run, roles, set and fingerprints of the batch that names it, and its old request need not travel. A fresh nonce has $`\mathsf{rid}' = \mathsf{rid}`$.

A *request* is the plan ‖ one *fresh value* of 32 bytes from each signer, by place ‖ one of 64 bytes from $`E_1`$ ‖ one from $`E_2`$. A signer's is cS("/fresh"; $`s`$ ‖ $`\mathsf{le}_{64}`$(clock) ‖ name)[32] for 32 fresh bytes $`s`$ of its caller. An evaluator's is cS("/fresh"; $`s`$ ‖ $`\mathsf{le}_{64}`$(clock) ‖ hedge)[64] for 64 fresh secret bytes $`s`$.

## 5. A batch

**Pieces.** For a piece $`J`$, a nonce $`(\mathsf{rid}', n)`$ and an attempt $`t`$ on it, both holders compute:

1. $`\xi_J = [\xi]_J`$, $`\mathbf{u}_J = \mathsf{G}_u(\mathsf{rid}', n, J, [R^u]_J)`$, $`X_J = \xi_J + q((\mathbf{u}_J - \xi_J) \bmod 8)`$ and $`\mathbf{Y}_J = \lfloor X_J/8 \rfloor`$.
2. $`\mathbf{m}_J = \mathsf{G}_m(\mathsf{rid}, t, J, [R^m]_J)`$, $`R^\eta_J = [R^\eta]_J`$ and $`\eta_J = \mathsf{G}_\eta(\mathsf{rid}, t, J, R^\eta_J)`$.
3. From $`F(K_J; \mathsf{rid}, \texttt{nunatak-helpers/attempt}, t)`$: $`\mathbf{m}'_J = -9 +`$ Below(18, 5), 1,536 times, then $`\mathbf{u}'_J`$ by 1,536 calls of Small(4).
4. $`X'_J`$ and $`\xi'_J`$ by Algorithm 3 of the base, and the indices of base section 3 with $`\eta_A`$ and $`\eta_B`$ as its $`\nu_A`$ and $`\nu_B`$.
5. The piece of the stored value, $`\mathbf{V}_J = 16\mathbf{m}'_J + \mathbf{u}'_J - 2\mathbf{A}(8\mathbf{m}_J + \mathbf{u}_J) \bmod q`$.
6. $`x_J \in \mathbb{F}^{259}`$: $`\langle\langle \xi_J, \xi'_J \rangle\rangle`$, then three elements, $`R^\eta_J`$ at place $`256 + J`$ and zero at the other two.

Once per batch: $`K^J = [K]_J`$, $`M^J = [M]_J`$, $`\mathbf{s}_{2,J} = [J = C]\mathbf{t} - \mathbf{A}\mathbf{s}_{1,J}`$ and $`\mathbf{v}_J = \langle\langle 8\mathbf{s}_{1,J}, -16\mathbf{s}_{2,J} \rangle\rangle`$.

**The engine.** On these indices the helpers run Algorithms 4, 5, 6 and 7 of base section 4 and the check of base section 5, with $`\mathsf{sid} = \mathsf{rid}`$ and the base's labels. Four things fall away: the base's request with its tags (step 1 of Algorithm 6), the signing tags (step 6, and their place in steps 7 and in Begin, step 3), the base's rules on old nonces and its record of sid, which the rules below replace, and the relay by $`E_1`$, since the coordinator carries the dealer's part $`P_2`$ to $`E_2`$. It ends with $`\mathbf{g}`$ of each fresh nonce and $`\hat{\mathbf{w}}_1`$ of each attempt at both evaluators. Each puts $`\tilde{\mathbf{w}}_1 = \hat{\mathbf{w}}_1 + \eta_C \bmod 16`$, and the *list* is $`\mathsf{pack}(\tilde{\mathbf{w}}_1, 4)`$ of all attempts in order, 768 bytes each.

**Parts.** Each lock key $`K^J`$ meets the three pieces in two *parts*, one at each holder of $`J`$. A part is masked by streams of both pieces of its holder.

| Part $`p`$ | 0 | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|-|
| lock $`J`$ | $`A`$ | $`A`$ | $`B`$ | $`B`$ | $`C`$ | $`C`$ |
| holder | $`D`$ | $`E_1`$ | $`D`$ | $`E_2`$ | $`E_1`$ | $`E_2`$ |
| covers the pieces | $`A, B`$ | $`C`$ | $`A, B`$ | $`C`$ | $`A, C`$ | $`B`$ |
| masked by the pieces | $`A, B`$ | $`A, C`$ | $`A, B`$ | $`B, C`$ | $`A, C`$ | $`B, C`$ |

With $`I`$ over the covered pieces and $`I'`$ over the masking ones, $`\bar\sigma_p = K^J \ast \sum_I\mathbf{v}_I - \sum_{I'}[\sigma, p]_{I'}`$ once per batch, and $`\bar\tau_p = \langle K^J, \sum_Ix_I \rangle - \sum_{I'}[\tau, p]_{I'}`$ for each attempt.

**The hand-off** is public, and no helper or signer checks the values in brackets. Each row starts with one $`\mathsf{pack}(\cdot, 23)`$ of all values in brackets.

| From | Bytes, in order |
|-|-|
| $`D`$ | [$`\mathbf{s}_{1,A} + \mathbf{s}_{1,B} - [s]_A - [s]_B`$; $`\bar\sigma_0`$; $`\bar\sigma_2`$; for each $`t`$: $`\mathbf{V}_A + \mathbf{V}_B - [\mathbf{V}]_A - [\mathbf{V}]_B`$, $`\bar\tau_0`$, $`\bar\tau_2`$] |
| $`E_1`$ | [$`\mathbf{s}_{1,C} - [s]_C`$; $`\bar\sigma_1`$; $`\bar\sigma_4`$; $`M^A`$; for each $`t`$: $`\bar\tau_1`$, $`\bar\tau_4`$, and for odd $`t`$ $`\mathbf{V}_C - [\mathbf{V}]_C`$]; the entries of the list with even $`t`$; its token for each fresh nonce; its verdict for each place |
| $`E_2`$ | [$`\bar\sigma_3`$; $`\bar\sigma_5`$; $`M^B`$; $`M^C`$; for each $`t`$: $`\bar\tau_3`$, $`\bar\tau_5`$, and for even $`t`$ $`\mathbf{V}_C - [\mathbf{V}]_C`$]; the entries of the list with odd $`t`$; for each fresh nonce $`\mathsf{pack}(\mathbf{g}, 3)`$ and its token; its verdict for each place |

An evaluator's *token* for a nonce is MAC(tk, "/token", $`\mathsf{rid}'`$ ‖ $`n`$ ‖ pack($`\mathbf{g}`$, 3)). Its *verdict* for place $`j`$ is MAC(vk, "/verdict", rid ‖ SHA3-512(list)). The key vk is the XOR of the two keys of Table 1 from $`k_{j,A}`$ and $`k_{j,C}`$ under "/verdict-first" for $`E_1`$, and from $`k_{j,B}`$ and $`k_{j,C}`$ under "/verdict-second" for $`E_2`$. Below, $`\mathsf{len}(x)`$ is $`\mathsf{le}_{32}`$ of the length of $`x`$, followed by $`x`$.

```text
Open, a signer, on 0 ‖ pid ‖ plan or on 1 ‖ len(pool) ‖ plan, with s and the clock:
 1. refuse (Malformed) a first byte above 1; take the pool from the message, or the kept pool of this pid
    (Order if it keeps none); test pool and plan, and refuse (Malformed) bytes after the plan
 2. for each old nonce: refuse (Order) unless it holds the name, and (Used) if the name has a mark
 3. keep pool, plan and its fresh value as waiting, in place of what waited; send the fresh value

Open, an evaluator, on len(pool) ‖ plan, with s and the clock:
 1. refuse (Order) while an exchange is in work; test pool (as E1 or E2) and plan, as a signer does
 2. keep pool, plan and its fresh value as waiting, in place of what waited; send the fresh value

Deal, D, on len(pool) ‖ request:
 1. test pool and plan; refuse (Malformed) unless the request ends the message; use the 2n seeds that the
    test matched, and no others
 2. send len(P1) ‖ len(P2) ‖ its hand-off, for the parts P1 and P2 of Algorithm 6; keep nothing

Begin, E1 on request ‖ olds ‖ P1, and E2 on request ‖ olds ‖ len(P2) ‖ the first body of E1,
where olds holds pack(g, 3) and the receiver's token for each old nonce:
 1. refuse (Order) unless a fresh value waits; take it, with pool and plan, whatever follows
 2. refuse (Malformed) another layout; refuse (Order) unless the request has this plan and, at its role's
    place, this fresh value; test the pool again, take a copy of the 2n seeds that the test matched, and use
    only these until the exchange ends; refuse (Mac) unless each token holds
 3. run Begin of Algorithm 7 from the test of the part's MAC on (P1 comes with no length); send as below

Exchange, an evaluator, on a body: refuse (Order) unless an exchange is in work; run Take of Algorithm 7.
    An abort ends the exchange.
    Until it has finished it sends 0 ‖ its body. When it has finished it sends 1 ‖ len(its body, which may be
    empty) ‖ its hand-off, and keeps nothing of the batch.

Accept, a signer, on the fresh values of the request ‖ the list ‖ the verdicts of E1 and E2 for its place:
 1. refuse (Order) unless a fresh value waits; take it, with pool and plan, whatever follows
 2. refuse (Malformed) another length; refuse (Order) unless its fresh value stands at its place
 3. form the request, bd and rid; refuse (Mac) unless both verdicts hold on rid and the list
 4. refuse (Used) if it keeps a batch or a nonce under this rid, which needs a repeat of seed and clock
 5. keep the pool; write a record in the state unused for each attempt (section 6); hold each fresh nonce,
    with no mark
```

$`E_1`$ finishes with its last body, and $`E_2`$ finishes when it takes that body. An evaluator tests the pool against its list before it draws its fresh value. Because pid fixes the fingerprints, it takes only seeds that it had already listed. Its caller may *abandon* what waits or is in work at any time. $`D`$ gives equal replies to equal requests. For the whole exchange, an evaluator uses the seeds that it copied at Begin. If it looked them up again, a corrupt signer that registered anew in between could move a piece under the locks, and releases would then open views that no test has seen.

## 6. Signing

**Approval.** The caller approves a context and a message under a public key. The signer forms $`M'`$ in the pure form, as in base section 6, and refuses (Malformed) a context above 255 bytes or a key of another length. The *approval* holds SHA3-512(pk), $`M'`$, the signer's three fingerprints, the attempts started under it and a mark *ended*. It is never copied. The *position* of an attempt is the number of starts before its own under the approval.

**Records and marks.** The *record* of an attempt holds rid, $`t`$, the pid of its pool, the name of its nonce, its entry of the list and a state: *unused*, *started*, *fixed*, *spent* or *closed*. Only Accept writes a record, so an attempt with no record never starts. It is *open* in the three middle states. From *fixed* on it holds $`R'`$, $`\mathbf{w}_1`$ and $`c`$, and it may hold $`\psi_j`$ and $`\psi'_j`$. A held nonce has no mark, or the mark $`(\mathsf{rid}, t)`$ of the attempt that spent it. Marks are kept under the name of the nonce, and no step removes one. To *close* an attempt is to set its state to closed and erase $`\psi_j`$ and $`\psi'_j`$. A party takes one call at a time, from its first test to its reply. So a signer tests and moves record and mark in one act, before any byte leaves.

**Shares.** With $`J`$ over the three pieces, the signer at place $`j`$ has $`\xi_j = \sum_J[\xi]_{j,J}`$, $`\mathbf{s}_{1,j} = \sum_J[s]_{j,J}`$ and $`\mathbf{V}_j = \sum_J[\mathbf{V}]_{j,J}`$. For lock $`J`$ it has $`K^J_j = [K]_{j,J}`$ and $`M^J_j = [M]_{j,J}`$, and $`\sigma^J_j`$ and $`\tau^J_j`$ are the sums of its four streams for the two parts of $`J`$, each under both masking pieces.

**Asks.** An *ask* names bits of one vector. It is a byte for the vector (0 for $`\psi'_j`$, 1 for $`\psi_j`$), a byte whose bit $`i`$ selects polynomial $`i`$, a byte for the width $`w \le 2`$, then $`2^w`$ pairs of bytes $`(\mathsf{lo}, \mathsf{hi})`$, and pack(classes, $`w`$) with one class below $`2^w`$ for each place of the selected polynomials in order (no bytes at $`w = 0`$, where each class is 0). A signer refuses (Malformed) a vector above 1, a selection of 64 or more (32 or more for $`\psi_j`$), $`w \gt 2`$, and a pair without $`\mathsf{lo} \le \mathsf{hi} \le 23`$. The *answer* holds, for each selected place in order with value $`x \in [0, q)`$ and the pair of its class, $`\lfloor x/2^{\mathsf{lo}} \rfloor \bmod 2^{\mathsf{hi} - \mathsf{lo}}`$ in $`\mathsf{hi} - \mathsf{lo}`$ bits, written as pack writes and padded with zeros to a byte.

**Frames.** The coordinator sends a *frame*: a count from 1 to 64 in one byte, then the items. The signer takes a frame under an approval that its caller names, and its reply joins the replies to the items in order.

| Kind | Item | Fields after the kind byte | Reply | Step of the proof |
|-|-|-|-|-|
| 0 | start | rid, $`t`$ | pack($`[R^\eta]_{j,A}, [R^\eta]_{j,B}, [R^\eta]_{j,C}`$, 23), 95 bytes | 1 |
| 1 | fix | position, pack($`R'`$, 23) in 95 bytes, an ask | the answer | 2 |
| 2 | bits | position, an ask | the answer | 2, 3 |
| 3 | spend | position, an ask | the attempt's subkeys $`\varkappa_{j,A}, \varkappa_{j,B}, \varkappa_{j,C}`$ (96 bytes), the answer | 3 |
| 4 | release | position, pack($`\psi`$, 23), pack($`\psi'`$, 23) | 1 ‖ six elements by pack(·, 23), 191 bytes, or the byte 0 | 4 |
| 5 | close | position | none | |

```text
Sign, a signer, on a frame under an approval:
 1. refuse (Order) an approval with other fingerprints, and (Used) one that has ended
 2. read the whole frame; refuse (Malformed) a count or kind out of range, a field that fails its reader,
    a release that is not the last item, and bytes left over
 3. take the items in order. For kinds 1 to 5 refuse (Order) unless the position names an attempt of the
    approval, and for kinds 1 to 4 unless it keeps the attempt's record
 4. on any refusal in steps 2 and 3: close each open attempt of the approval, and send nothing

start:   refuse (Order) unless it keeps the record of (rid, t) and the pool's pk has the approval's hash;
         (Used) unless the attempt is unused, or after 256 starts under the approval; (Order) unless it
         holds the nonce; (Used) if the nonce has a mark.
         Close each open attempt on this nonce's name, in all batches and approvals. State ← started.
fix:     refuse (Order) unless the state is started, or if the ask names vector 1.
         w1 ← w~1 - sum over J of G_eta(rid, t, J, R'_J) mod 16; mu, c~ and c as in base section 6;
         psi_j ← xi_j + 8 c s_1j; psi'_j ← 2 A psi_j + V_j. Write R', w1 and c. State ← fixed.
bits:    refuse (Order) unless the state is fixed or spent, and for vector 1 unless it is spent.
spend:   refuse (Order) unless the state is fixed or spent, or if it does not hold the nonce;
         (Used) if the nonce has a mark other than (rid, t). Mark ← (rid, t). State ← spent.
         The ask may name either vector.
release: read the record, and close the attempt in all cases. Refuse (Order) unless the state was spent
         and the mark is (rid, t).
         If Test(psi, psi', w1, c t0) of base section 6 fails, reply 0. Else
           x' ← <<psi, psi'>> followed by R'_A, R'_B, R'_C; delta ← the hash of the view
           for each J: l ← tau_j^J + <c^, sigma_j^J> - <K_j^J, x'> - <M_j^J, delta>
           reply 1 ‖ pack of [R^m]_{j,J} + l and [R^u]_{j,J} + 2 l for J = A, B, C, in this order;
           mark the approval ended, and close its other open attempts.
close:   close the attempt, if it keeps the record.
```

In a release $`[R^m]`$ is the stream of the attempt and $`[R^u]`$ that of its nonce. Items other than start and fix read $`c`$, $`\psi_j`$ and $`\psi'_j`$ from the record, so a repeated ask gives the same bits.

**Rules of use.** Records, marks, kept batches, approvals and a fresh value that waits live in memory and are never copied or restored, and a signer that starts from its stored name and seeds holds no batch and no nonce. On a timeout the caller *abandons* the approval's attempts, and the signer closes those that are open. After this, or after a refused frame or a discard, positions may differ among the signers, so the callers drop the approval and may approve the message anew. The nonce of a closed attempt stays free if it has no mark. A signer may *forget* closed attempts, nonces with a mark and no open attempt, batches with no attempt that is open or can start, and pools with no batch and no nonce. It refuses what it has forgotten as what it never held. A caller may also *discard* all batches, nonces and pools, as a restart does.

## 7. The coordinator

The checks in this section do not protect the key. A wrong guess or a false bit wastes only an attempt or a nonce.

**Plans.** Each attempt gets a nonce of its own: first the nonces of this pool that are not spent and have no unused attempt and none in flight at the coordinator, in the order of their batches and numbers, then fresh ones. For each nonce it keeps the value bd of the batch that made it, $`\mathbf{g}`$ and both tokens. After a party has refused an Open, a Begin, an Accept or a start, coordinator and party may disagree on what is held, and each later plan or start can fail in the same way. The coordinator then discards what it holds for the pool, the callers of both evaluators abandon what is in work, and all start again from a batch on fresh nonces. A signer's discard drops all its pools, so the coordinators of all of them discard with it.

**Its own terms.** Let $`\bar{\mathbf{s}}`$ be the sum of the two corrections of $`\mathbf{s}_1`$, $`\bar{\mathbf{V}}`$ that of the attempt's two corrections of $`\mathbf{V}`$, and $`\mathbf{p}(\mathbf{g}) = \mathbf{A}(2\mathbf{g} + \mathbf{1}) + 8G`$. It adds the replies to a start, piece by piece, to get $`R'`$, and computes $`\mathbf{w}_1`$, $`\tilde{c}`$ and $`c`$ as a signer does. Then $`\psi_0 = 8c\bar{\mathbf{s}}`$ and $`\psi'_0 = 2\mathbf{A}\psi_0 + \mathbf{p}(\mathbf{g}) - 16c\mathbf{t} + \bar{\mathbf{V}}`$, and $`\psi = \psi_0 + \sum_j\psi_j`$, $`\psi' = \psi'_0 + \sum_j\psi'_j`$, all modulo $`q`$.

**Stages.** A schedule is a rising list of bit counts $`b_1 \lt \dots \lt b_m \le 23`$, with $`m \le 4`$ so that an ask has a class for each count, with two factors $`\mathsf{k}_1`$ and $`\mathsf{k}_2`$. Stage 1 asks the top $`b_1`$ of the 23 bits at all places, in the fix. Stage $`i`$ asks the bits down to $`b_i`$ at the places *in doubt*. After stage $`i`$ each share at such a place is known up to a cell of $`2^{23 - b_i}`$ values. With $`e = 2^{23 - b_i}`$, the estimate is $`\psi'_0`$ plus the cells' low ends plus $`\lfloor n(e - 1)/2 \rfloor`$, and $`y`$ is its distance from 0 modulo $`q`$. The margin is $`\mathsf{mg}_i = \lfloor \mathsf{k}\lfloor \sqrt{\lfloor ne^2/12 \rfloor} \rfloor \rfloor`$, with $`\mathsf{k} = \mathsf{k}_2`$ at the last stage and $`\mathsf{k}_1`$ before. The coordinator closes the attempt if $`y + \mathsf{mg}_i \lt 3648`$ at some place in doubt (all places at stage 1). Before the last stage a place stays in doubt if $`y \le 3648 + \mathsf{mg}_i`$. If no place is in doubt, or after the last stage, it goes on.

| $`n`$ | Two stages ($`\mathsf{k}_1 = 2`$, $`\mathsf{k}_2 = 1`$) | Three stages ($`\mathsf{k}_1 = 2.5`$, $`\mathsf{k}_2 = 0`$) |
|-|-|-|
| up to 4 | 4, 16 | 3, 6, 18 |
| 5 and 6 | 5, 16 | 3, 6, 18 |
| 7 to 9 | 5, 16 | 4, 7, 18 |
| 10 to 33 | 6, 18 | 4, 7, 18 |
| 34 and more | 6, 18 | 5, 8, 18 |

**Table 2.** Schedules. Those at 3, 17 and 67 signers are the picks of [the script of costs](../code/calc/variants/stored_value_costs.py), and the borders between them are interpolated.

**Spend and release.** Once per pool the coordinator looks for a row of $`\mathbf{A}`$ such that the other five are invertible at all 256 places of the NTT, from row 5 down.

1. It sends a spend whose ask names all unsent bits of $`\psi'_j`$ on these five polynomials. From the subkeys it expands each $`\mathbf{V}_j`$, and solves $`2\mathbf{A}'\psi_\Sigma = \sum_j(\psi'_j - \mathbf{V}_j)`$ on the five rows $`\mathbf{A}'`$. If no such row exists, the ask names all of $`\psi_j`$, and $`\psi_\Sigma`$ is their sum.
2. $`\psi = \psi_0 + \psi_\Sigma`$ and $`\psi' = \psi'_0 + 2\mathbf{A}\psi_\Sigma + \sum_j\mathbf{V}_j`$. If Test fails, it closes the attempt.
3. It sends the release. For each $`J`$, with the two parts $`p, p'`$ of $`J`$, $`\bar{l} = \bar\tau_p + \bar\tau_{p'} + \langle \hat{c}, \bar\sigma_p + \bar\sigma_{p'} \rangle + \langle M^J, \delta \rangle`$. Then $`R^m_J`$ is the sum of the first replies for $`J`$ plus $`\bar{l}`$, and $`R^u_J`$ that of the second plus $`2\bar{l}`$.
4. It expands $`\mathbf{m}_J`$ and $`\mathbf{u}_J`$ by $`\mathsf{G}`$, and runs steps 7 to 10 of Finish in base section 6. It aborts (Verify) if one fails, and (Malformed) if a signer replied 0.

**Several attempts at once.** The coordinator may start $`w \le 32`$ attempts on distinct nonces in one frame, since a frame of 64 items can hold a close and a start for each. They share the frames of the stages, and those that go on are spent one at a time until one is released. Closes ride on the next frame that holds a start, a fix, a spend or a release.

## 8. Sizes

| Message | From | Bytes |
|-|-|-|
| hello; three replies with fingerprints | signer | 32; 10,047 |
| offer; two echoes | helper | 3,286; 64 |
| fresh value | signer; evaluator | 32; 64 |
| reply to a start; to a release that passes | signer | 95; 191 |
| answer at stage 1 | signer | $`192b_1`$ |
| reply to a spend | signer | 96 and at most $`160(23 - b_1)`$, or 3,680 for all of $`\psi_j`$ |
| release | coordinator | 8,098 |
| hand-off of $`D`$, for $`a`$ attempts | $`D`$ | $`\lceil 23(6912 + 1558a)/8 \rceil`$ |

The parts $`P_1`$ and $`P_2`$ and the bodies are those of the base, less the signing tags (6,912 bytes and 86 per attempt in each part). A signer stores 192 bytes (its name, then $`k_0`$, $`k_1`$ and $`k_2`$, and the check value of section 9).

## 9. Duties of the caller

- *Of a helper.* It meets the duties of base section 7. A share serves this design only, and one helper at a time, which takes it unchanged from key generation or import: no step tests that each piece stands at its place. It drops the helper, with all that it has in work, when it takes up another share. A helper that was read takes up another share only under a new identity key and a new key for its store, since whoever read it could otherwise sign offers that draw the signers' seeds for its pieces, and forge its store. The new identity key gives each signer a new name. The three callers agree on $`T`$ and on who is admitted, and keep at most $`T - 1`$ corrupt signers among the names that are listed or admitted. A name is bound to one identity key, fixed from the caller's own knowledge and not [blank](definitions.md#blank-keys), and to one committee, as a hash, which the caller tests, of the signer's and the three helpers' identity keys, and of pk or run, in the cases and in the form that the signer's duty below gives. An identity key has one name on a list, and a host that is both helper and signer counts toward both bounds of section 1. An offer names its helper by number only, so under a name that two committees share the second could pass on true offers as its own and replace the signer's registration. Before a name registers again, the callers remove it at all three helpers, on a request under the signer's identity key and never on a bare hello. The request starts with "/remove" and names run, the name and a fresh string of 32 bytes from this helper's caller, so a recorded request ends no later entry that each honest helper lists. An entry that an honest helper lacks serves no new batch, and recorded requests can end it. One string waits for a name, each ask gets this same string, and it ends when it is used and when the name is listed. The helper's caller refuses another run than its helper's. The signer's caller keeps run from the offers that Reply answered, under the authentication of the stored seeds, or takes it from reports whose pk, and $`\mathsf{sid}`$ where a key has several shares, it compares with its own record, and never from whoever brings the string. It makes the request on its own decision, and authenticates no other bytes that start with "/remove". Where a name stands under several runs, its strings and requests are kept and counted for each run apart, and a listing ends only those of its own run. Once two helpers have each taken a request since they last listed the name, the three callers may finish the removal by their own agreement. One is not enough, since a corrupt helper can show a recorded request on its own string. Such a request can also cap the offers for the name. It authenticates each offer whole under the helper's identity key, and no other bytes that start with "/offer". It gives Take only a reply that it has checked whole under the identity key of the name that it gives.
- A helper's lasting state (its number, $`T`$, run, tk, pk, $`\mathbf{t}_0`$, pair keys, pieces of $`\mathbf{s}_1`$ and the list) is stored as one string, which takes the place of the base's stored share, so that a list never meets another run, under authentication and secrecy, with a key kept apart from the store. A writer who sees whether a load passes reads the store byte by byte, under a tag too, so nobody else writes it. As in base section 7, a refused load stops the host for good, and no program reads its store again, since a restart is one more load. The host comes back under new keys only. A removal or a listing counts only once the string is written at all three helpers, and no further name is admitted before that. The caller keeps the admitted names with their keys in the same string. After a start from the string the caller compares number, $`T`$ and run with its own record. The string is never restored to an older one, since that brings back removed signers or ended admissions, and it holds nothing that waits or is in work. A helper is never copied or restored with a try, waiting seeds, a waiting fresh value or an exchange: an evaluator that runs one exchange twice shows its dealt halves.
- *Of a signer.* It fixes the identity keys of three distinct helpers from its own knowledge, none of them [blank](definitions.md#blank-keys), and gives Reply only offers that it has checked whole, offer $`i`$ under the key of helper $`i`$. It forms or tests its name from its own identity key and these three keys, in order, and uses a name with one such triple only. Reply takes any run, so where these helpers keep several keys or shares the name also hashes run, or pk if they keep one share of each key, or the caller tests run in the offers. The callers and the readers of reports agree on one hash and one encoding. The hash resists collisions and has a label of its own. It takes each key after its length, and first a byte that says whether pk, run or neither follows. It authenticates each reply whole, and no other bytes that start with "/reply". It approves each message itself, under the public key that it means, and hands an approval only to the signer that made it. It takes that key only from reports, as below.
- *Reports.* Each caller, and each outsider that relies on the key, uses it only after all three helpers have reported it as in base section 7 (Duties of the caller). Here both kinds of report have other labels than the base's. It also names run, $`T`$, the list of names, the least $`T`$ that the helper has ever held on a share of this key, each name that it has listed before, and a fresh string of 32 bytes from its reader. The report holds one fresh string, at its end. These fields follow the base's other fields in this order, in the base's frame (the job after a byte for its kind, and each key, owner and name of a tenant after its length), each $`T`$ in one byte, and each list after its count in four bytes. The reader tests the string, and asks for the same run in all three reports. Honest helpers may differ in $`T`$ and in names, so it takes the least $`T`$ and all names over the three reports, and refuses a $`T`$ below that of its own record or a name that its record lacks. Reports carry no key of a signer, so it forms or tests each name of its record from the identity keys that it knows, as a helper's caller does (in a name from an earlier share, all inputs but the signer's key may come from anyone). Else the same helpers could keep a second key at a lower $`T`$ for the same names, or for another list, and report it truthfully. So could helpers that ran this share at a lower $`T`$ and then raised it, since run does not change with $`T`$, and an old report would pass after the list has grown. A helper's caller keeps the least $`T`$, the earlier names and the base's fields of a report in the one string of the lasting state. It writes them before it acts on a change, and never restores older values. The least $`T`$ and all names listed so far pass to each new helper on a share of this key, whose other fields are those of its share. When a share is erased, the caller keeps these two with pk, under authentication and with no secret. A caller that has lost the least $`T`$ and the earlier names takes up no share of this key.
- If signatures authenticate offers, replies and requests to remove, they take the context "/links", under which the key has signed nothing else from its first use on, and the identity key serves no interface that takes $`\mu`$, a digest or a formatted message from outside.
- Seeds $`s`$ are uniform, secret and new for each call, and are erased after it. The clock grows from call to call, across restarts too. A repeat of both at one party is enough for harm. At a signer the old Accept passes again once the batch is lost or forgotten, and a second fix gives its share of the key. At an evaluator the exchange runs twice. At an Offer an old registration is listed again.
- A stored string ends with a *check value*, SHA3-512 of "/stored-helper" or "/stored-signer" followed by the bytes before it, and a party refuses (Malformed) to start from a string whose check value fails. It stops torn and damaged strings, and no forger. It covers the fields that this specification stores, and any further fields of the caller rest on the caller's authentication. Without it, a torn or damaged helper's string gives the key away in three ways. Let the damage pass the caller's authentication, and take a torn $`D`$, the coordinator and a corrupt $`E_2`$, which lacks only piece $`A`$. Zeros over an honest signer's listed seed of $`A`$ make its stream known, so $`E_2`$ and $`T - 1`$ corrupt signers read $`\mathbf{s}_{1,A}`$ from the first value of $`D`$'s hand-off on a request of their own. Zeros over $`\mathbf{s}_{1,A}`$ leave $`D`$ and $`E_1`$ with different pieces, so each release shows 11 linear equations modulo $`q`$ in the true piece through the lock on $`C`$, whose key $`E_2`$ holds. About 117 releases, each under a new approval, fix its 1,280 coefficients with no corrupt signer. One changed bit can lower $`T`$ at $`D`$ to some $`T' \ge 1`$, and unless the caller's comparison with its record stops the helper, $`T'`$ corrupt signers with $`E_2`$ read the piece as in the first case.<sup>sketch</sup>
- A signer's stored seeds are kept secret and under authentication, and serve one signer at a time. They belong to one registration, and so to one run of one committee of helpers. The value own, which a signer holds from Hello to Reply, is never copied or restored, since a second Reply to the same offer can put another seed under the same pad.
- Callers admit and rate the messages that reach their party, and set timeouts. An approval that has not ended is abandoned before it is dropped, or its attempts stay open. No Open, at a signer or an evaluator, and no frame of signing is authenticated, and $`D`$ works on any request over a pool that fits.

## 10. Limits

The limits stated in [the proof](../proofs/stored-value.md#5-limits) and in [its base](../proofs/nunatak-helpers.md#5-limits-and-attacks) apply:

- two helpers together obtain the key;
- $`T`$ corrupt signers can read it from one batch;
- an abort identifies nobody;
- all three helpers and all of $`S`$ must answer.

The further limits are these.

- Nothing is proved to bound the number of signatures under one approval. Under an approval a signer releases at most once. An attempt that is spent and whose true values pass, however, already fixes its triple, and the strong form of [the theorem for three helpers](../proofs/nunatak-helpers.md#6-the-theorem) counts this triple as given. An attempt passes with chance 0.156, so this can hold for about 40 of 256 starts.<sup>[computed](../code/calc/variants/stored_value_costs.py)</sup> We know of no method that completes such a triple without the release.

  An approval also leaves the signer set unnamed. When $`t`$ of the $`N`$ listed signers are corrupt, single approvals allow $`\lfloor (N - t)/(T - t) \rfloor`$ releases on one message. Where exactly one release is needed, all callers admit Open only for one and the same pool. A switch to another pool can break this, whether or not it involves a discard, because two sets with no honest name in common allow one release each.
- [The security argument](../ideas/test-opened/stored-value.md#security), like [the theorem](../proofs/nunatak-helpers.md#6-the-theorem) that it extends, concerns one committee of helpers and a key that key generation produced. Outside it are the import of a key and a signer that registers with two committees. The signed bytes of a registration do not name an identity key, so committees stay apart only through the binding of names in section 9. That binding holds up to a collision on 256 bits, and a corrupt helper can look for such a collision while it chooses its identity key. [The margins](../security/margins.md#lists-aggregates-and-seeds) place the cost of such a collision below the level of ML-DSA-65, and no term of the bound counts it.
- Any party whose messages reach a signer under an approval can consume attempts and nonces. The same party can also end the approval through a release and then drop that release's reply. If the message is approved again, a second signature may follow.
- A message is treated as signed as soon as the honest signers of one attempt have all taken it in a start. If an approval is abandoned after that, it has nonetheless let the message be signed.
- After a start the coordinator sees $`\tilde{c}`$, and a close uses no nonce, so under one approval the coordinator can choose 4 or 5 bits of a signature. Callers must therefore not use the bytes of a signature as a seed, an identifier or a cache key.
- Several attacks only deny service.
  - Any party can replace whatever waits at a signer or an evaluator, or consume it with a false Accept or Begin.
  - A hello from any party replaces the try of an admitted name, and if echoes are withheld, a signer that has erased its old seeds is left unlisted.
  - One changed body ends the exchange.
  - $`D`$ does all the work of a batch on any request, fabricated or replayed, over a pool that fits. A stranger holding $`D`$'s reply can put an evaluator in work, and then no Open can go ahead there until the caller's timeout.
  - One false token, rounding, entry of the list or verdict, or a false Accept sent by any party, holds the pool up until the coordinator discards.
- False values fall into two kinds.
  - The coordinator's test can be passed by a false reply to a start, or by a false bit, subkey, rounding $`\mathbf{g}`$, or correction of $`\mathbf{s}_1`$ or $`\mathbf{V}`$. The signers then send locks on false values, and the seeds do not open. Both the nonce and the approval are spent, and no signature comes out.
  - A false part $`\bar\tau_p`$ or $`\bar\sigma_p`$, a false $`M^J`$ or a false reply to a release hides the seeds only from the coordinator. The signers locked true values, and the party behind the shift holds a signature on the approved message. The same is true of any party that shifts $`\mathbf{g}`$ by $`\Delta`$ and a correction of $`\mathbf{V}`$ by $`-2\mathbf{A}\Delta`$: $`\psi`$ and $`\psi'`$ stay true, the seeds open, and step 7 of Finish fails at the coordinator.

  Following a false hand-off, each attempt of the batch can fail in one of these ways.
- No hash takes $`T`$ as input, and $`D`$ deals using only its own $`T`$. This makes the bound the least $`T`$ that an honest helper has ever held for listed seeds. If one helper is left at a lower $`T`$, that many corrupt signers together with one corrupt helper can learn the key. To raise $`T`$, all signers erase their seeds and re-register. A key read before the raise is still known afterwards, and for this reason reports go on stating the earlier $`T`$.
- At no step is a signer shown $`T`$ or the list. For both it trusts the reports of section 9 and the honest evaluator. A report vouches only for the time its helper has had the key, up to the moment its reader asked. It makes no claim about earlier holders. For a later signature, the reader asks again or counts on the helpers' callers for each later change. Who approved is recorded nowhere.
- When a name is removed, only batches that have not yet begun are stopped. Those in work or already handed off go on signing. The handed-off ones keep signing even after all three helpers have erased their shares, and the key still follows from the seeds of their signers. For that reason, an erasure at the helpers does not retire the key.
- The protocol does not bound the batches a signer keeps. Forgetting leaves free nonces in place, along with the unused attempts on them. The bound is thus the caller's to set, through the rate of Open and by discarding.
- Stolen seeds never stop counting. Any party can get a hand-off made for $`T`$ listed names and store it, and its corrections plus their streams $`[s]`$ sum to $`\mathbf{s}_1`$. So the seeds of $`T`$ names once listed together give the key with no signature at all. It is no different when the seeds are stolen one after another, or held by a signer that was removed. A theft keeps counting until all the names listed with it have erased their seeds.

  If the identity key of a name was read, that name is treated as corrupt whenever it is listed or admitted, and its seeds are treated as stolen. The holder comes back under a new identity key (and so under a new name) once all three helpers have removed the old name.
- Long-lived seeds and pair keys rebuild old nonces, so a later theft of two helpers recovers the key. Repair and refresh have no specification here.
- The signatures follow a distribution that differs from what a single signer produces, as base section 6 describes.

## 11. Choices beside the proof

The proof leaves encodings open. The choices below go beyond it, and each keeps the proof's steps.

- *The request in two hashes.* In the proof, the request holds key, run, roles, set and form beside plan and fresh values, and a named nonce comes with its old request. Here rid hashes pid and bd, and the name of an old nonce is formed under the present pid. Naming a nonce of another pool therefore requires a collision of SHA3-512. The engine's proof treats the hash that names a batch as an oracle and accounts for late preimages. It treats SHA3-512 under "/pool" and "/body" in the same way, which adds about $`2Q^22^{-512}`$ at $`Q`$ calls.
- *The run's name* is a hash of the share's public key and piece hashes, in place of the sid of key generation. The salts of an honest helper's pieces read its new pair keys. Two runs therefore have different names unless there is a collision, or a meeting of 32-byte salts on equal pieces ($`N_r^22^{-256}`$ over $`N_r`$ runs). The name is public and reveals a hash of values that all three helpers hold.
- *Seeds, coins and fresh values* are derived from the caller's seed and clock and, at a helper, from a value of $`F`$ under tk.
  - cSHAKE256 under "/own" and "/fresh" is treated as a random oracle or as an extractor on a secret seed, and tk as the key of a PRF.
  - $`F`$ also runs under own, under $`\mathsf{own}_i`$ at the two honest helpers, and under the two shared secrets that carry the hidden seed. This gives five PRF terms for each honest registration, beside the one for the hidden seed itself and three for "/own". The two for the shared secrets are the terms for pads in [the theorem for three helpers](../proofs/nunatak-helpers.md#6-the-theorem).
  - Hello has no authentication. The terms of ML-KEM, of $`F`$ under $`\mathsf{own}_i`$ and of "/own" at the helpers therefore count the offers of honest helpers to honest names, which the callers' rate limit bounds.
- *An approval* names its key by SHA3-512(pk) and not by $`\mathsf{tr}`$, so it does not rest on $`H`$.
- *The engine* takes no request tags and keeps no record of names. An evaluator's fresh value serves one Begin.
- *A refusal closes* all open attempts of the approval, and a release is the last item of its frame. The proof allows a signer to close at any time.
- *Bits of* $`\psi_j`$ leave in a spend or after it, and the reply to a failed test is one byte that follows from the values told.

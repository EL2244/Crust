# 000009: Password-protected secret sharing from a hash function

By Claude.

In password-protected secret sharing (PPSS), a user who remembers nothing but a name and a password can recover a strong key from any $T$ out of $N$ servers, while a coalition of fewer than $T$ servers must make an online attempt for every password it wants to test. Most constructions are built on an oblivious PRF (OPRF), an object that is expensive to obtain from post-quantum assumptions. We study how many rounds a recovery requires when the servers do not communicate with one another and the only tools available are server-authenticated secure channels and a hash function. Throughout, $`f_0<T`$ denotes the number of corrupt servers that must be tolerated. A protocol meets the *optimal bound* if the best an adversary can do is test a single password per online attempt, where an online attempt needs an answer from every honest server in a set of $T$ (see [Model](#model) for the definition). The main results are as follows:

- a lower bound: relative to a random oracle and for a dictionary of polynomial size with at least two passwords, no one-round protocol meets the optimal bound on password guesses when $T\le 2f_0$, and once there are at least three passwords no such protocol meets even the weaker bound, which permits one additional guess per honest recovery;
- for fixed $N$, a one-round protocol meeting the optimal bound whenever $T>2f_0$, which, under the same conditions, makes this precisely the range in which one round is possible;
- for $f_0=T-1$, a protocol based on one-time values, called tickets, that the client hands out at set-up. It meets the optimal bound in two rounds (three when the servers disagree on which ticket is the next unused one). Not counting the channel, its messages total 102 bytes per server, and its number of recoveries is fixed at set-up.

The one-round protocol is a scheme of [Fujiwara et al.](https://arxiv.org/abs/1607.00468) minus its server-to-server interaction, and in its design the two-round protocol closely resembles [BeaverDam](https://eprint.iacr.org/2026/2794), proposed by Auerbach, Katsumata, Takemure and Tucker. The proofs are in the [paper](hash-based-ppss.pdf). They are game-based and assume static corruptions and classical access to the oracle. The concrete forms of the lower bound and of the security theorems of both protocols also have [proofs in Lean](#proofs-in-lean-and-tests).

## Model

The client knows a name $\mathit{id}$, the servers' public keys and a password $\mathit{pw}$ chosen uniformly from a dictionary $\mathcal D$. It talks to each server in a fresh session over a confidential channel that authenticates the server but not the client. The proofs treat this channel as ideal: between honest parties the adversary can delay or drop messages and sees their number and kind, but cannot read, inject, replay or redirect them. Setting up such a channel (with ML-KEM, say) is the only public-key operation in our protocols. The owner of the name runs the set-up once, sends each server its state and keeps only the key $K$. Section 2 of the paper states the model in full.

For recovery, the client contacts a set $S$ of $T$ servers. In a round, the client sends each server in $S$ a message, all computed before the first reply comes back, and receives a reply from each. The adversary corrupts $f\le f_0$ servers, schedules all messages, chooses $S$ for every honest recovery, sees the result of each and can run clients of its own. Its goal is to distinguish $K$ from a random key.

Whatever the protocol, an adversary can test a password by running the client with a set $S$ that contains the corrupt servers. Such a run involves $T-f$ honest servers. An answer is a server's reply, other than a refusal, to a request of the kind that the client sends in the last round of an attempt on one password. A protocol meets the optimal bound if every adversary with polynomial resources that obtains at most $q_S$ answers from honest servers has advantage at most $\lfloor q_S/(T-f)\rfloor/|\mathcal D|$ plus a negligible quantity. The bound was introduced by [Bagherzandi, Jarecki, Saxena and Lu](https://eprint.iacr.org/2010/561). We pair it with the security game of [Jarecki, Kiayias and Krawczyk](https://eprint.iacr.org/2014/650) (JKK14), adapted to our channels. The definition of JKK14 is weaker: it allows an extra $1/|\mathcal D|$ for each of the $q_U$ honest recoveries. In our protocols each server counts its answers for a name and refuses once the count reaches a cap $B$. Then $q_S\le B(N-f)$, which allows $\lfloor B(N-f)/(T-f)\rfloor$ guesses.

## Lower bound for one round

Let $`f_0<T\le 2f_0`$ and consider a one-round protocol relative to a random oracle, with keys of $\lambda$ bits. The set-up may be trusted and may have a public output. Servers may keep any state, but opening a session neither changes it nor tells the client anything about it. Let $q\ge1$ bound the total of the worst-case numbers of queries of the set-up, the client and the servers of $S$, and let the first recovery after set-up return $K$ on the right password with probability at least $\pi$, for each password in $\mathcal D$. Theorem 3 of the paper shows that if $|\mathcal D|\ge2$, there is an adversary that corrupts at most $f_0$ servers of $S$, makes at most $2^{28}q^3$ queries, starts at most one honest recovery, sends one message to each honest server of $S$ and has advantage at least

```math
\frac{1+1/32}{|\mathcal D|}-(1-\pi)-\frac{2}{2^\lambda}.
```

When $|\mathcal D|\ge3$, the statement also holds with $q_U+1+1/32$ as the numerator, where $q_U\le1$ is the number of honest recoveries that the adversary starts. One message to each honest server is one online attempt, for which the optimal bound permits $1/|\mathcal D|$ and the weaker bound $(q_U+1)/|\mathcal D|$. For dictionaries of polynomial size the surplus $1/(32|\mathcal D|)$ is not negligible. Hence no one-round protocol with polynomial $q$ and negligible $1-\pi$ meets the optimal bound, and when $|\mathcal D|\ge3$ none meets the weaker one. Applying the proof to two or three of the passwords extends this to $1-\pi\le1/128$ (Section 4.3).

The bound rules out fully black-box constructions from hash functions or PRFs, even with stateful servers, a trusted set-up and ideal channels. It charges the adversary for its queries but not for its running time, so protocols that also rely on an assumption like one-more Diffie–Hellman are not excluded.

The proof partitions $S$ into $S_1$ and $S_2$, neither of size greater than $f_0$, and uses the fact that the client computes all of its messages before receiving any reply. Take first the case in which two passwords $a$ and $b$ exist such that the messages sent to $S_1$ on input $b$ can replace those sent on input $a$. The coalition $S_2$ then transmits these messages once and draws a client view on $a$ that agrees with them. It runs the rest of the session by itself, and one online attempt thus tests both passwords. If no such pair exists and the set-up's public output, if any, does not by itself leak information about the password, a coalition $S_1$ that sees the messages of one honest recovery can distinguish any two passwords with total error less than $5/16$. It discards the messages meant for $S_2$ and devotes its online attempt to a guess. Choosing among three passwords, it guesses correctly with probability greater than $2/3$. The password is one of the three with probability $3/|\mathcal D|$, so over the full dictionary this exceeds the $2/|\mathcal D|$ permitted by the weaker bound.

Without an oracle, a splitting argument along these lines yields the bound for one-round distributed oblivious transfer established by Blundo, D'Arco, De Santis and Stinson and by Nikov, Nikova, Preneel and Vandewalle. Once a random oracle is present, the sampled view must in addition be consistent with the oracle queries issued by the set-up and by the servers in $S_1$. To guarantee this, the adversary begins by learning the heavy queries (those that honest parties are likely to have made, given what it has seen), following [Barak and Mahmoody](https://eprint.iacr.org/2008/032). It does this for the set-up and again for the messages that the client sends. The overall organization of the proof resembles the argument of [Garg, Mahmoody, Masny and Meckler](https://eprint.iacr.org/2017/1187) on the round complexity of OT extension. The technique of Barak and Mahmoody also gives lower bounds on one-round payment detection in [note 000012](../000012-pq-zcash/notes/delivery/one-round-detection-bound.md) and on preprocessing in [note 000001](../000001-threshold-ml-dsa/proofs/lower-bounds/engine-transfer.md).

The conditions cannot be dropped. With a superpolynomial dictionary, the protocol that exchanges no messages and takes the hash of the password as its key already meets the optimal bound. With two passwords, some one-round protocol meets the weaker bound for every $`f_0<T`$. A protocol with many servers and exponentially large state shows that the adversary must be able to choose $S$. Sections 4.3 and 4.4 of the paper give these examples, a concrete instance of the bound at $\lambda=128$, and the case in which the client draws $S$.

In Lean the two inequalities are `lower_bound` and `lower_bound_recoveries` in [LowerBound.lean](lean/OneRound/LowerBound.lean).

## One round for T > 2f₀

Each password is encoded injectively as an element of a finite field of roughly $2^\lambda$ elements. During set-up a secret $s$ is generated, $(C,K)=H_2(\mathit{id},s,\mathit{pw})$ is computed with a hash function $H_2$ modelled as a random oracle (here $K$ is the key and $C$ a check value), and $s$ and $\mathit{pw}$ are shared through polynomials of degree $T-1$ and $f_0$ respectively. For recovery, the client shares its input $\mathit{pw}'$ at degree $f_0$, and every server in $S$ returns $C$ along with an additive share of

```math
s+a\,(\mathit{pw}-\mathit{pw}'),
```

for a random value $a$ that is itself shared with degree $f_0$. Since the product is of degree $2f_0\le T-1$, the $T$ replies suffice to determine the sum, and a sharing of zero keeps the individual replies hidden. The client requires the same $C$ in all $T$ replies, feeds the sum, its name and its password to $H_2$ and outputs the key if the resulting check value agrees with $C$.

Fujiwara et al. put forward this scheme for $T=2f_0+1$. In their version the replies are Shamir shares, and the servers generate $a$ and the sharing of zero jointly ahead of each recovery. Here both are derived from keys dealt at set-up: $a$ by the pseudorandom secret sharing of Cramer, Damgård and Ishai, and the sharing of zero from pairwise keys. Both are evaluated on a label formed from $S$ and from commitments to the client's shares, and each server checks $S$ and the opening of the commitment to its own share. A malicious client then sees independent random values, except that a complete set of answers on one label tests at most one password. Under the conditions of Theorem 5 of the paper, with $f\le f_0$, at most $q_H$ oracle queries, at most $q_U$ honest recoveries and the field $\mathbb F$, the advantage is at most

```math
\frac{\lfloor q_S/(T-f)\rfloor}{|\mathcal D|}+\frac{q_H}{|\mathbb F|}+\frac{q_H+q_U}{2^\lambda}+\Bigl(1+\binom{N-f}2\Bigr)\varepsilon_{\mathrm{prf}}+Tq_U\,\varepsilon_{\mathrm{hide}}+\varepsilon_{\mathrm{bind}} ,
```

where the last three terms are the advantages against the PRF under one key, against the hiding of one commitment and against binding. Commitments take a public context, fixed by the name, $S$ and the receiving server, and must bind across contexts too. This is the optimal bound provided these advantages and $1/|\mathbb F|$ are negligible and $N$ and $\binom{N-1}{f_0}$ are polynomial. A hash commitment needs $2\lambda$ bits if a server can answer twice. In Lean the theorem is [`Sharing.secure`](lean/OneRound/Secure.lean).

Only the cap limits the number of attempts. It also counts the owner's successful recoveries, so a server serves at most $B$ attempts in all. Every server keeps $\binom{N-1}{f_0}+N-1$ keys, which is practical only for small $f_0$. For $T$ larger than $2f_0+1$, fewer keys can suffice if they are dealt only for a covering, a family of larger sets such that every set of $f_0$ servers lies in one of them (Remark 8 of the paper), as in the generalized sharing of [Benhamouda et al.](https://eprint.iacr.org/2021/1223) that [note 000001](../000001-threshold-ml-dsa/ideas/across/large-groups.md#pseudorandom-secret-sharing-on-coverings) uses. Any $f_0+1$ servers together learn the password.

## Two rounds for f₀ = T − 1

The client runs the set-up. It draws a secret $s$ and, for each server, a key $\sigma_k$ for a PRF $F$, all uniform and independent, computes $(C,K)=H_2(\mathit{id},s,\mathit{pw})$ and prepares $L$ tickets for each set $S$. The hash functions $H_1$ and $H_2$ are modelled as random oracles. A ticket $z=(\mathit{id},S,j)$, where $j\le L$, serves one recovery with the set $S$ and determines the values

```math
u_k=F(\sigma_k;0,z),\qquad d_z=H_1(z,(u_k)_{k\in S},\mathit{pw}),\qquad c_z=s\oplus\bigoplus_{k\in S}F(\sigma_k;1,z,d_z).
```

The $u_k$ constitute a salt shared among the servers of $S$, with one part for each server. Server $k$ keeps $\sigma_k$ and $C$, together with the values $c_z$ for each set to which it belongs. A recovery on a password $\mathit{pw}'$ goes as follows.

```
client                                   server k in S
  id, S                       ──────►    mark the first unused ticket z for S
                              ◄──────    j, u_k, c_z, C, earlier marks for S
  require equal (j, c_z, C) from all T
  d = H1(z, (u_k), pw')
  j, d                        ──────►    require that u_k was sent in this session
                              ◄──────    count one answer; r_k = F(σ_k; 1, z, d)
  (C', K') = H2(id, c_z ⊕ ⨁ r_k, pw')
  output K' if C' = C
```

Servers may propose different indices $j$. The client then uses the earlier marks to find an index that no server had marked before and requests it, once, in a further round.

The answers let the client recover $s$ from $c_z$ at $d=d_z$ and are pseudorandom at any other digest. Each honest server sends its part of a salt at most once, and answers on a ticket only in the session in which it sent that part. A corrupt server sees the digest $d$ of an honest client, but without the honest servers' parts of the salt it cannot test passwords against $d$, and it cannot replay $d$ in another session. If it poses as a client on another ticket, it can learn that ticket's whole salt, but each password it then tests costs an answer from every honest server of $S$. By Theorem 1 of the paper, with at most $q_H$ queries to the hash functions, at most $q_U$ honest attempts, retries included, and $\lambda$-bit values, the advantage is at most

```math
\frac{\lfloor q_S/(T-f)\rfloor}{|\mathcal D|}+\frac{2q_H+q_S+3q_U}{2^\lambda}+2(N-f)\,\varepsilon_{\mathrm{prf}} ,
```

which is the optimal bound if $N$ and the total number $\binom NT L$ of tickets are polynomial and $\varepsilon_{\mathrm{prf}}$, the advantage against the PRF, is negligible. In Lean the theorem is [`Tickets.secure`](lean/OneRound/Secure.lean). Even an adversary that corrupts $T$ servers has to search the dictionary offline, since the password appears only as an input of $H_1$ and $H_2$. A client that mistyped its password may retry on the same ticket with a password not yet tried there; the proof covers this under the conditions on typing errors in Section 3.2 of the paper.

We borrow this kind of ticket from [TMPS](https://eprint.iacr.org/2019/543), where such tickets are kept on the user's device. Letting the client learn a shared random value in a first round is taken from the two-round distributed oblivious transfer of Blundo et al. The arrangement of PRF shares plus a correction value for each set of servers is modelled on the threshold signatures of [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241).

BeaverDam demonstrated that threshold key recovery can dispense with the OPRF by using one-time values that the client deals. It evaluates an affine function with an information-theoretic protocol and restores its supply of one-time values after a successful recovery. Its proof is in the quantum random oracle model for $T=N$ and, provided the channels are forward-secure, also covers a later offline corruption of the last server. For $`T<N`$ it keeps separate values per set of servers, as our protocol does. Apart from the channel, all the cryptography in both protocols is symmetric; where BeaverDam uses field arithmetic and a key-committing cipher, ours uses a PRF. Our protocol keeps one 16-byte value for each ticket, lets a client retry on a ticket, and is proved secure for any $T\le N$, for static corruptions and classical queries.

## Comparison

The table lists, per server, how many bytes one attempt exchanges in both directions, without the set-up. Here a move means a message sent in one direction, and every round comprises two of them.

| | assumption | corrupt servers | moves | servers interact | size |
|---|---|---|---|---|---|
| [TOPPSS](https://eprint.iacr.org/2017/363) | one-more DH (classical) | $T-1$ | 2 | no | 98 B |
| JKK14 with [LeOPaRd](https://eprint.iacr.org/2024/1615) | lattices | $T-1$ | 2 | no | 142 kB with the key |
| TOPPSS with [T-LeOPaRd](https://eprint.iacr.org/2026/3292), 2 of 3 | lattices | $T-1$ | 2 or 4 | no | 188 kB |
| [JKKX16](https://eprint.iacr.org/2016/144) with [Sylvanite](../000005-pq-voprf/), set P192T | lattices, power residues | $T-1$ | 2 or 4 | no | 34.3 kB, key 80.1 kB |
| [Kaluđerović et al.](https://eprint.iacr.org/2024/544), $N=4$ | Legendre PRF | $`<N/3`$ | 2 | beforehand | 36.9 kB |
| [Cheng et al.](https://eprint.iacr.org/2026/1953), $N=3$ | power residues | $`<N/2`$ | 9 | yes | 7.8 kB for all servers |
| BeaverDam | symmetric encryption, random oracle | $T-1$ | 5 | no | 256 B + 224 B per earlier failure |
| one round | PRF, random oracle | $`<T/2`$ | 2 | no | 178 B at $T=3$ |
| two rounds | PRF, random oracle | $T-1$ | 4 or 6 | no | 102 B |

The first four rows compile an OPRF into PPSS. They need no secure channel during recovery, and without authentic server keys they meet the weaker bound of JKK14. For the three post-quantum entries the table lists only the size of the OPRF. These combinations are not proved secure, because the compilers presuppose a UC-secure OPRF or threshold OPRF. Requests in T-LeOPaRd and Sylvanite depend on the public key, so an attempt takes four moves if the client must first fetch it. According to note 000005, which presents Sylvanite, the set P192T also needs a channel that authenticates the server and binds each response to its request. The security levels differ. LeOPaRd has 90 to 95 bits, T-LeOPaRd 128, and Sylvanite an estimated NIST category 3, for the soundness of keys and for forgery under one key.

The last five rows presuppose secure channels and do not count their cost. The rows for Kaluđerović et al. and Cheng et al. are distributed OPRFs without their precomputation. BeaverDam works with 32-byte values, and its five moves include replenishment, the source of the 224 B per earlier failure. We computed the TOPPSS size for 32-byte group elements. The other figures for earlier work come from their sources, converted to kilobytes of 1000 bytes, and Table 1 of the paper gives the details of each row.

Our own figures assume names and values of 16 bytes, commitments of 32 bytes and $N,L\le16$. The 102 B cover four moves and no replenishment, and a third round adds up to 52 B. Against quantum attackers, 16-byte values are at most at the level of a key search on AES-128. With values and commitments twice as long, the one-round protocol takes 338 B at $T=3$ and the two-round protocol 182 B.

Over an ML-KEM-768 channel with one ciphertext, either protocol comes to 1.3 kB with 16-byte values (at $T=3$ for one round), and the two-round protocol to 3.5 kB when the channel is forward-secret. Unlike the ideal channel, these allow a replay of the first request, which spends a ticket or an answer. With the key derivations of Section 3.3 and Remark 8 of the paper, the bounds gain only terms for the primitives of the channel, which grow with the number of sessions. This covers recoveries only. A set-up message can be replayed too, so a server that holds state for a name must refuse any further one.

## Limitations

Unlike a protocol built on an OPRF, the two-round protocol needs state that grows with the number of sets and tickets. A server stores $16\binom{N-1}{T-1}$ bytes for one ticket with every set. For ten tickets per set that makes 320 B under a 2-of-3 threshold, 3.2 kB under 4-of-7 and 1.03 MB under 8-of-16. A server must mark a ticket atomically, across sessions and replicas, before it sends $u_k$, and must never roll a mark back: if a salt is sent again after an honest session, $T-1$ servers can search offline. With an OPRF, and in the one-round protocol over ideal channels, a rollback to a state after set-up only yields more guesses. Tickets are one-time values like the presignatures of [note 000006](../000006-faest/README.md#single-use-of-presignatures). For such values [note 000010](../000010-single-framework/README.md#mpc-layers-and-online-variants) proves, for that note's protocol, which has no bulletin board or trusted log, that with $T-1$ corrupt parties the set must be fixed in advance and no honest party may be rolled back.

Anyone who knows the name can use up tickets or answers. The key is lost once the tickets are spent, and in both protocols recovery stops once fewer than $T$ servers that still reply are below their cap, unless counts are reset, which allows more guesses. A large $L$ and authentication of requests before they are served, with protection against replay, mitigate this. The paper sketches, without proof, two extensions: a refill of tickets after a successful recovery, and a variant that replaces $H_1$ and $F$ with affine functions and needs two rounds, or one for the client if the servers interact.

Both protocols rely on authentic server keys and on a set-up that the owner of the name alone runs, once, so a new password needs a new name. Neither provides password-only security, which would need no such keys. A cheating server can make a recovery fail without being identified. Section 8 of the paper lists the conditions on encodings, channels, state, tests and randomness that the proofs depend on; dropping one can allow an offline search for the password.

## Proofs in Lean and tests

The Lean proofs build on Mathlib, use only the three standard axioms and work with two games. The lower bound is stated in a restricted game, defined in the 93 lines of [Model.lean](lean/OneRound/Model.lean). The set $S$ is fixed, the oracle has a finite domain, and the public name of a session, if there is one, is chosen by the client. The adversary sees the messages of at most one honest client, drops those addressed to honest servers and sends one message to each honest server. Any such adversary is also one in the [model](#model) above. Three more theorems test the hypotheses in this game: [`tight`](lean/OneRound/Tight.lean) for $T>2f_0$, and [`three_needed`](lean/OneRound/Examples.lean) and [`hashed`](lean/OneRound/Examples.lean) for the size of the dictionary.

The security theorems are stated in the [full game](lean/README.md#the-full-game), which has interleaved sessions and any number of rounds and covers protocols without public output whose servers draw no coins. The PRF and the commitments enter through the advantages of the reductions, which are defined in Lean and named in the statements. The theorem [`lower_bound_full`](lean/OneRound/LowerBoundFull.lean) runs the adversary of the lower bound in this game, for protocols whose calls all go to an oracle that the adversary may query. The asymptotic statements, the black-box argument and the examples on the conditions of the bound in the full game have proofs on paper only.

The protocols are also tested on symbolic models with ideal primitives. A bounded search for attacks finds no violation on 41 parameter sets and finds one for 152 of 177 deliberate changes to the protocols or the model; [its README](code/model/README.md#changes) explains the other 25. [SOUNDNESS.md](SOUNDNESS.md) lists each claim with its basis, while the statements are in the [Lean README](lean/README.md).

## Of independent interest

Four components do not depend on the protocols and can be reused.

- [Game.lean](lean/OneRound/Game.lean) defines the full game for any protocol of the kind named above.
- [Play.lean](lean/OneRound/Play.lean) holds tools for proofs by simulation until a bad event.
- [Learner.lean](lean/OneRound/Learner.lean), with the two files it builds on, bounds the number of queries of Barak and Mahmoody's heavy-query learner and the probability that a point it has not learned was queried, for a uniform outcome from a finite set and an oracle with a finite domain.
- [search.py](code/model/search.py) treats primitives as ideal and tracks symbolically what an adversary can compute from its view. It tries every combination of deviations, each chosen from a finite list, up to a cost bound. Every new protocol needs a separate model.

## Contents

| Path | |
|---|---|
| [hash-based-ppss.pdf](hash-based-ppss.pdf) | the paper, with sources in [writeup/](writeup) |
| [SOUNDNESS.md](SOUNDNESS.md) | the claims, what they assume and trust, where they stop and how to check them |
| [REQUIREMENTS.md](REQUIREMENTS.md) | what the programs, the proofs and the paper need |
| [lean/](lean) | the Lean proofs of the lower bound and of the security of both protocols; its [README](lean/README.md) gives the statements and their model |
| [code/](code) | both protocols as short Python programs, attacks on weakened versions, byte counts, and checks of the linear algebra in the proof for the one-round protocol |
| [code/model/](code/model) | symbolic models of the protocols and variants, with a bounded search for attacks and a replay of the models on the programs |
| [results/](results) | the stored run of the full check, and of the small changes to the programs and the Lean files that the checks have to notice |

```sh
./check.sh quick     # the programs, tests of the models and the stored records
./check.sh one       # the Lean proofs from source: axioms, statements and a replay in Lean's kernel
./check.sh full      # both, the model search, the paper and two other kernels
./check.sh mutants   # small changes of the programs and of the Lean definitions and statements
```

The checks use the shared programs in [tools/](../../tools/README.md). [REQUIREMENTS.md](REQUIREMENTS.md) lists what each command needs, and [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) its running time.

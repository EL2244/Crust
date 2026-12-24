# Freshet under a root: string, approver and theorem

The subject of this file is a client that holds one long-term root key and accepts a key of a Freshet session on a single signature of the root. The file specifies how that acceptance works and proves the composition secure. A Freshet key lasts only as long as its session. A client may prefer not to test each session's card against the committee's keys. It can instead hold one long-term root key and rely on that. For each key of a card, the root signs one string in [the plain format](../specs/nilas-root.md#2-the-plain-format) under the context `nilas-root/freshet`. The root, the preparation and the views are left as they are.

Theorem 1 bounds the probability that a client is fooled by the sum of the root's forgery advantage and Freshet's bound. The root enters as an additive term and leaves the factors of Freshet's bound untouched. With classical calls the theorem holds under static and under adaptive corruption of Freshet's parties. If the root has a bound against quantum queries, the theorem covers quantum queries as well. Corollary 2 picks out the parties whose votes back a signature that a client accepts. Proposition 3 shows that the finality of a term reaches honest parties that also accept signatures on credentials.

The file depends on [the composition theorem](nilas-root.md), [its specification](../specs/nilas-root.md) and section 3 of [Freshet's proof](freshet.md#3-unforgeability). The formats are taken from [Freshet's bytes](../specs/freshet-bytes.md#3-objects).

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party. A key is *blank* as [the definitions](../specs/definitions.md#blank-keys) say.

## 1. The steps

A *list* is $`N`$ identity keys with their frame, and $`\mathit{lid}`$ is its `members` digest. Its *domain* $`\mathsf{dom}`$ is the last 48 bytes of the frame. An entry of the kind Freshet holds a list, the root key `rpk` with one record of it, and a policy of three numbers in the unit of epochs of this chain: the first epoch $`E_0`$ of the term, a cap $`E_1`$ on its epochs, since the end of a term is not known ahead, and `skew`. A session is prepared in the epoch before its own, so `skew` is 1 or more. A request names a list, a card and the number $`k`$ of one key. Vouch, note and salt have the form of [the specification](../specs/freshet.md#4-finalization), which is one of [the forms that the proof covers](freshet.md#2-the-protocol).

```text
Approve(list, card, k, now):                     run by each party of the root that is asked to sign
 1. abort unless the approver holds an entry for list;  lid, N, f and dom are formed from the held list
 2. read tab and the terms (note, v0, L', span, keys) as a reader of cards does, at this N
 3. abort unless the rest is a list of more than f signatures, each of which passes on the vouch (lid, tab, terms)
 4. abort unless k < ceil(L'/span);  pk = key k,  u = v0 + k span,  n = min(span, L' - k span)
 5. abort unless note = dom || u64(E) with E0 <= E <= E1 and |E - now| <= skew
 6. str = lid (64) || pk (1,952) || length of the note (1) || note || u64(u) || u16(n)
 7. approve ("nilas-root/freshet", str) to the party, for the entry's record of rpk

CheckCredential(rpk, cred):                      once for each key;  cred = str || signature of the root
 1. l = byte 2,016;  abort if l = 0;  str = the first 2,027 + l bytes, read as in step 6;  the rest is the signature
 2. abort if pk = rpk, if rpk is blank, or unless ML-DSA.Verify(rpk, str, signature, "nilas-root/freshet") passes
 3. abort unless the note begins with the own dom;  if the root serves more than one list at any time, abort unless lid is the own one
 4. return (lid, pk, note, u, n)

Verify(pk, note, u, n, M, salt, sig):            once for each finalization
 1. abort unless M begins with u64(v), the length of the note and the note, with v >= u and v - u < n
 2. abort unless salt has 48 bytes and ML-DSA.Verify(pk, salt || M, sig) passes under the empty context
```

The rows that this kind adds to [Tables A to C on roots](nilas-root.md#7-tables-of-inputs) appear in Table 1. The rows already in those tables apply too, reading $`\mathsf{dom}`$ as the name of a list and the epochs of its chain as the unit. The exceptions are the end of a mark, the clock, and the rows of Table C on dates, $`\rho`$ and free bytes, none of which this kind has.

**Table 1.** [Inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) of the form under a root.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| add an entry | list, $`E_0`$, $`E_1`$, `skew` | trusted | from its operators; the list is the committee of the term whose domain stands in its frame; over all hosts of the root and all times, no two lists share a domain; they retire the list when its term ends, and give it no later entry |
| | list | tested | $`4 \le N \le 128`$ distinct keys of 1,952 bytes each, and a frame of 61 bytes |
| | format | tested | plain |
| retire a list | mark | formed | it never ends |
| through the approver | list | picked | the list of an entry, with no mark |
| | $`\mathit{lid}`$, $`N`$, $`f`$, $`L`$, $`\mathsf{dom}`$ | formed | from the list of the entry |
| | $`\mathit{tab}`$ | free | 64 bytes; it enters the vouch only |
| | terms | tested | all tests of a reader of terms, at this $`N`$ |
| | vouches | tested | more than $`f`$ distinct listed parties; each signature passes on the body that it forms from $`\mathit{lid}`$, $`\mathit{tab}`$ and the terms; no byte follows |
| | $`k`$ | picked | below the number of keys in the terms |
| | key, note, first view, number of views | formed | from the terms that passed and $`k`$; the request holds none of them |
| | note | tested | step 5 |
| | present epoch | free | from its own chain, which the network can hold back; the theorems hold for any value |
| set up a use | `rpk`, kind, $`\mathsf{dom}`$, the number of heights in an epoch; $`\mathit{lid}`$ if the root serves more than one list at any time | trusted | as in Table C |
| credential | string, signature | tested | CheckCredential, under the context that the kind gives |
| finalization | header | tested | [the tests of clients](../specs/freshet-bytes.md#7-on-a-chain-of-terms) on domain, epoch of the height and last block |
| | view, parent view | free | they enter $`M`$ |
| | $`M`$ | formed | from the view, the note of a kept credential of this use, the parent view and the digest of the header |
| | salt, signature | tested | Verify, on this credential |

**Sizes.** If the note is $`\ell`$ bytes long, the string has $`2{,}027 + \ell`$ bytes. A card carrying $`\kappa`$ keys and $`f + 1`$ vouches occupies $`81 + \ell + 1{,}952\kappa + \lceil N/8 \rceil + 3{,}309(f + 1)`$ bytes. On a chain, where $`\ell = 56`$, a credential under a root in ML-DSA-65 comes to 5,392 bytes, and a card at $`N = 25`$ comes to 31,874. A session of 1,024 views at $`N = 100`$ calls for four credentials, or 21,568 bytes, set against 120,464 for the card.

## 2. The theorem

**The game** is [the composed game](nilas-root.md#1-model), with Freshet's game as that of the short-lived scheme. The adversary picks the verifier's $`\mathsf{dom}`$ and $`\mathit{lid}`$. A *certificate* is a list, a card and a number $`k`$. Its test is steps 2 to 4 of Approve, on the values that the list gives, and draws no coins. Its *fields* are $`\mathit{lid}`$, $`\mathsf{pk}`$, the note, $`u`$ and $`n`$. Steps 1 and 5, with the rows on marks and caps, are the policy. A *signature* is a salt with a signature on $`M`$. The number $`m`$ is 0 or 1, and `rpk` must be a key that the root's game protects. At $`m = 1`$ the verifier accepts if CheckCredential and Verify pass. At $`m = 0`$ it runs CheckCredential alone, and only the case *uncertified* counts. Let $`\mathsf{Ap}`$ hold the places of the list whose party formed V3 on $`M`$ while honest, in a session on this list with the terms of the card, and $`C`$ those that are foreign or corrupted at the end. A signature is *unapproved* under a certificate if $`\lvert C \rvert \le f`$ and

- *static corruption:* $`\lvert \mathsf{Ap} \rvert \lt N - 2f`$, which gives the next condition too;
- *adaptive corruption:* $`\lvert \mathsf{Ap} \cup C \rvert \lt T`$.

The first count is the win of Theorem 1 of Freshet's proof, whose target is the session of an honest vouch on this list and these terms. The second is that of Theorem 1 on adaptive corruption. Terms hold the keys, as in the specification. The shared oracles are $`H`$, SHAKE128 and, if the root calls them, the hash functions of ML-KEM, beside which its advantage is then read. The labels under `freshet/` are Freshet's own, and no key or seed of the root or of its parties serves a list (Table A). Take $`Q_m`$, $`c_0`$ and $`c_1`$ as in the composition theorem, and let $`q_{\mathrm{id}}`$ bound the calls in one verification of a vouch, streams of SHAKE128 among them. An approver hashes the list, tests at most $`N`$ vouches and expands at most 16 keys, so $`c_a \le 1 + (N + 16)q_{\mathrm{id}}`$.

**Lemma 1.** The format meets (E1) and (E2). If Verify passes on the fields of a certificate whose test passes, then its card passes against its list, and V5 passes under this card but for the caller's test of chain and epoch, which no game reads.

*Proof.* (E1) The parts of a string before the note have fixed lengths, byte 2,016 is the length of the note, which is not 0 in terms that a reader takes, and the parts after it have fixed lengths, with $`u \lt 2^{64}`$ and $`n \le 1{,}024`$. So step 1 of CheckCredential cuts a credential at the end of the string that step 6 formed and gives back its fields. (E2) A formatted message shows its context in one way. The context begins with `nilas-root/`, so it is reserved, no other kind has it, and [a key file begins with 255](../specs/nilas-root.md#1-the-approver). So no free string passes step 2, and the strings of other kinds count as free. For the last claim, steps 2 and 3 are the test of a card. From $`u \le v \lt u + n`$ we get $`k \cdot \mathit{span} \le v - v_0 \lt \min((k+1)\mathit{span}, L')`$, so $`v`$ lies in the terms and key $`k`$ is the key that serves it. The tests on note, salt and signature are those of V5. $`\square`$

**Theorem 1.**<sup>proof</sup> The adversary wins with chance at most $`\mathsf{Adv}^{\mathrm{root}}(\mathcal{B}_0) + \beta`$, where $`\beta`$ is the bound of

- (a) [Theorem 1 of Freshet's proof](freshet.md#3-unforgeability), for static corruption and classical calls,
- (b) [Theorem 1 on adaptive corruption](freshet-adaptive.md#1-the-game-and-the-theorem), for adaptive corruption and classical calls,
- (c) [Theorem 1 or 2 on quantum queries](freshet-quantum.md#1-the-theorems), for static or adaptive corruption, under a root that has [a bound against quantum queries](nilas-root.md#3-quantum-adversaries),

each read with $`(c_0 + c_a)(Q_m + 1)`$ more classical calls. $`\mathcal{B}_0`$ makes $`(c_1 + c_a)(Q_m + 1)`$ more calls, and the root bears the corruption that its own theorem bears.

*Proof.* By Lemma 1, [Theorem 1](nilas-root.md#2-the-theorem) and [Theorem 2](nilas-root.md#3-quantum-adversaries) on composition apply. The policy reads entries, marks, caps, requesters, the passes so far, the terms and a clock that the adversary sets. Both reductions evaluate it, and $`\mathcal{B}_0`$ learns which takes have ended from [the announcements of its game](nilas-root.md#1-model). In the case *forged*, $`\mathcal{B}_1`$ outputs the list and the card of the named certificate, key $`k`$, $`M`$, the salt and the signature. By Lemma 1 these pass the last tests of Freshet's game, and an unapproved signature is a win there. $`\square`$

Because a string holds no $`\mathit{tab}`$, each string that passes on a sound list, outside the events that these proofs account for first, belongs to one of the $`U`$ keys that $`\beta`$ counts, whether the chain records it or not. Testing $`\rho`$ is unnecessary, because an honest party vouches only for a key on its own $`\rho`$. The bound $`\beta`$ is for one $`\rho`$. Let the root serve lists of $`n_{\rm dep}`$ deployments on one form that draw their seeds apart, none by the adversary, and take all counts over all of them. A session names its $`\rho`$ in $`\mathit{sid}`$, so [the argument for Nilas](short-keys-steps.md#2-keys-that-serve-several-deployments) carries over: stop at two equal seeds, split the win by the deployment of the target, and let each solver place its matrix there and draw the others. Then $`\beta`$ gains $`n_{\rm dep}^22^{-256}`$ and reads $`\sum_d U_d`$ for $`U`$, if deployment $`d`$ has a cap $`U_d`$ fixed ahead, and $`n_{\rm dep}U`$ under one cap for all.

**Corollary 2 (whose votes).**<sup>proof</sup> Let the root's game protect `rpk`, let no two lists that have an entry, at any host of the root and any time, share a domain, let such a list $`\mathcal{L}`$ have $`\lvert C \rvert \le f`$, and let a client with the domain of $`\mathcal{L}`$ accept a signature. Outside the bound of Theorem 1, $`N - 2f`$ honest parties of $`\mathcal{L}`$ formed V3 on $`M`$ in a session on $`\mathcal{L}`$ with this key, or under adaptive corruption these and the places of $`C`$ number $`T`$.

*Proof.* Take [Corollary 1 on composition](nilas-root.md#2-the-theorem) with the test that the record is true. The newest such pass for this string is on a list with an entry (step 1). The note begins with the domain of this list (step 5) and with that of the client (step 3). So the pass is on $`\mathcal{L}`$, and the signature is approved under its certificate. $`\square`$

If operators cannot keep domains apart, comparing $`\mathit{lid}`$ reaches the same conclusion, barring a collision under `members`. For classical calls this adds $`Q_h^22^{-513}`$, the birthday bound for digests of 64 bytes, and part (c) gains one more term [ε<sub>col</sub>](range-keys-quantum.md#2-the-theorems).

**Proposition 3 (finality).**<sup>proof</sup> Take the premises of [Proposition 1](freshet.md#3-unforgeability), let no list but the committee have an entry with the domain of the term, at any host of the root and any time, and let the root's game protect `rpk` at each acceptance. Let honest parties also take, for a list of finalize votes, a signature that passes Verify on a credential that passed CheckCredential under this domain. Then two headers that are accepted in the term lie on no common chain with chance at most the bound of Theorem 1 (a) plus that of [the lists' Proposition 9](simplex-lists.md#3-the-theorem).

*Proof.* The forgers and the finder of the lists also run the root and its approvers. Else only the third event of that proof changes: an honest party accepts, on a card or on a credential, a signature on an $`M`$ for which fewer than $`N - 2f`$ members outside $`C`$ had sent V3. The program of that proof now plays the composed game, and stops at this event. On a credential it names the certificate of Corollary 2, which $`\mathcal{B}_1`$ can read as it runs the root, and wins. On a card, $`\mathcal{B}_1`$ has the card and wins Freshet's game with it. So on each run the event is a win of $`\mathcal{B}_0`$, or one of $`\mathcal{B}_1`$, and these have chances at most $`\mathsf{Adv}^{\mathrm{root}}`$ and $`\beta`$. $`\square`$

The same argument extends [Proposition 2 on adaptive corruption](freshet-adaptive.md#5-a-chain-of-terms) to credentials, with a bound equal to the sum of the bounds of Theorem 1 (b) and Proposition 9, if the premises on entries and on `rpk` hold in each term.<sup>proof</sup> As before, the forgers and the finder of the lists run the root and its approvers. The third event is the only one that changes. In it, the accepted signature may be backed by a credential, under the domain of a term that is Few at this time. The program plays the composed game and stops there. As in the proof of Corollary 2, the certificate it names is on the committee of this term. The places that have formed V3 on $`M`$ and those that are not good number under $`T`$. That makes the signature unapproved under adaptive corruption, and it makes the event a win of $`\mathcal{B}_0`$ or of $`\mathcal{B}_1`$.

## 3. What each rule is for

Each rule in Table 2 closes one attack. The table gives, for each rule, what a requester achieves without it, working with at most $`f`$ corrupt members of the client's list.

**Table 2.** Moves of a requester working with at most $`f`$ corrupt members of the client's list, once the rule of a row is dropped.<sup>sketch</sup>

| Rule | What passes without it |
|-|-|
| the key comes from the card | a true card beside a key of the requester: each honest approver passes it, and the key signs any block |
| more than $`f`$ vouches, at the $`N`$ of the held list; distinct signers | $`f`$ corrupt keys card a key of their own |
| $`\mathit{lid}`$ is formed from the held list | an honest key that stands at one number on two lists with one frame gives the last vouch, from a session on a list that is not sound, at a root with one list |
| the note names the domain of the list, or the client compares $`\mathit{lid}`$ | a second list under the root that is not sound cards its own key on the client's note |
| the context is reserved | any other use of the root signs a string with the requester's key |
| no two lists share a domain, or the client compares $`\mathit{lid}`$ | a second list on the client's domain that is not sound cards its own key |
| the client tests its own domain, or compares $`\mathit{lid}`$ | a finalization of another chain under the root |

As in Lemma 1, the note and the views come from the card and never from the request. Taking either from the request would let a key exposed during or after its own terms sign for later views. Even with this rule, once a term is over, $`f + 1`$ leaked vote keys get a certified key for each epoch that step 5 passes, epochs after the turn included. This continues until the honest hosts without the mark are too few to sign for the root. The test of the present epoch narrows this window but does not close it. For this reason the mark never ends. If it ended with the epoch, a restore that brought back the entry together with an old state of the chain would reopen the window.

## 4. Limits

- The theorems are about the composed game. That root hosts keeping Tables A and B run this game is argued in [a sketch](nilas-root.md#7-tables-of-inputs), and the trusted rows are assumptions about operators.
- A client's finality also depends on the root, and inherits [the limits of that step](nilas-root.md#5-limits).
- The steps never raise $`E_1`$. Set low, the cap ends credentials before the turn. Set high, it widens what leaked keys can reach.
- A credential works for V5 only. Because it contains no $`\mathit{tab}`$, validators keep recording and testing the card.
- A client's settings last a single term. The client learns the next domain and $`\mathit{lid}`$ the way [a client of lists](../specs/simplex-lists.md) does at a turn. It learns them from $`T`$ attestations and the next committee's keys, or from a source that it trusts.
- Roots limited to the empty context cannot be used.

Lean does not model these steps, and no crate implements them. The results follow from the proofs in this file and from the results that they invoke from [the composition proof](nilas-root.md), [Freshet's proof](freshet.md), its versions for [adaptive corruption](freshet-adaptive.md) and [quantum queries](freshet-quantum.md), and [the proof on lists](simplex-lists.md).

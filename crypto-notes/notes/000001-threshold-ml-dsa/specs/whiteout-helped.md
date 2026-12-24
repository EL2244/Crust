# Helped Whiteout: specification

This document is the specification of helped Whiteout with a dealer and one challenge per session: its byte formats, steps and duties. The proofs of [the capped window](../proofs/capped-window.md), [helped Whiteout](../proofs/whiteout-helped.md) and [Whiteout](../proofs/whiteout.md) depend on it. They depend especially on its keys, disks and processes (section 3), its operator and recovery rules (section 8), its bounded readers and its byte formats. [The page](../ideas/test-skipped/whiteout-helped.md) explains the idea. The document extends [Nilas's specification](nilas.md) without repeating it.

$`N`$ parties hold one ML-DSA-65 key between them. A set $`M`$ of $`m`$ holders, called the *makers*, runs Hello and Deal to prepare a *batch* of $`K`$ nonces for one set $`S \subseteq M`$ of $`T`$ or more signers. Those makers not in $`S`$, $`J = M \setminus S`$, are the *helpers* of the batch. Afterwards the signers sign in two rounds, Reveal and Answer. Each holder stores on its disk a *ledger* of the key's leak. Deal merges the ledgers and reserves the worst charge, and Close and Settle convert that reserve into the true charge.

The machine or program, with its store and all processes on that store, that runs a party is its *host*.

## 1. Conventions

Sections 1 to 3 of Nilas's specification apply for words, names from FIPS 204, packing, base draws, `Draw`, `Enc`, `Dec` and `Charge`. Integers are unsigned and little-endian. `G(label, x)` takes the customization string `"helped-whiteout/" || label`. `pair[j]` is the 32-byte key that party $`i`$ shares with party $`j`$, and `pair[i]` is its own. Where an input takes a pair key, it stands last (`check`, which reads the stored bytes in their order, aside), so that a long common prefix is absorbed once. ExpandA reads at most 1,008 bytes for an entry and SampleInBall at most 256, its eight bytes of signs included, and a step that would read past either bound aborts.

| Label | Input (bytes) | Output |
|-|-|-|
| `dealer` | `seed` (64), `head` (6) | the stream of section 3 |
| `key` | `head`, `rho` (32), `t` (4,416) | `kid` (64) |
| `link` | the link before (64), the ledger | `link` (64) |
| `check` | all stored bytes before it | `check` (32) |
| `hello` | `seed` (64), `kid`, `i` (1), `link`, `ctr` (8), `pair[i]` | a nonce `n` (64) |
| `request` | the request of Deal | `rid` (64) |
| `piece` | `rid`, `k` (1), `j`, `pair[j]` of helper $`j`$ | draws of `y1`, then `y2` |
| `hand` | `rid`, `k`, helper, signer, their key | `Rp` |
| `dealt` | `rid`, sender, receiver, their key | a tag (32) |
| `token` | `seed` (64), `rid`, `k`, `i`, `pair[i]` | `op` (48), draws of `y1`, then `y2` |
| `com` | `rid`, `k`, `i`, `op` | `cm` (64), then a pad modulo $`2^{b_w}`$ |
| `mask` | `rq`, `ctilde` (48), lower index, higher index, their key | `Rp` |
| `report` | `rid`, `rep` (512), sender, receiver, their key | a tag (32) |

- **Sets.** A set of parties is 16 bytes, with bit $`j - 1`$ set for party $`j`$, counted from the low bit of the first byte. A reader must refuse a set that holds a number above $`N`$, also in a triple. A list with an entry for each party of a set runs by rising number, and `F[j]` is the entry of $`j`$.
- **Values modulo $`p`$.** `Rp` is a vector of five polynomials modulo the prime $`p`$ of the row. On the wire and on disk it takes $`b_p`$ bits per value, $`160 b_p`$ bytes, and a receiver must refuse a value of $`p`$ or more. As an output of `G` it takes three bytes per candidate, keeps the low $`b_p`$ bits and drops values of $`p`$ or more. Each vector reads 1,312 candidates, 3,936 bytes, takes the first 1,280 values, and the next vector starts after them. The step aborts if fewer values pass, which has a chance under $`2^{-256}`$. $`\lambda_{i,S} = \prod_{j \in S, j \ne i} j/(j - i) \bmod p`$.
- **Ledger.** 128 sums `U` (8 bytes each, in units of $`2^{-32}`$), a count (4), and that many *triples* `rid || S || K` (64, 16 and 1 bytes). Triples rise strictly as byte strings, and each has $`1 \le K \le K_{\max}`$. A reader must refuse any other form. Tests compare integers that do not wrap, and a stored sum stops at $`2^{64} - 1`$, far above each limit.
- **Requests.** Arguments after a semicolon come from the party's application. A request of a wrong length or form aborts and changes nothing.

## 2. Parameters

`head = T || N || f || m || row || Kmax`, one byte each. The key tolerates $`f`$ corrupt parties, and no more: $`f + 1`$ corrupt signers can report zero for each batch, so that the count is lost also below $`T`$. A group is valid if $`2 \le T \le m \le N \le 128`$, $`f \lt T`$, $`2m \gt N + f`$, the row serves $`m`$, and $`1 \le K_{\max} \le 102`$. The *peak* is $`P = 640`$, the *reserve* of a place is `E` $`= 2^{32}P`$, and the *limit* of a ledger is `L` $`= 2^{32}(m - f)B`$. On all rows an empty ledger has room for the largest batch.

| Row | $`m`$ | $`W_1`$; $`W_2`$ | $`u_{s_1}`$; $`u_{s_2}`$ | $`a_1`$; $`a_2`$ | $`p`$ | $`b_p`$ | MLWE |
|-|-|-|-|-|-|-|-|
| 1 | 2 to 50 | 28,000; 18,000 | (1, 5); (1, 5) | 8.9; 6 | $`2^{18} - 5`$ | 18 | ML-DSA-65's own |
| 2 | 51 to 100 | 56,000; 18,000 | (1, 5); (1, 5) | 8.9; 6 | $`2^{19} - 1`$ | 19 | ML-DSA-65's own |
| 3 | 2 to 128 | 117,000; 18,000 | (1, 5); (1) | 8.48; 1.299 | $`2^{20} - 3`$ | 20 | with a rounded secret, at the widths $`a`$ |

$`W`$ are the widths of the sum of all pieces together with $`c\mathbf{s}`$ and, in the second part, the rounding. $`u_s`$ are the weights of the key, and $`a`$ the widths that the key keeps. The rest follows from $`m`$. Divisions round down, and `sq(u)` is the sum of the squared weights.

```text
dw    = the largest dw <= 12 with 100 m (4^dw / 12) <= 2 W2^2;   bw = 23 - dw
n1    = (25 W1^2 - 4096 * 49 sq(u_s1)) / (4096 m)
n2    = (12 (25 W2^2 - 4096 * 49 sq(u_s2)) - 25 m 4^dw) / (12 * 4096 m)
u_y1  = weights(n1);   u_y2 = weights(n2)
weights(n) = (1, 7, 49, isqrt(n - 2451))                if n <= 122167
             (1, 7, 49, 346, isqrt(n - 122167))         if n <= 6105083
             (1, 7, 49, 346, 2446, isqrt(n - 6105083))  otherwise
B     = the largest integer with B / (var(u_y) - 4) < 1 / a^2 - 1 / var(u_s) in both parts,
        in exact arithmetic, where var(u) = 4096 sq(u) / 25
```

**Table 1.** Values of these rules <sup>[computed](../code/calc/variants/whiteout_helped_rows.py)</sup>. A list of weights is given by its length and its last weight. At each $`m`$ the sampler exceeds the exact Gaussian by a factor under $`1 + 2^{-77}`$ <sup>Lean, [rows 1 and 2](../lean/HelpedWhiteout/Statement/Rows.lean) and [row 3](../lean/HelpedWhiteout/Statement/Rounded.lean)</sup>.

| $`m`$ | $`b_w`$ | rows 1 and 2: $`u_{y_1}`$; $`u_{y_2}`$ | $`B`$ | row 3: $`u_{y_1}`$; $`u_{y_2}`$ | $`B`$ |
|-|-|-|-|-|-|
| 3 | 11 | 5, 1213; 5, 726 | 2,929,806 | 6, 4663; 5, 726 | 62,379,012 |
| 5 | 12 | 5, 913; 5, 520 | 1,771,517 | 6, 3256; 5, 520 | 37,421,646 |
| 13 | 12 | 5, 495; 5, 166 | 675,647 | 6, 567; 5, 166 | 14,387,789 |
| 19 | 13 | 5, 360; 4, 317 | 464,532 | 5, 2067; 4, 317 | 9,843,718 |
| 25 | 13 | 5, 263; 4, 275 | 352,329 | 5, 1794; 4, 275 | 7,482,714 |
| 50 | 13 | 4, 305; 4, 191 | 175,686 | 5, 1244; 4, 191 | 3,740,016 |
| 100 | 14 | 5, 263; 4, 131 | 88,501 | 5, 844; 4, 131 | 1,869,227 |

## 3. Keys, disks and processes

```text
Dealer(head):
 1. abort unless the group is valid;  seed <- 64 fresh bytes;  st = G(dealer, seed || head)
 2. rho = st[0..32);  A = ExpandA(rho)
 3. for j = 1..N, and inside for i = 1..j: the next 32 bytes are the key of i and j
 4. s1 = Draw(st, u_s1, 5);  s2 = Draw(st, u_s2, 6);  t = A s1 + s2 mod q
 5. co[1..T-1] = the next T - 1 vectors Rp;  share[i] = s1 + co[1] i + ... + co[T-1] i^(T-1) mod p
 6. record = head || rho || t;  kid = G(key, record);  pk = pkEncode(rho, Power2Round(t).t1)
 7. ledger = all zero;  link = G(link, kid || ledger);  fixed = record || i || share[i] || pair[1..N]
 8. publish record;  give i, in private, its first disk fixed || link || ledger || check,
    with check = G(check, fixed || link || ledger);  keep record, kid and the checks;  erase all else
```

The record names no holder and bears no signature. So a party that holds no share, the coordinator among them, takes the record with `kid` and the list of holders from the dealer in one authenticated string, and forms `kid` and `pk` from this record. This string leaves only when the deal stands (below).

A disk holds `fixed || link || ledger || check`, and `link || ledger` is its *state*. Party $`i`$ tests the dealer's message by First, stores it as its disk and erases all other copies. The dealer computes its steps twice on one seed before line 8 and compares the first disks of the two runs, since the only fault before the check that First sees is zeros. A host takes all its places of one `kid` in one delivery from one dealer, keeps `kid` for good, and refuses every later message on a `kid` that it holds or has held. Otherwise a second dealer plants a false place under the true `kid`, which no report shows, or the replayed messages of all honest makers restart a spent key from the empty ledger. Anyone can put the record in front of a share and keys of its own, and this message passes First under the true `kid`. If it arrives first, it bars the true one. So a host takes the message only over an authenticated link from the dealer that its application names.

The group uses the key only after all $`N`$ parties have reported their first `check` to the dealer over these links, in private since a check hashes secrets, and each report is the check that was dealt. A party reads the check that it reports from the disk that it has stored, once First has passed on this disk. A host serves nothing on a `kid` before the dealer's word that the deal stands, which comes over the same link and names `kid`. The host stores this word where it keeps `kid` for good, out of reach of any restore, and then confirms it under `kid`. The dealer stores `kid` and its verdict before the word leaves, never changes the verdict, repeats the word on request, and gives the key to outsiders only after all hosts have confirmed. If a report is missing or false, the deal is dropped, and a new deal takes a fresh seed and shares no secret, coin or key with it. The dealer erases the checks in either case. A missing confirmation drops nothing: it keeps this key from outsiders, for good once the application deals anew at this dealer, and no host erases a place on its account. A cheater that withholds its report or its confirmation chooses among deals, so the bound for the key in use is that of the proof, with hash calls counted over all deals, times the number of deals, which the application caps.

[Table 2 of Whiteout's proof](../proofs/whiteout.md#7-the-deal) gives the inputs of dealer, host and outsider in these steps, and binds where it asks more than this text. There a deal counts before its seed is drawn. The dealer refuses a `kid` that it has dealt before, drops open deals at a restart, and publishes the record of line 8 only once the deal stands. A host keeps the first word only, and may give up while it has none. The string is signed and also names the purpose of the key and the number of the deal, and an approval needs a `kid` that the host holds from this dealer for this purpose.

A host that keeps several places of one key counts once for each toward $`f`$ and $`g`$. It finds disk and process by `kid` and number, and a slip among its places can get it identified as a cheater. Makers with one history hold equal states, so in a Write only the check tells their disks apart. Since a link covers all ledgers before it, two states are equal only if their histories are. A Write that finds its new state already on the disk has failed.

A *process* holds `fixed`, `kid`, `tr = H(pk, 64)`, the state `last` that it last read or wrote, a counter `ctr`, at most one `nonce`, and a record `held[rid]` for each batch that it dealt. All of these but `fixed` and `last` live in its memory only. Below, `U` and `O` are the sums and triples of `last`. Each step of a process is atomic: no other step of that process runs between its lines.

```text
Start():
 1. read the disk, once;  abort unless lengths, check, group and ranges are right
 2. last = the state;  ctr = 0;  nonce = none;  held = empty

First():                                         on the dealer's message, and on the disk as first stored
 1. run Start;  abort unless no pair key is all zeros, the ledger is all zero and link = G(link, kid || ledger)

Write(ledger'):
 1. link' = G(link, last.link || ledger');  check = G(check, fixed || last);
    check' = G(check, fixed || link' || ledger'), both on the fixed that the process holds
 2. in one atomic step of the store: if the disk ends in exactly last || check after its fixed,
    replace these bytes by link' || ledger' || check', durably;  last = (link', ledger')
 3. otherwise, or if the outcome is not known, the process ends: it erases its memory,
    tells its operator and sends nothing more
```

## 4. A batch

```text
Hello():                                         reply: kid || i || n || ledger of last
 1. seed <- 64 fresh bytes;  n = G(hello, seed || kid || i || last.link || ctr || pair[i])
 2. ctr += 1;  nonce = n

Deal(kid' || M || S || K || n[j] for j in M || ledger*;  S', K', keep):
 1. abort unless kid' = kid, |M| = m, |S| >= T, S is within M, i is in M, 1 <= K <= Kmax,
    (S, K) = (S', K'), nonce is set and n[i] = nonce, U*[r] >= U[r] for all r, and O* holds O
 2. nonce = none;  rid = G(request, the request)
 3. if U*[r] + E (K + the sum of K over the triples of O*) > L for some r:
      Write(ledger*) if keep is set;  abort in both cases
 4. Write(U*, O* with the triple (rid, S, K))
 5. for k = 0..K-1, as a helper (i not in S):
      st = G(piece, rid || k || i || pair[i]);  y1 = Draw(st, u_y1, 5);  y2 = Draw(st, u_y2, 6)
      v[k] = Enc(A y1 + y2);  delta[k] = y1 - (sum over l in S of G(hand, rid || k || i || l || pair[l])) mod p
    as a signer (i in S):
      seed <- 64 fresh bytes;  st = G(token, seed || rid || k || i || pair[i])
      op = st[0..48);  y1 = Draw(st, u_y1, 5);  y2 = Draw(st, u_y2, 6)
      (cm[k], pad) = G(com, rid || k || i || op);  v[k] = Enc(A y1 + y2) + pad mod 2^bw
      token[k] = (y1, op, cm[k], unbound)
 6. tag[j] = G(dealt, rid || i || j || pair[j]) for j in M, j != i;  erase st, seed, y2, pads, and a helper's y1
 7. held[rid] = (M, S, K, ready = 0, the tokens, report[0..127] = 0)
 reply: (v[k], delta[k]) or (cm[k], v[k]) for each k, then the tags

Admit(rid || tag[j] for j in J):                 no reply
 1. abort unless held[rid] exists, i is in S, and tag[j] = G(dealt, rid || j || i || pair[j]) for all j in J
 2. ready = 1

Confirm(rid || tag[j] for j in M, j != i):       for the operator, section 8
 1. abort unless held[rid] exists and all these tags pass the test of Admit
 2. ready = 1;  tell the operator that all makers have dealt rid
```

An abort in line 1 of Deal, in Admit or in Confirm changes nothing. A key is *spent* for a party once `U[r] + E > L` at some root. The flag `keep` lets a party learn this from a request that finds no room. It guards nothing, since a Deal that passes may also carry a ledger near the limit. The application may refuse a request whose ledger lies far above the party's own, which is always safe. Nothing of a batch leaves before the write of line 4, and only the process that made this write sends its reply. It may send it again from a cache. No process computes a reply or a tag of Deal for a triple that it merely finds in its ledger, since the triple may have come from another party's Hello. A helper may erase `held[rid]` at any time. Admit may travel with the first Reveal, and with no helper it holds `rid` alone.

## 5. Signing

```text
Reveal(rid || k || F || sum || |ctx| || ctx || msg;  ctx', msg'):    reply: op (48 bytes)
 1. abort unless held[rid] has ready = 1, token[k] exists and is unbound, F[i] = cm[k],
    and (ctx, msg) = (ctx', msg'), which the application approves for this one Reveal
 2. mu = H(tr || 0 || |ctx| || ctx || msg, 64);  bind token[k] to rq = rid || k || mu || F || sum

Answer(rid || k || ops):                         reply: z (160 bp bytes)
 1. abort unless token[k] of held[rid] exists and is bound;  take it out of held[rid]
 2. for j in S: (cm, pad[j]) = G(com, rid || k || j || ops[j]);  if cm != F[j]: report += E;  abort
 3. w = Dec(sum - (sum of pad[j] over S) mod 2^bw);  (s, w1) = Steer(w)
 4. ctilde = H(mu || w1Encode(w1), 48);  c = SampleInBall(ctilde);  e = Charge(c)
 5. if e[r] > E for some r: abort                # the peak test
 6. report += e
 7. hand[j] = G(hand, rid || k || j || i || pair[j]) for j in J
    x[l] = G(mask, rq || ctilde || min(i,l) || max(i,l) || pair[l]) for l in S, l != i
 8. z = y1 + c lambda(i,S) share + (sum of hand[j]) + (sum of x[l], l > i) - (sum of x[l], l < i) mod p

Steer(w):
 1. phase(x) = ((65536 x + q/2) / q) mod 2^16;  place(v) = (((v + 8) mod 2^16) / 16) mod 256
    ph1, ph2 = the phases of the coefficients of the first two columns A1, A2 of A
    rot(ph, e) applies X^e to each row of phases, and negates modulo 2^16
 2. for s = a + 512 b with a < 512, b < 16:
      dist = ((place(phase(w) + rot(ph2, b) mod 2^16) xor 128) + place(rot(ph1, a))) mod 256, read in -128..127
      score[s] = sum over all coefficients of max(29 - |dist|, 0)^2
 3. s = the least index with the least score;  w1 = HighBits(w + X^a A1 + X^b A2 mod q);  return (s, w1)

Combine(z[i] for i in S, delta[j] for j in J, s = a + 512 b, w1, ctilde):
 1. z = (sum of z[i]) + (sum of delta[j]) mod p, centred in -(p-1)/2..(p-1)/2
 2. return Assemble(pk, ctilde, z + (X^a, X^b, 0, 0, 0) mod q, w1)
```

`F` has $`64 \lvert S \rvert`$ bytes, `sum` $`192 b_w`$ and `ops` $`48 \lvert S \rvert`$. An abort in Reveal or in line 1 of Answer changes nothing. After line 1 the token is gone whatever follows, its `y1` and `op` are erased at the end of the step, and `mu`, `F` and `sum` come from the bound `rq` only. If SampleInBall passes its bound in line 4, the step adds `E` to the report and aborts. The process may answer Reveal or Answer again from a cache in its memory, for the same bytes of the request. Steer is step 1 of [Whiteout's steering](whiteout.md#6-steering) for a hidden width of 18,000. Assemble is [the interface's](mldsa-interface.md#4-assemblemathsfpk-tildec-mathbfz-mathbfw_1).

## 6. Closing a batch

```text
Close(rid):                                      reply: kid || i || rep (512 bytes) || tag[j] for j = 1..N
 1. abort unless held[rid] exists and i is in S
 2. rep[r] = ceil((report[r] + E * (the number of bound tokens)) / 2^16), 4 bytes each
 3. erase held[rid] with all its tokens
 4. tag[j] = G(report, rid || rep || i || j || pair[j])

Settle(triple || R || (rep[l], tag[l]) for l in R;  triple'):        no reply
 1. abort unless O holds the triple (rid, S, K), byte for byte
 2. if R is empty: abort unless triple = triple', which the application approves;  add[r] = E K
    else: abort unless |R| >= f + 1, R is within this S, and tag[l] = G(report, rid || rep[l] || l || i || pair[l]) for all l in R;
          add[r] = min(2^16 (the largest rep[l][r]), E K)
 3. Write(U + add, O without this one triple)
```

Any holder settles, whether or not it made the batch. An application that approves no charge passes an empty `triple'` to Settle, and this holds for Settle alone. With no approval a host does not call reveal, since empty strings approve the empty message. An approval is given to one process, so it names `kid` and the party's number, and a host never files it by the public key, which a second group can copy. Several triples may share one write. A reply to Close may be sent again from a cache. A process that does not hold `held[rid]` never reports on `rid`.

## 7. The coordinator

The coordinator is not trusted, and these rules serve progress only. It picks $`M`$, $`S`$ and $`K`$, collects $`m`$ Hellos, and takes the largest sum at each root and the union of all triples. It keeps the replies to Deal and passes each signer the helpers' tags. For place $`k`$ it sends `F` $`= (\mathsf{cm}_i[k])_{i \in S}`$ and `sum` $`= \sum_{j \in M} v_j[k] \bmod 2^{b_w}`$. It tests the openings, computes the challenge as the signers do, and forwards the openings also when the peak test will fail, since that frees the place at no charge. If an opening is false or Assemble fails, it takes the next place. After the last place, or when a signer is lost, it asks all signers to Close and brings $`f + 1`$ reports to all $`N`$ holders before their next Hello. A holder that lacks the triple refuses, which does no harm. The coordinator keeps the replies to Close until each holder has sent a later Hello that does not show the triple. A party that settles after its Hello may refuse the request, and a triple that one maker still holds returns to all and is charged again. The coordinator should keep a count of its own, and pass over a maker whose ledger is above it, in sums or in open triples. With fewer than $`m`$ makers left it sends no request and tells its caller, except under the rule on too few makers in Table B of the proof file. It refuses a reply to Hello or Close whose first 65 bytes name another key or another number, before it tests the rest of the form (a shorter reply is malformed), and it keeps `kid` with each batch for the later steps. Such a reply accuses nobody, since the coordinator may hold another record or list, or a host may have mixed two keys. The coordinator treats the sender's place as silent, and tests its own record and list if many replies agree. So a cheater that sends another `kid` stalls the batch and is not identified. A malformed reply or a false opening names its sender only at an honest coordinator, on links that authenticate the sender and bind each reply to its request. A refusal is no reply, and no other failure identifies a cheater. [Table B of the proof file](../proofs/whiteout-helped.md#4-the-operator-and-the-coordinator) lists the inputs of these steps, and binds where it asks more.

## 8. The operator

Put $`g = 2m - N - f - 1 \ge 0`$. A *restore* is any event after which a party can start from a state other than the newest that it wrote: a backup, a snapshot, a replica that lags, or a second copy of the disk or of the dealer's message. The count holds under either rule, provided the state of the source of seeds never returns with a disk.

1. All but $`g`$ disks are never restored over the life of the key.
2. Before a restore all processes of that party have ended, and afterwards only the restored disk serves. The party *recovers* from the restore until Confirm passes in a process that started after it. At most $`g`$ parties recover at any time.

All operators of a key keep the same rule for its life, and under rule 1 they name the $`g`$ disks in advance. Under rule 2 an operator first marks its place as recovering, by `kid` and number, in a durable store that the restore does not reach. Each mark holds a fresh name, also at a further restore. The operator hands this name only to processes that it starts on the disk of this restore, and their notices of Confirm repeat it. It then sends each other operator a fresh request that names `kid`. Each answers for each of its places and repeats the request. An answer counts only for this request, and only from the operator that the application names for that place. A place with no such answer counts as recovering. The operator starts the restored disk only if at most $`g`$ places count as recovering, all its own marked places among them, and it stores this turn with the mark before the start. With no turn it replaces the mark, in one step of that store, by a bar that its answers do not count, and later it marks and asks again. No process starts on a place that holds a bar, or a mark with no turn. Once it has its turn, also after a crash or a further restore, only a notice of Confirm that repeats the name in the mark removes the mark. So the operators of $`g`$ places, if they are silent or lie, can keep each recovery at another operator from starting.

Rule 2 needs more than the protocol provides. Confirm notifies only the party's own operator, so to take turns the operators need links of their own, which the coordinator does not carry. Without a store of links (section 9), Start cannot detect a restore, and a failed Write is the only sign of a lagging replica. The coordinator can prevent a recovery from ending. Losing more than $`g + N - m`$ states at one time ends the key. Under rule 1, losing more than $`N - m`$ states of places that are not named ends it, which at $`m = N`$ means one. The reason is that a Deal needs $`m`$ makers, and a recovery ends only on the tags of a Deal, which the coordinator calls and carries. With $`\ell`$ states lost, $`N - \ell`$ places that kept their states, and at most $`g`$ others that recover, can deal under rule 2, and under rule 1 a place that is not named never returns.<sup>sketch</sup>

[Table A of the proof file](../proofs/whiteout-helped.md#4-the-operator-and-the-coordinator) lists the inputs of operator and host, and binds where it asks more. One restore of a place is in hand at a time, and none begins while a copy on its disk is in flight. Its mark is *open* until the disk has changed, no request, new turn or start comes before, and a turn is stored only if the mark under which the request left still stands. The store of marks is never set back, and a missing entry for a place counts as an open mark with no turn. All processes of a place, starts under way among them, end before its bar is written and before another one starts. The word on a failed Write says whether the comparison failed, the store refused for lack of room or an error of the device, or the outcome is not known. Each other refusal counts as a failed comparison. The word is stored, and it and the notice come on a path of this place alone.

At $`g = 0`$ no disk may ever be restored, and a party that has lost its state stays silent. A spent key deals no more, so recovery cannot end, and all shares, pair keys and backups of a spent or retired key must be erased.

## 9. What each check protects

| Rule | Without it |
|-|-|
| The dealer gives the check, and Start tests it | a sector of zeros over the pair keys of a stored disk, which First refuses but a later Start would not, lets the party answer with no helper and no count; the same holds with all of First and the reports of section 3 dropped |
| First refuses a pair key of zeros | a fault that clears a key in both runs of the dealer before line 8 is sealed and confirmed, and Admit passes with a helper that never dealt |
| First takes the first state only | with the link to the dealer and the reports of section 3 dropped too, a false message under the true `kid` spreads a ledger near the limit to the honest makers in one Deal |
| $`2m \gt N + f`$ | two sets of makers may share no honest party, and each spends the whole limit |
| `rid` covers `kid`, the sets, all nonces and the ledger | a maker lends its noise to other signers, or under another count, than it tested |
| A Deal needs the party's own nonce, and spends it | one name is dealt twice, so a place serves two sessions under the same lent noise: 0.20 of the width is left at 13 of 25, against 0.72<sup>[measured](../code/calc/variants/whiteout_helped_toy.py)</sup> |
| $`\lvert M \rvert = m`$ and $`S \subseteq M`$ | fewer honest pieces hide the key than the limit assumes: with no helper listed, 0.20 of the width is left at 13 of 25, against 0.71<sup>[measured](../code/calc/variants/whiteout_helped_toy.py)</sup> |
| $`\lvert S \rvert \ge T`$ | all signers may be corrupt, so they strip a helper's pads, or a response holds the key under a large factor |
| `U*` is no smaller and `O*` holds `O` | the coordinator sets the count back |
| The reserve is tested and written before anything leaves | nonces open with no budget behind them |
| A write compares the whole state, with its link | two processes on one disk, or a process from before a restore, each spend the limit |
| A write compares the check | a write on the disk of another maker passes, spoils that disk and acts as a restore of the own one |
| Replies to Hello and Close name `kid` and the number, and a batch keeps `kid` | a slip adds the ledger of another key to the count, or a coordinator on another record or list names honest parties |
| A helper's piece follows from its key and `rid` | if a Deal ever ran twice, fresh pieces under the same pads would average out: 64 Deals leave 0.125 of a piece, against 1.0 under this rule<sup>[measured](../code/calc/variants/whiteout_helped_toy.py)</sup> |
| Reveal waits for the tags of all helpers | a helper that never dealt lends no noise and counts nothing, and the coordinator chooses its vector |
| A token binds once, and Answer takes it first | two challenges on one nonce give the share |
| Answer reads the bound request only, and tests all openings | the challenge is chosen after the nonce has opened |
| Masks read the whole request and `ctilde` | responses to different requests or challenges combine |
| Pads and masks name both parties, batch and place, and tags name both parties and the batch | a pad cancels against another one, or a tag is reflected |
| False openings and bound tokens at Close cost `E` | a session that others answered goes uncounted |
| Close erases the tokens before it reports, and only their holder reports | sessions follow the report |
| Settle takes $`f + 1`$ parties of the stored $`S`$, and the largest report | corrupt parties report zero |
| Settle drops one triple, matched byte for byte | a false triple with a true name takes the true one with it |

An implementation must also meet the following requirements.

- **Memory.** It never stores, copies or resumes the memory of a process, from Hello on. One copy after Hello loses the count: with a copy of the disk too and beside 12 corrupt signers, two sessions on one place leak over ten times the charge that is counted at 13 of 25 with 25 makers,<sup>[measured](../code/calc/variants/whiteout_helped_ledger.py)</sup> and beside $`f`$ corrupt signers a copy that closes at once lets the other sign at no charge. A copy of a token gives the key beside $`T - 1`$ corrupt signers. A host that cannot rule this out must keep [Nilas's count](nilas.md#7-what-an-implementation-must-ensure) for each `kid`, number and batch, and the link of its state, in a store that no return reaches. The host makes the stored link once, after First has passed on the stored disk and before the report of section 3 leaves. A place whose link is missing later stays silent for good, since its number and counts may be lost with it. Beside the link the store keeps the number of restores. Start compares the link on the disk with the stored one, and takes this number. It also passes a disk whose link is `G(link, stored link || ledger on the disk)`, since nothing has left on it under this number. It then sets that link in one atomic step of the store, which passes only if the stored link and number are still those that it read, and else it ends. Each Write replaces the disk first. It then compares the link that `last` held before this Write and its number with the store and sets the new link, in one atomic step of this store and before anything leaves. Confirm compares the link of `last` and its number with the store before it tells the operator. On another link or number the process ends and tells its operator. This counts as a restore only if a Start that runs after all processes of this place have ended refuses the disk, since a second process on the newest disk gives the same sign. At a restore that section 8 allows, the operator stores the link of the restored disk and raises the number before it starts this disk, in one atomic step that passes only if the number is still the one that it read. Deal makes the count after its write and refuses if it exists, and Reveal compares and raises it. Close compares and raises it before a tag leaves, and the store keeps it while the key lives. With no test at Close, a process that is resumed from after its Deal reports zero, so its sessions go uncounted.<sup>[measured on a toy](../code/calc/variants/helped_links_inputs.py)</sup> No theorem covers this duty. [Table C of the proof file](../proofs/whiteout-helped.md#5-a-store-of-links-and-counts) lists the inputs of such a host, and binds where it asks more. The operator reads the number while its mark is open and keeps it with the mark, and no process starts under a turn before the store holds a higher one. The store refuses a second first link, and an erasure leaves a lasting mark there. A Start whose own call is refused counts as no restore. Before a bar the operator voids the stored link and raises the number, and it writes the bar only once a fresh read shows both.
- **Coins.** Each `seed` is fresh and secret. If seeds repeat on a disk that was never restored, `pair[i]` keeps nonces and tokens unknown until they are first sent. A nonce may then return after a restart on the same state, but Write lets only one Deal pass on that state, and each such Deal changes the link. After a restore only fresh seeds keep tokens apart, since the old link and the old seeds bring back the nonce, `rid` and the tokens.<sup>sketch</sup> If only the seed of Hello returns on the same state, the nonce and so `rid` return with it, the old request and the old tags pass again, Close reports zero, and with the reports of $`f`$ corrupt signers all holders settle a used batch at no charge.<sup>sketch</sup>
- **Secrets.** Shares, pair keys, checks, pieces, pads, masks, a response before its masks and, before Reveal, an opening and the vector under its pad are secret, also after the session. Pair keys serve one `kid`. Work on them takes time that does not depend on them, a stream may show which candidates it drops, tags and checks are compared in constant time, and a store logs no check. Ledgers, reports, steering and challenges are public.
- **Own values.** A party computes `rid`, `mu`, `w1`, `c` and the charge itself. All parties run the same Steer, bit for bit, or the session fails.
- **Requesters.** A batch serves only the authenticated requester of its Deal. A host files this requester, and the notice of Confirm, by `kid`, number and `rid`. The application may Close a batch itself, so that a lost coordinator does not cost the whole reserve. The host serves Hello to one requester at a time, since each Hello voids the nonce before it. It caps the batches that a process holds and the length of a request, and a refusal accuses nobody.
- **Faults.** A share is uniform modulo $`p`$, so a party cannot test the norm of its response, and [Whiteout's limits on faults and on unequal challenges](whiteout.md#7-checks-that-a-party-must-make) hold here too. Masks read `ctilde` and not `c`. If two honest signers derive different `c` from one `ctilde`, one session of these two and $`T - 1`$ corrupt signers shows the latter $`(c' - c)\mathbf{s}_1`$ modulo the distance of the two numbers over their greatest common divisor, as far as the honest noise allows; for odd numbers at a distance of 2 this is the parity of each coefficient.<sup>sketch</sup>

No party checks a sum, a helper's vector or a correction, and the ledger in a request carries no tag. The coordinator can therefore end the key with a single request. A single maker that puts a false ledger in its Hello can do the same, unless $`m \lt N`$ and the coordinator compares the sums and triples of each Hello with a count of its own. A single signer can raise the charge of each of its batches to the reserve.

## 10. Sizes

A Hello has $`129 + \ell`$ bytes and a request of Deal $`97 + 64m + \ell`$, for a ledger of $`\ell = 1{,}028 + 81 \lvert O \rvert`$ bytes. For each place a signer sends $`64 + 192 b_w`$ bytes at Deal, 48 at Reveal and $`160 b_p`$ at Answer, and a helper $`192 b_w + 160 b_p`$. A reply to Deal adds $`32(m - 1)`$ bytes of tags. The other requests have these lengths: Admit $`64 + 32 \lvert J \rvert`$, Confirm $`64 + 32(m - 1)`$, Reveal $`66 + 64 \lvert S \rvert + 192 b_w`$ with the context and the message, Answer $`65 + 48 \lvert S \rvert`$, Close 64 and Settle $`97 + 544 \lvert R \rvert`$. A reply to Close has $`577 + 32N`$ bytes, and a disk $`4{,}551 + 160 b_p + 32N + \ell`$.

[A reference in Python](reference/whiteout_helped.py) produces signatures that an unmodified verifier accepts, runs controls for the refusals, and compares its output with the [test vectors](reference/whiteout_helped_vectors.txt).

The theorem assumes static corruption, a dealer and the premise on disks. The paper proof covers classical queries to the hash functions. Lean adds [a bound for quantum queries](../lean/HelpedWhiteout/Statement/Quantum.lean) on rows 1 and 2, for its game, which omits byte formats, seeds, links, checks, `kid`, bounded readers, the sizes of sums and reports, shared writes, ExpandA, Combine, copied memory, and tests that only refuse more. The proof file gives rows for exact widths and explains why its theorem covers the rows of section 2.

Apart from refusals that read public values and change nothing, and replies repeated from a cache, this specification differs from the proof in nine choices and in the test of First on pair keys. Three of the choices are covered by the proof's stops: `rq` holds `mu` instead of the message, draws come from seeds, and readers are bounded. The other six change no step of the proof: each maker tags its Deal for all other makers (Confirm tests these tags, at a signer including all those of Admit, before it sets `ready`), `head` holds $`K_{\max}`$, several triples may share one write, a stored sum stops far above the limit, two replies repeat the public `kid` and number, and a disk carries a check. On the disks of the proof, which are intact and serve their own party, the check is determined by the state, so First, Start and Write decide as they would without it, and no honest check is ever revealed. If First finds a pair key of zeros, the party sends no report. Since a key is used only after all $`N`$ reports, this test only removes runs.

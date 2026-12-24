# Rime on a ramp: dealt keys

In this file, a key from the honest dealer of [the specification](../specs/rime-wider.md#6-key-generation) is shown to obey the bounds of a generated key. The argument starts from sections 4 and 5 of [the proof on the ramp](rime-wider.md#4-the-ramp-model-key-generation-and-what-the-estimates-show), referred to below as the *base*, and adopts the base's notation, games and counts.

The result holds even if each party runs the key check on nothing but the signer sets in its list. Corruption may be static or adaptive, and queries classical or quantum. As in the base, the bounds reduce to MLWE with continuous errors and to SelfTargetMSIS, or, in its place, to ML-DSA-65 as it stands and the MLWE instance underlying it, with MSIS added for the strong win. The deal needs ML-KEM-1024 to be CCA-secure, as key generation in the base does. IND-CPA is all the deal needs when honest parties load only the dealer's record, under their own numbers and on the listed seeds, and start no run. When honest parties make up at least half of all parties and number at least three, a dealt key has the margins of its parameter set, reduced by one bit each time the number of deals doubles, for deals of up to $`2^{53}`$ Loads each.

With the key fixed by the honest dealer and no other party, the proof has no opening to extract and no view to guess. Three issues remain, and they decide the rules of section 6:

- With no certificate on a dealt key, a different rule must bar a key from use once a key check has failed.
- A party can load its parcel repeatedly, on lists of signer sets that differ.
- The pad of a parcel is a hash of the shared key and nothing more, which lets a ciphertext from the dealer reappear under a different record.

*Host* means the machine or program, with its store and all processes on that store, that runs a party.

## 1. Model

Fix a parameter set (a row of the specification) and a set $`C`$ of at most $`f`$ corrupt parties, and put $`h_0 = N - \lvert C \rvert`$, as in [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates). A piece and its seed are *hidden* if no holder lies in $`C`$. The oracles are those of [section 4.4 of the base](rime-wider.md#44-the-game), and the oracle serves as $`F`$, as in the specification. Each honest party has a uniform seed of 64 bytes, which by a rule fixed at the start it keeps for all deals or draws afresh for each. The adversary holds $`C`$, the network and every coordinator, and makes these moves in any order.

- *Deal.* It names a list of enrolments with that of each honest party at its place. The dealer runs Deal on 64 uniform bytes that nobody reads, and the adversary gets the record and all parcels. Each parcel comes with its *seal* H("record-tag", [ss, $`i`$, gid], 32), on the shared key of the parcel and the gid of the dealer's record. The digest of the parcel leaves it out, and Load tests it after the tag. It may have earlier bytes served again, which on the same list repeats the deal. It may also have them served on any other parameter set or list, and a deal on another parameter set, or with an honest enrolment missing, is *outer*: no win counts under it, and its values are strings. There are $`R`$ deals in all. Each other deal $`r`$ has the head $`\mathit{hd}_r`$, and for each honest $`i`$ a *true* ciphertext and a *true* parcel.
- *Load.* It names an honest party and one of its seeds, and hands it any parameter set, record, enrolments, number, parcel and seal, and a list $`\mathcal{S}`$ of signer sets. The party runs the tests on the parcel and Load in a new process, with (V7) on the sets of $`\mathcal{S}`$, and the adversary sees the result. The process refuses each other set at Reveal, Flag and Respond. The specification takes all sets that hold the party, and [load_checking](../code/rime-wider/src/parts.rs) takes a list.
- *Sessions* run on each process that loaded, as in the base. A state may pass between processes of one party under one gid and number.
- *Runs* of key generation, on any description, may use the same seeds. Their states stay secret, since a cheater can [copy the ciphertext of a parcel into a run](../specs/rime-wider.md#9-limits), whose shared key then opens the parcel.

A Load is *inner* for deal $`r`$ if party $`i`$ makes it under the number $`i`$, on the seed that the deal lists, the true parcel and a record with the head $`\mathit{hd}_r`$, and if it passes the tests on public values: parameter set, lengths, origin, the digest of the parcel and the form of $`\mathcal{S}`$. Such a record can differ from the dealer's in the digests of other parties, and then it has another gid. An inner Load *fails* if it passes its seal and then a draw or a key check fails. Processes from inner Loads are *inner*, and all other Loads, processes and runs are *outer*. A deal is *sound* if no inner Load for it fails. A forgery counts under the public key of a sound deal. The weak, the released and the strong win are those of the base, where only inner processes of this deal bind a session or send a bit, under any gid. $`Q_c`$, $`Q_s`$ and $`Q_a`$ count over the inner processes of one deal, $`Q_h`$ counts all calls of the oracles, the dealer's too, and one more for each move, and $`n_{\rm L}`$ counts the Loads. Let $`n_{\rm fld}`$ be the most pieces that a party holds, and $`m = \max(2h_0, \binom{h_0}{2})`$.

**Lemma 1 (the duties give soundness).** Let the group publish a key only after each party has reported that its parcel loads under the dealer's gid, at its number and on its listed seed. Let each party take all signer sets, or one list for each public key, in all its Loads, on builds that give equal values. Short of an abort of Games 1 and 2 below, a published key is that of a sound deal. If hosts also keep approvals with their records, a signature on a message that no host approved under the dealer's gid is a weak win, unless an inner Load under another gid passes its seal, and the bounds below pay for this event.<sup>proof</sup>

*Proof.* The dealer's record lists the digest of the true parcel, so a Load that passes under its gid is inner. Past the seal, the result of an inner Load is a function of the parameter set, the salt, the seeds and the list, and these are the same in all inner Loads of a party. One has passed, so none fails. A process binds only on an approval under its own gid. Refuse such Loads at the seal, in step 3 of Game 2 or of section 4. Once shared keys are hidden this seal is a uniform value that only Loads read, so each would pass with chance $`2^{-256}`$. The bounds charge this much or more for each Load, and an inner Load takes no other charge. Under adaptive corruption this is read in each static game, or for the parties that are not corrupted at that time. $`\square`$

The duties regarding reports, lists, builds and approvals are stated in [section 8 of the specification](../specs/rime-wider.md#8-what-the-caller-must-ensure). The choice of a list may wait until the record and all earlier messages are in view. Soundness needs no report from a party that never loads, since such a party reveals nothing, but nobody can know this at publication, so the duty asks for all $`N`$ reports.

## 2. The theorems

**Theorem 1 (static corruption).** Under the premises of [Theorem 2 of the base](rime-wider.md#5-unforgeability-on-a-ramp) on the parameter set and its table, and with its $`\varepsilon_A`$, $`\varepsilon_1`$, $`\Lambda_{\rm s}`$, $`\varepsilon_{\rm core}`$ and $`Y`$,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + R\big(\varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\big),
```

```math
\varepsilon_{\rm once} = Rh_0\big(\mathsf{Adv}_{\rm CCA} + 2^{-174}\big) + (Rm + 3)Q_h2^{-256} + (RN)^22^{-256} + RQ_c^22^{-385} + 3Q_h^22^{-513} .
```

CCA is for ML-KEM-1024 with one challenge, one decapsulation for each Load and one for each ciphertext that a run takes. If honest parties load no record but the dealer's, under their own numbers and on the listed seeds, and start no run, IND-CPA stands in its place, with the term for failed decapsulations taken $`R`$ times if they also load outer deals on seeds drawn for other deals. The strong win adds $`R\,\mathsf{Adv}_{\rm MSIS}`$ to the bound for the released win. Each reduction runs the adversary once, adds the trials of the base and does the work of the dealer and of honest parties, outer Loads among it. At 17 of 25 with all holder sets it can run a Load on all signer sets in [about 2<sup>41</sup> cycles](rime-wider-adaptive.md#51-keys). So $`2^{53}`$ Loads on different records add about $`2^{94}`$ cycles, less than the $`2^{81}`$ trials of $`2^{64}`$ sessions take at their cap.<sup>[proof](#3-proof-of-theorem-1); cycles [estimated](../code/calc/terms/rime_wider.py)</sup>

**Theorem 2 (quantum queries).** Take the model, the counts and $`B`$, $`s`$, $`\varepsilon_{\rm col}`$, $`\varepsilon_{\rm kem}`$ and $`\varepsilon_{\rm rp}`$ of [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates), with ML-KEM-1024 and ML-DSA-87 as fixed functions, where $`n`$ also holds the dealer's calls and one call for each move, and CCA is that of Theorem 1. Then

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + \Big(\sqrt{3n\varepsilon_{\rm open} + RZ} + x\Big)^2, \qquad Z = \varepsilon_A + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}},
```

```math
\begin{aligned}
\varepsilon_{\rm once} &= Rh_0(\mathsf{Adv}_{\rm CCA} + \varepsilon_{\rm kem}) + \varepsilon_{\rm col} + \varepsilon_{\rm hid} + (RN)^22^{-256} + RQ_c^22^{-385}, \\
\varepsilon_{\rm hid} &= B(Rh_0, 512) + 2B(R, 512) + B(2Rh_0, 256) + B_\ast + B\big(R\tbinom{h_0}{2} + R, 256\big) + B(RQ_c, 512), \\
B_\ast &= \Big(2\sqrt{DQR} + \sqrt{3nR + n_{\rm L}(n_{\rm fld} + 10)}\Big)^22^{-256} + 2^{-1000}, \\
\varepsilon_{\rm open} &= Q_c2^{-384}, \qquad x = 2\sqrt{DQ\,\varepsilon_{\rm open}} + 2\pi\sqrt{6s\,2^{-512}}\,\big(2\sqrt{DQ} + n\big),
\end{aligned}
```

with $`\varepsilon_{\rm core}`$ as there. All solvers are pointwise, and the strong win and the ending at stock ML-DSA go as there.<sup>[proof](#4-proof-of-theorem-2)</sup>

A short stream of SampleInBall at a 48-byte input adds $`Q_h2^{-425}`$, or $`(2\sqrt{DQ} + \sqrt{n})^22^{-425}`$ for quantum queries, to the terms that are paid once in all results of this section. The games with and without the cap on the stream differ only at such a call, which [Search](quantum-lift.md#52-hide-and-search) prices for quantum queries.

The lattice terms are those of a generated key, with $`R`$ deals for $`R`$ numbered views. For $`h_0 \ge \max(3, N/2)`$ and $`n_{\rm L}(n_{\rm fld} + 10) \le R(4DQ + 9n)`$ both bounds are at most those of the base and of Theorem QW at $`R_0 = R`$, with CCA read at its count here and the term for a short stream on both sides. At $`Q_s = 2^{64}`$ and $`n \ge Q_a`$ the second premise holds on all parameter sets of the specification up to $`2^{53}`$ Loads for each deal: the tightest is 17 of 25 with all holder sets, where $`K = 50`$ and $`n_{\rm fld} = \binom{24}{8} = 735{,}471`$ give $`9Q_a/(n_{\rm fld} + 10) = 2^{53.3}`$. So [the margins](../security/margins.md#variants) of a parameter set hold for its dealt keys, at one bit for each doubling of the deals. Theorem 1 does not read the second premise. In Theorem 2, $`(a + b)^2 \le 2a^2 + 2b^2`$ gives $`B_\ast \le 2B(R, 256) + 2n_{\rm L}(n_{\rm fld} + 10)2^{-256} + 2^{-1000}`$ for each count of Loads, so on these parameter sets its bound passes that of Theorem QW by at most $`n_{\rm L}2^{-235}`$.<sup>[proof](#4-proof-of-theorem-2); figures [computed](../code/calc/terms/rime_wider.py)</sup>

**Corollary 3 (adaptive corruption).** Take the four wins of [the adaptive game](rime-wider-adaptive.md#2-the-game). A corruption shows all seeds, bytes and inputs of a party, at most $`f`$ of the $`N`$ parties are corrupted over all deals, the dealer never is, and a deal is sound if no inner Load of a party outside the final set $`C`$ fails. Then [Theorem 1 there](rime-wider-adaptive.md#3-the-guess) holds on the bounds above, for classical and quantum queries, with $`R`$ for $`R_0`$.<sup>[proof](#5-adaptive-corruption-and-bound-sessions)</sup>

**Theorem 4 (bound sessions under state reset).** Take a deal with [the option](../specs/rime-wider.md#bound-sessions) on a ramp, where Commit, in place of Reveal, refuses a set outside $`\mathcal{S}`$. Add the moves and counts of [the game under cloning](resets-glaze.md#32-the-game-and-the-theorem), and read a further Load as a new process with no offer and no state. An offer or state that passes whole to another process keeps one holder. An offer counts once for each gid, and $`Q_{\rm off}`$, $`Q_c`$ and $`Q_s`$ count over all gids of a deal. Count a win only if each list of handles $`(S, \mathit{hds})`$ on which an inner process commits has a good signer. Let $`\Lambda_{\rm s}`$ count $`KT^2Q_s`$ masks.<sup>[proof](#5-adaptive-corruption-and-bound-sessions)</sup>
- (a) Theorem 1 holds with no term $`RQ_c^22^{-385}`$ and with $`\varepsilon_{\rm run} = 2Q_h2^{-256} + (Q_{\rm off}^2 + Q_c^2)2^{-385} + (Q_{\rm off} + TQ_s)Q_h2^{-512}`$ beside $`\varepsilon_A`$.
- (b) Theorem 2 holds with no such term, with $`B(Q_{\rm off}, 512)`$ more in $`\varepsilon_{\rm hid}`$, $`Q_{\rm off}^22^{-385}`$ more in $`Z`$ and $`\varepsilon_{\rm open} = \max(R2^{-256}, Q_c2^{-384})`$.
- (c) Under adaptive corruption, if these good signers are never corrupted, a weak, UF-1, bound or released win has at most $`\sum_{j \le f}\binom{N}{j}`$ times the largest of these bounds.
- (d) If each such list of handles has a guard in the sense of [the lift](resets-lift-ramp.md#1-model-and-counts), [Theorem 2 there](resets-lift-ramp.md#2-the-theorems) holds with $`R`$ deals, $`\varepsilon_{\rm run}`$ of (a), $`x`$, $`Z`$ and $`\varepsilon_{\rm open}`$ of (b), and

```math
\begin{aligned}
\varepsilon^{\rm F}_{\rm once} &= RN\big(\mathsf{Adv}_{\rm CCA} + 2^{-174}\big) + \big(R(3N + n_{\rm fld} + N^2) + 3\big)Q_h2^{-256} + (RN)^22^{-256} + 3Q_h^22^{-513}, \\
e_{\rm F} &= 2\,\mathrm{Kem} + E + RN\varepsilon_{\rm kem} + (RN)^22^{-255} + e_{\rm hid} + n_{\rm L}(n_{\rm fld} + 10)2^{-256} + 4n\varepsilon_{\rm open} + 2^{-1000},
\end{aligned}
```

where [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem) is read at $`N_{\rm pair} = RN`$, $`r = 1`$ and $`\nu = 2`$, and the pairs $`(m, \kappa)`$ are $`(RN, 512)`$, twice $`(R, 512)`$, $`(Rn_{\rm fld}, 256)`$, $`(R\binom{N}{2} + R, 256)`$, $`(Q_{\rm off}, 512)`$ and $`(RQ_c, 512)`$.

**Corollary 5 (late checks).** Let wins count under every deal. If each honest $`i`$ takes at most $`n_i`$ different lists $`\mathcal{S}`$ in its inner Loads for a deal, and no new one after a failed Load, Theorems 1 and 2 hold with the factor $`\prod_i(n_i + 2)`$ on the term that $`R`$ multiplies. At 17 of 25 and $`n_i = 1`$ this is 26.9 bits beside 8 corrupt parties and 39.6 beside none.<sup>[proof](#3-proof-of-theorem-1); figures [computed](../code/calc/terms/rime_wider.py)</sup>

**Corollary 6 (lists on a generated key).** Let step 22 of key generation run (V7) on a list of signer sets that the description fixes for the party, and let all steps of a session refuse other sets. Then Theorem 2 of the base, Theorem QW, Theorem 1 on adaptive corruption, [Theorem 3 under cloning](resets-glaze.md#32-the-game-and-the-theorem) and [Theorems 1 and 2 of the lift](resets-lift-ramp.md#2-the-theorems) hold unchanged. This form is neither specified nor built.<sup>proof</sup>

*Proof.* Lemma 8 of the base forces whichever checks a run makes, and Lemma 9(a) reads the check only for a set in which the signer takes a step. Clones of a run share the description, and so one list and one result. $`\square`$

## 3. Proof of Theorem 1

Games 1 to 3 below replace those of Table 1 of the base. A call of an oracle is *foreign* for a hidden value unless the dealer or an inner process makes it for the use of this value, or a party makes it on its own seed of 64 bytes or on a key that step 2 of Game 2 hands it. In all else outer processes and runs act on strings, and their calls count as queries.

*Game 1.* Abort at a collision among salts, heads, tags, tokens, the values gid, cm, ssid, lb, $`\mathit{tr}`$ and $`\mu`$ and the digests of parcels, parameter sets and enrolments, at a late preimage in signing and at equal bytes of two Commits for one deal, as in the base. Abort if two deals draw one $`\rho`$, or if the 336 triples of bytes that ExpandA reads for a polynomial run out at a dealt $`\rho`$, which has chance under $`30\binom{336}{81}2^{-810} \lt 2^{-256}`$. A head now fixes its record up to the digests, and a gid fixes one parcel at each place.

*Game 2* has three steps.
1. Abort at a foreign call that holds an honest seed, the bytes of a deal or a key dk. An input meets at most $`Rh_0`$ such values of 64 bytes, so this costs under $`Q_h2^{-256}`$. Now all values of D and all honest ML-KEM keys are uniform draws of the game, which it makes at the start.
2. Abort if two true ciphertexts to one key are equal, and let a party that gets a true ciphertext to its key, in a Load or a run, take the dealer's shared key with no decapsulation. This differs only if two deals draw equal coins for one key, or if a true ciphertext decrypts to another message, at $`Rh_02^{-174}`$. A hybrid over the pairs $`(r, i)`$ makes these keys uniform. Its solver plants its key at the seed that deal $`r`$ lists, and sends all other ciphertexts to its oracle. In the case of IND-CPA the test of the digest leaves no other ciphertext but that of an outer deal, at the place of the party. The solver plays the dealer, so the party takes this shared key from it too. Its coins are uniform by step 1, and $`Rh_02^{-174}`$ holds a failure there, since $`R`$ counts outer deals. An outer deal that lists the seed of another deal picks among up to $`R`$ keys of the party, which gives the further factor $`R`$ on this term.
3. Refuse at the tag, with no call, each Load to which Lemma 2 gives a chance, and abort at a foreign call that holds a value of Table 1 in its field.

| Value | Labels and field | Values that an input meets |
|-|-|-|
| shared key of step 2 | parcel-pad and record-tag; either field under pair | $`Rh_0`$; $`2Rh_0`$ |
| hidden seed | piece, at its place; the first field for a hidden piece under seeds, group-key and own-key | $`R`$ |
| key of an honest group, pair or party | noise and token; mask | $`R`$; $`R\binom{h_0}{2}`$ |

**Table 1.** The hidden values of 32 bytes. A group is honest as in section 4.1 of the base.

Each input at which the dealer or an inner process reads such a value, or a string under it, holds a hidden value in the field that is tested. So until an abort these values are uniform and unseen. The pad of a true parcel is a uniform stream $`P`$, the dealer sends a uniform string $`\mathsf{c}`$ after the ciphertext, and inner Loads take their seeds from a table. Seals on such a key are draws of the game, independent of all seeds, and a Load compares with them. A pair key that a run forms on such a shared key is a draw of the game, which the run uses as a string. Step 3 changes nothing unless an abort comes or a refused Load would have passed the tag. An input has one label, so in the new game an abort has chance at most $`RmQ_h2^{-256}`$.

**Lemma 2 (Loads on a true ciphertext).** Let $`i`$ hold $`\mathsf{k}`$ seeds in deal $`r`$.<sup>proof</sup>
- (a) Take an outer Load that meets the true ciphertext of $`(r, i)`$ under its key, with room for $`\mathsf{k}'`$ seeds. If it comes after the deal, $`\mathsf{k}' \le \mathsf{k} - 2`$ and none of the first $`\mathsf{k}' + 2`$ seeds of $`i`$ is hidden, it reads no hidden seed, and at most one seal. Else it passes the test of the tag with chance at most $`2^{-255}`$.
- (b) On a given other seed of $`i`$, the true parcel passes this test under $`\mathit{hd}_r`$ and the number $`i`$ with chance under $`2^{-255}`$. So no outer process of $`i`$ has the gid and number of an inner one.

*Proof.* (a) The length of a pad is no input of its hash, so the Load reads the first $`32\mathsf{k}' + 64`$ bytes of $`P`$. Before the deal these are unread, and the last 64 meet the hash with chance $`2^{-512}`$. After it, $`P`$ begins with $`\mathsf{c}`$ plus the seeds and the tag, so the Load hashes an input $`I`$ and compares with 64 bytes $`y`$, both shifted by known strings. If $`I`$ is the input of the true tag, the Load is inner or is refused at the tag. Else take three cases.

For $`\mathsf{k}' \ge \mathsf{k} - 1`$, at least 32 bytes of $`y`$ lie in the tag or beyond it and outside $`I`$. The tag is uniform, since $`i`$ holds a hidden seed, so the chance is $`2^{-256}`$. For $`\mathsf{k}' \le \mathsf{k} - 2`$, $`y`$ covers two seeds that $`I`$ does not hold, and if one is hidden the same follows. If neither is, $`y`$ is known, and we may take that $`I`$ holds a hidden seed. By Game 1 at most one foreign call has returned $`y`$, and it equals $`I`$ with chance $`2^{-256}`$. Any other input, new or that of an unseen tag, gives $`y`$ with chance $`2^{-512}`$.

(b) The decapsulation returns the shared key of $`(r, i)`$ with chance $`2^{-256}`$. Else the pad on that seed and the head do not read $`\mathsf{c}`$, whose last 64 bytes are uniform. A gid fixes the parcel at a place, and the record of a run has another salt, by Game 1. $`\square`$

So the refusals cost $`2Q_h2^{-256} + R^2h_02^{-255}`$. Games 1 and 2 sum to $`\varepsilon_{\rm once}`$, where $`(RN)^22^{-256}`$ holds equal seeds $`\rho`$, equal coins, short streams and part (b), since $`N \ge 3`$.

*Game 3.* Split the win by its deal $`r`$, the *target*. The seed $`\rho`$ is a draw of the game, so it is exact to write the streams of ExpandA for a given uniform $`\mathbf{A}`$ at the start. For each hidden piece and each noise of an honest group draw at the deal a bit for a failure of Sample and a value given no failure, which is exact, and hand the estimates on these values to the adversary. Abort if Deal fails a draw. Let each inner Load for the target that passes its seal pass whatever its draws and checks say, and abort at once if it would have failed. These aborts lose no win, since the deal then has no key or is not sound.

**Lemma 3 (the key).** In Game 3, up to an abort:<sup>proof</sup>
- (a) All inner processes derive the same pieces, noises and keys. The strings of hidden pieces, of noises of honest groups and under the keys of honest pairs and parties are uniform, and independent of $`\mathbf{A}`$ and of all other deals.
- (b) $`\pmb{\phi}`$ is the fraction of $`\mathbf{s}^\ast + \mathbf{K}`$ and $`\mathbf{t} = \bar{\mathbf{A}}\lfloor \mathbf{s}^\ast + \mathbf{K} \rfloor`$, where $`\mathbf{s}^\ast`$ is the hidden sum of the set of $`f`$ parties to which [section 1 of the base](rime-wider.md#1-model) enlarges $`C`$, and $`\mathbf{K}`$ sums all other pieces and is independent of those in $`\mathbf{s}^\ast`$ and of $`\mathbf{A}`$. Outside signing the game reads the pieces in $`\mathbf{s}^\ast`$ only through the estimates, $`\pmb{\phi}`$, $`\mathbf{t}`$ and the aborts.
- (c) The rest of $`i`$ in $`S`$ has passed the key check whenever an inner process of $`i`$ binds a session of $`S`$ or takes a later step in it.
- (d) A session completes only among inner processes under one gid.

*Proof.* (a) They hold the dealt seeds and the salt of the head. Other deals draw under another dk and another salt. (b) This is step 3 of Deal. The head, the tags, parcels and seals of corrupt parties and all digests follow from $`\pmb{\phi}`$, $`\mathbf{t}`$, known seeds and uniform strings, and the seals of honest parties are draws of the game. (c) A process takes these steps only for sets of its list, and a state stays among inner processes. (d) ssid hashes gid, and only inner processes bind. $`\square`$

Parts (a) and (b) give what Games 4 to 11 of the base take from its Lemmas 7 and 8, and the premise of its Lemma 10. Part (c) gives Lemma 9(a) at each bit and release. An abort at a Load may now come after some sessions, and it is an event of the common history, so the Rényi steps of Games 6 and 9 keep their costs on each path. Tokens, commitments, pads and labels name their gid, and Steer, $`\mu`$ and $`\pmb{\phi}`$ follow from the head. So by (d) Rime's Lemma 2 and Games 5 to 10 hold with the counts over all gids of the deal. An outer process at an honest place acts as the adversary does when it answers for this place, and the masks toward inner processes stay hidden. Game 10 drops the aborts at Loads. The solver for SelfTargetMSIS plants $`\mathbf{t}`$ at the deal. For two signatures on one input, plant $`\mathbf{A}`$ and play all else on real secrets, as in [Rime's proof of the strong form](rime.md#67-the-strong-form). $`\square`$

The three games read the form of the key through its hidden seeds alone. So [with group estimates](rime-wider-groups.md#2-the-theorem), where $`\mathbf{s}_{C^\ast}`$ stands for the hidden sum and no fraction opens, or [with Rime's own test and key check](rime-wider-own-test.md#1-the-form-and-the-theorem), each bound that takes its key from Games 1 to 3 of the base holds for a dealt key with this $`\varepsilon_{\rm once}`$ and no $`\varepsilon_{\rm run}`$, and the same holds for Theorem 2 and Corollaries 3, 5 and 6. For [Lemma S](rime-wider-own-test.md#2-signing-with-rimes-test-on-a-rest), Game 3 and Lemma 3 (a) give (K1), part (c) gives (K2), part (b) with Lemma 9 (b) and (c) of the base gives (K3), and Deal fixes $`\mathbf{K}`$ and $`\pmb{\phi}`$ before it forms $`\mathbf{t}`$, which is (K4). In [Lemma 1 on group estimates](rime-wider-groups.md#3-the-key), $`\mathbf{t}'`$ is the image of all pieces but the hidden one, and premise P1 there gives each honest party, pair and group a hidden seed.<sup>proof</sup>

*Corollary 5.* Split the win further by the result that ends the checks of each honest party: none, a failed draw at its first inner Load past the seal, or a failed check on one of $`n_i`$ lists. Force these results, and abort where the true one differs. A process that loads has noises that did not fail, and Lemma 3(c) stands. In the proof of Theorem 2 the split comes at step 6. $`\square`$

## 4. Proof of Theorem 2

We keep the words and rules of Theorem QW. Outer processes and runs call on strings.

1. *Collisions.* The marks are the values that Game 1 lists, but for tags and tokens.
2. *Seeds and bytes.* Hide the seeds of parties under sub-seed, sub-seed-64 and run, then the bytes of deals, then the keys dk. Stop at equal $`\rho`$, a short stream of ExpandA and equal bytes of Commits, as in Game 1.
3. *ML-KEM* is step 2 of Game 2, whose solvers pass all queries on. Hide the shared keys under parcel-pad, record-tag and pair. Refuse each Load on a true ciphertext before its deal, at $`2^{-512}`$ on the unread pad, and the Loads of Lemma 2(b), which the term $`(RN)^22^{-256}`$ pays.
4. *Seeds of hidden pieces.* Refuse the other Loads to which Lemma 2 gives a chance, and count as a win that one would have passed the tag. Rename as in step 5 (iii) there, also under seeds at honest places. The game now reads no hidden seed, no private entry under seeds and no byte of a pad beyond its parcel. So put all these into $`\omega`$ in [Never shown](quantum-lift.md#57-values-that-are-never-shown), with the further win among the hits. In the first two cases of Lemma 2(a) it holds for a share of at most $`2^{-255}`$ of all $`\omega`$. In the last case a renamed $`I`$ reads an unread entry, at $`2^{-512}`$. Else fix all hidden seeds in $`I`$ but one. Over all heads, numbers, places, other fields and values $`y`$, a random table returns $`y`$ at $`\mathsf{k}' + 8`$ values of one field with chance under $`2^{64 + 1040 + 256(\mathsf{k}' - 1) - 256(\mathsf{k}' + 8)}`$, which sums to under $`2^{-1136}`$ for $`n_{\rm fld} \le 2^{64}`$. So the share is under $`(n_{\rm fld} + 9)2^{-256}`$ for each Load, which gives $`B_\ast`$ with the first refusals of step 3.
5. *Keys, tokens, openings and pads* are steps 5 (iv), 6 and 7 there for signing alone, with a list of $`Q_c`$ seeds for each stem (gid, $`i`$). A query reads one cell, so $`k = 1`$. A digest that an outer process makes has its pad in $`\Pi`$.
6. *The split* is Game 3, which acts on draws of the game and is exact against the shadow. Lemma 3 holds, steps 9 and 10 there follow with $`\mathbf{K}`$ for $`\mathbf{K}_h`$, and the solver plants $`\mathbf{t}`$ with nothing to read. $`\square`$

*The comparison.* The count $`n_{\rm hid}`$ of the base holds three values or more for each honest pair and five for each honest party, so $`n_{\rm hid} - m \ge 3h_0`$, and $`Q_h \ge RN`$. The surplus $`3Rh_0Q_h2^{-256}`$ covers $`3Q_h2^{-256}`$ and $`(RN)^22^{-257}`$. In Theorem 2 the premise on $`n_{\rm L}`$ gives $`B_\ast \le 4B(R, 256) + 2^{-1000}`$, and $`B(Rh_0^2, 256) \ge 9B(R, 256)`$ covers the excess with $`2B(R, 512)`$. $`\square`$

## 5. Adaptive corruption and bound sessions

*Corollary 3.* The adversary $`\mathcal{A}_K`$ of that proof corrupts $`K \supseteq C`$ at the start, draws the seeds of its members, names their enrolments and runs their Loads and sessions by honest code. A deal that is sound for the parties outside $`C`$ is sound for those outside $`K`$, so the key counts in both games. Parts (a) and (b) use the static bounds as they stand. In part (c) $`\mathcal{A}_K`$ marks the sessions that inner processes of $`K`$ bind. The event Twin reads commitments and Reveals, each under its gid, and its terms count over all gids of the deal. $`\square`$

*Theorem 4 (a).* Take Games 1 to 3 above, with no abort at equal bytes or late preimages in signing, and with the labels gate and offer in Table 1, where an input names its pair or party and meets $`R`$ keys. A clone holds the seeds and the list $`\mathcal{S}`$ of its original, so Lemma 3 holds, where (c) reads the test at Commit. A new process holds no handle, and an Offer on repeated bytes under one name and gid counts as a second holder. Under another gid it gives another handle, and by Lemma 3(d) a complete session has all its handles under one gid. So [the proof under cloning](resets-glaze.md#33-proof) goes on from its four aborts, which give $`\varepsilon_{\rm run}`$ with no term for $`\rho`$, and it reads nothing else of key generation.

*(b)* Take steps 1 to 6 of section 4 with no stop at equal bytes of Commits. In step 5 make the changes for signing in items 2 and 3 of [the proof of Theorem 1 of the lift](resets-lift-ramp.md#3-proof-of-theorem-1). In step 6 add the aborts at forks and the stop at equal handles of its item 5, and go on as in its item 6. Each group has one key for each deal, so $`R`$ stands for $`R_1`$.

*(c)* This is part 3 of [Lemma G](adaptive-tools.md#3-guessing-the-set), with $`K = C`$.

*(d)* Take Games 1 and 2 as in (a), or steps 1 to 5 as in (b), with the changes of [section 4 of the lift](resets-lift-ramp.md#4-steps-under-falls-taken-once), for all parties that are not yet corrupted, with *hidden* read as not yet exposed. Seeds, the bytes of deals and the keys dk come first, and the last two are never exposed. A true ciphertext is exposed when its receiver is corrupted. [Lemma N0](adaptive-tools.md#5-keys-that-are-hidden-until-a-holder-falls) with $`n_{ct} = RN`$ and $`\nu = 2`$, or Theorem K1, puts its key under a symbol, and at the exposure the game sets the pad to fit the seeds and a uniform tag, and shows the seals as drawn. All fields for seeds count, so an input meets $`Rn_{\rm fld}`$ of them. By the premises on the parameter set a party that is not corrupted holds a seed that is not exposed, so Lemma 2 holds at the time of each Load.

Against quantum queries count as a win that a refused Load would have passed the tag, and bound it in the game that hides. There an $`I`$ with the symbol of a seed that is not exposed reads an unread entry. If $`I`$ holds no such seed, $`y`$ covers one or the tag, at $`2^{-255}`$. For any other $`I`$ count the preimages of $`y`$ as in step 4 of section 4, over addresses with $`2^{256} + R`$ strings and symbols in each field. For $`Rn_{\rm fld} \lt 2^{256}`$ this adds under 3 bits to the exponent, so the share stands.

Lemma 1(c) of the lift reads gates alone. In [section 5 there](resets-lift-ramp.md#5-proof-of-theorem-2) Game 3 above, for the parties outside $`K`$, takes the place of the paragraph on key generation, and members of $`K`$ load on values that the game holds. $`\square`$

## 6. What each rule is for

| | Rule | Kept by | Without it |
|-|-|-|-|
| 1 | The dealer is honest, its bytes are secret, and it forgets | the caller | its bytes give the key |
| 2 | dk hashes the parameter set and the enrolments | specification and crate | bytes that serve again put hidden seeds into parcels of corrupt parties on another parameter set, and repeat the seeds under a second head on another list |
| 3 | The dealer's enrolments hold each honest key at its place | the caller; Load compares the origin with the party's enrolments, and does not look for the own one among them | a place that lists a key of the adversary is corrupt |
| 4 | The group publishes the key of the dealer's record, on a trusted channel | the caller | a record has no certificate, so a key of the adversary passes for the group's |
| 5 | The group publishes only after all reports | the caller | a failed check shows under a key in use, so the abort of Game 3 loses wins; Corollary 5 gives $`3^{h_0}`$ at $`n_i = 1`$ |
| 6 | One list $`\mathcal{S}`$ for each party and public key | Load, which takes all sets; with load_checking and checked_in, the caller | as for rule 5, at the factor of Corollary 5 |
| 7 | All Loads of a key run on builds that give equal values and results | the caller | a second noise on a group shows more of the pieces; a check can fail after the report |
| 8 | A process refuses sets outside its list | [the crate](../code/rime-wider/tests/refusals.rs) | a rest can exceed the bound of Lemma 9(a), and then [the rate of accept bits reads it](all-live.md#4-five-lemmas-on-the-new-parts) |
| 9 | The tag covers all seeds | specification and crate | with the seal dropped too, a record that lists a changed parcel loads hidden seeds beside seeds of the adversary's choice, and [key checks then read the hidden part of a rest](resets-lift-ramp.md#7-a-later-fall)<sup>[measured on a model](../code/calc/security/resets-lift-ramp-verdicts.py) of generated keys</sup> |
| 10 | The tag names the head | specification and crate | with the seal dropped too, at a host that takes the parameter set from the record, a key for bound sessions loads under a plain record, where [clones give the key](../specs/rime-wider.md#8-what-the-caller-must-ensure) |
| 11 | Approvals and states are kept with their record, and an approval takes its gid from the Load on its own deal | the caller; the crate compares gid on states | a record that repeats the public key gathers approvals for the true key, and so does [a group that publishes the dealer's gid as its own](second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from) |
| 12 | The seal names gid | specification and crate | the true parcel loads under each record with the true head, so an approval for such a gid is an approval under the key. Only the last claim of Lemma 1 reads the seal, and it holds with no seal if hosts approve under no other gid of a record with this public key |
| 13 | Deals and Loads are counted | the caller | a cheater that withholds its report picks among keys, at the factor $`R`$; each Load is one more try at a tag or a seal |

**Table 2.** The rules. We know no attack from a failed check that shows (rules 5 and 6). Rules 8 to 10 rest on the places that they link, and the others follow from the steps of Deal, Load and a session.<sup>proof</sup> At 7 of 10 the bytes of a dealer gave a forgery, and a second record with the true public key gave a signature on approvals that were filed by this key.<sup>[measured](../code/experiments/attacks-earned/tests/ramp_reads.rs)</sup>

## 7. Limits

- *The key stays with the dealer* until the dealer has forgotten its bytes, and the protocol has no step that attests to this.
- *The list caps who can sign.* If each party checks a key on one set, the key signs for that set and no other; a key for any 17 of 25 needs the check on all sets. The runs at 17 of 25 behind [182 kB](../benchmarks/designs/rime-majority.md#t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set) and [362 kB](../benchmarks/designs/rime-majority.md#t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used) follow the steps of Theorem 1 on fixed test seeds: each party loads once, on one set, and the deal is aborted on failure.
- *The timing of a party that holds on to its pieces* comes from [a benchmark](../code/rime-wider/benches/rows.rs) that loads the key of the first run on a second set and reruns the same sessions on identical bytes, a scenario that is not part of the game.
- *Time and faults* are absent from the game, apart from [the test at which a Load refuses](order-of-tests.md#3-dealt-keys). [The forms with veils](rime-wider-adaptive.md#5-the-late-binding-form), which have no dealer, are absent from it too.

## Credit

Rime is structured like the scheme of Borin, Celi, del Pino, Espitau, Niot and Prest ([ePrint 2025/1166](https://eprint.iacr.org/2025/1166)), which continued as [Mithril](https://eprint.iacr.org/2026/013).

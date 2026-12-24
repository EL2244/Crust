# Seeds and timelocks: short arguments and other forms

The short arguments behind those claims of [seeds](../ideas/seeds/seeds.md), [Varve](../ideas/seeds/varve.md), [the rival forms of the seed](../ideas/seeds/seed-forms.md), [timelocks](../ideas/seeds/timelocks.md) and [Varve keys](../ideas/seeds/varve-keys.md) that lack a separate file are collected here. The forms that the seed and the timelock key can take are also specified here. Varve is the main design that relies on these arguments. Longer bounds appear in [lower bounds](lower-bounds/seeds.md).

Unless a section states otherwise, $`N = 3f + 1`$, $`T = 2f + 1`$, corruption is static and hashes are classical random oracles. Symbols are local to each section. In the sections on ML-KEM keys, $`\mathbf{A}`$, $`\mathbf{s}`$, $`\mathbf{e}`$, $`\mathbf{t}`$ and $`\mathbf{u}`$ are as in FIPS 203. Each figure links the script that produces it, usually [one script](../code/calc/seeds/numbers.py). Every argument carries a mark: proof, sketch or attack. A section without a mark only describes a form. Bounds and attacks define no protocol steps. [Tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) specify two kinds of form, namely the forms in use and each rival form in which a missing test is known to reveal a seed or a key. [A later section](#what-dropped-rules-give-away) lists what each dropped rule reveals. The remaining forms are described without tables.

## Bounds on seeds

### Release point

*Proof.* Suppose any $`T`$ passing votes of one kind assemble into a certificate that gives the seed. Before the network is timely the adversary controls timeouts, so the first $`f + 1`$ honest votes of the view can be of one kind. With its own $`f`$ votes it assembles a certificate. So no seed stays hidden past $`f + 1`$ honest votes.

Now let the leader be corrupt, and let the seed open at $`j`$ honest votes. An honest party casts one notarize vote a view, and none after it has nullified. If $`j \le f`$, the leader collects $`j`$ votes on one block, reads the seed and sends any new block to the other $`2f + 1 - j \ge f + 1`$ honest parties. With $`f`$ corrupt votes it is notarized. If $`j = f + 1`$, a block sent after the opening gets at most $`f`$ honest votes and fails. The leader can then choose only among blocks that already hold an honest vote, at most $`f + 1`$ of them, and a nullification. We play both moves at $`N = 4`$ and 25, the second with the choice among $`f + 1`$ blocks.<sup>[measured](../code/calc/security/attacks-seed-leaders.py)</sup>

### Independent keys

*[Proof](lower-bounds/own-keys.md#1-own-keys-cannot-agree).* Let each party have one value a view from its own independently generated key. Let honest values be independent given public data, let a vote read no message of its view, and let anyone compute the seed from the votes. Split the parties into four blocks of at most $`f`$, and let $`\delta`$ sum the chances that leaving out one block changes the seed. A second draw of the values gives the seed but for $`2\delta`$, and, in the mean over public data, the Efron-Stein inequality gives a block that moves the chance of an event by $`\mathrm{Var}/8`$ or more in one direction, where $`\mathrm{Var}`$ is the variance of its indicator given public data. The draw is cheap for hashed secrets whose calls name the party and a position, and uniform strings serve for outputs that stay pseudorandom beside the keys of all other parties, as those of a VRF, if the rule reads only these. With algebra, or with values that others deal to a party under its key, the draw can be hard. The bound is not unconditional. At $`N = 4`$, any three parties with BLS keys $`x_i`$ compute $`e(H(u), g)`$ raised to the second elementary symmetric polynomial of all four keys. It stays hidden until two honest values, under bilinear Diffie-Hellman; here the second draw is a discrete logarithm. For general $`f`$ this trick needs an $`(f+1)`$-linear map.

*Tickets.* Let the next leader hold the lowest ticket in the block. A corrupt proposer keeps all corrupt tickets and drops $`f`$ honest ones. So a run of corrupt leaders ends only when the $`f + 1`$ lowest tickets are all honest, with chance $`\binom{T}{f+1} / \binom{N}{f+1}`$. The mean run is 84 views at $`N = 25`$,<sup>[computed](../code/calc/seeds/numbers.py)</sup> and 82 views over 1,500 played runs.<sup>[measured](../code/calc/security/attacks-seed-leaders.py)</sup> *Chained reveals.* Only corrupt leaders after the last honest reveal can steer the seed, each by including or withholding. If the next leader is drawn at once, their best run is the longest path in a branching tree with two children, each corrupt with chance $`f/N`$. This raises their share from 0.33 to 0.449 at $`N = 100`$,<sup>[computed](../code/calc/seeds/numbers.py)</sup> and to 0.451 over 60,000 played views.<sup>[measured](../code/calc/security/attacks-seed-leaders.py)</sup>

### The linear model

The next two sections use linear sharings checked by hashes. The coins form a uniform vector over a large field, and a *value* is a linear function of it. $`\Pi`$ spans the public values, $`K_i`$ the values that party $`i`$ knows, and $`F_i \subseteq K_i`$ those in its vote. A *pin* is a hash of values that its maker knew, and a signature on values counts as a pin of its signer. A verifier recomputes pinned values linearly from a certificate and $`\Pi`$. The seed hashes a value $`\chi`$. Secrecy says that $`\chi \notin \Pi + \sum_{C} K_i + \sum_{R} F_i`$ for the corrupt parties $`C`$ and $`f`$ honest voters $`R`$.

*Forwarder lemma (proof).* Let $`\Lambda`$ span the pinned values that a certificate's check recomputes. Then $`\chi \in \Pi + \Lambda`$. Otherwise some shift of the coins kills $`\Pi`$ and $`\Lambda`$ and moves $`\chi`$, and anyone who forwards the certificate can add it unseen.

### Certificate size

*Proof.* Let dealers form a committee of their own, of which $`f`$ may be corrupt beside $`f`$ holders. Holders pin only values in $`\Pi + F_i`$, and dealers pin what they dealt. A certificate of the quorum $`S`$ holds values in $`\Pi + \sum_S F_i`$, and its check recomputes pins of its signers and of dealers. Take pinned values that form a basis of $`\Lambda`$ modulo $`\Pi`$. The certificate has at least as many values as this basis.

The basis has $`2f + 1`$ makers among holders or $`f + 1`$ among dealers. Otherwise corrupt those dealers and $`f`$ of those holders and let the others vote: all of $`\Lambda`$ is known, and so is $`\chi`$. So a certificate has $`f + 1`$ values at least, and $`2f + 1`$ if no dealer's pin is checked. Now let votes have $`w \le f`$ values, and suppose at most $`2f`$ holders are makers. Pick $`x \in S`$ that is no maker, and put $`A = S \setminus \lbrace x \rbrace`$. Modulo $`\Pi + \sum_A F_i`$ the space $`\Lambda`$ has dimension at most $`w`$ and is spanned by dealers' pins, so by those of at most $`f`$ dealers. Corrupt them and $`f`$ parties of $`A`$, and let the other $`f`$ vote. Again $`\chi`$ is known. So short votes force $`2f + 1`$ values, and vote and certificate hold $`2f + 2`$ together. Signing the seed, a hash inside MPC and algebraic checks leave the model. Varve hashes a shown key into its pad, a step that this proof does not model; its certificate has this count.

### Session memories

*Proof, in the linear model and under two premises,* where what a party knows includes all that it has held and erased. (Silent) Before the set-up a party publishes only public keys. (Sealed) If corrupt parties replace their copy of each key shared with a late party by fresh coins, nobody notices until a late party speaks. Proofs over encryption break the second premise. The claim: if the set-up can finish while $`o`$ parties sleep, what $`T - o`$ others know gives the seed.

Split the parties into $`L`$ ($`o \le f`$ late ones), $`C`$ ($`f`$ parties) and $`Y`$ (the other $`T - o`$). In a first run all are honest, $`L`$ sleeps, and $`Y`$ and then $`C`$ vote in view $`u`$ at time $`t^\ast`$, which opens $`\chi`$. In a second run $`C`$ is corrupt, replaces its keys with $`L`$, sends $`L`$ nothing, otherwise behaves honestly until $`t^\ast`$, keeps its votes and falls silent. $`L`$ wakes, and $`L`$ and $`Y`$ must form a certificate. $`C`$ shows the certificate of $`C`$ and $`Y`$ to an outsider, who cannot tell the runs apart and opens $`\chi`$. By uniqueness, $`L`$ and $`Y`$ open the same $`\chi`$ from $`\Pi`$, the knowledge of $`Y`$ and new elements (keys of $`L`$ that $`Y`$ lacks, and later coins). Since $`\chi`$ does not depend on new elements, it lies in what $`Y`$ knew at $`t^\ast`$. If the values in votes are fixed when the set-up ends, $`t^\ast`$ may be that moment, for all views. At $`o = f`$, $`Y`$ has $`f + 1`$ parties. Some $`f + 1`$ disks then give every seed too, unless $`f + 1`$ parties sent values ahead to late parties and forgot them, which is what Varve's helpers do.

### No refill

*Proof.* Let fresh material count once a block of the running epoch is final. A party votes with new material if it has seen that, and with old otherwise, without waiting. Say $`T`$ old votes give no seed and $`T`$ new votes give one. Delay the news to $`f + 1`$ parties $`H_1`$, which vote old, while $`f`$ parties $`H_2`$ and $`f`$ parties $`C`$ vote new. If $`C`$ is corrupt and silent toward $`H_1`$ and $`H_2`$, it can show an outsider old votes beside those of $`H_1`$, so $`H_1`$ and $`H_2`$ must end with no seed. If instead $`f`$ parties of $`H_1`$ are corrupt and $`C`$ is slow, $`H_1`$ and $`H_2`$ see the same run, and the corrupt parties show new votes beside those of $`H_2`$ and $`C`$. Two outcomes exist, or the view never ends. Voters that wait are not covered, and a second agreement protocol whose output votes await is not ruled out.

### Hashed coin

*Attack.* Let $`\Delta`$ be a hash of the transcript, whose last input is the dealer's post. A corrupt dealer, which posts last, deals the pad and mask $`(x, r)`$ of one key, and varies a free part of its post to get coins $`\Delta_1, \dots, \Delta_{Q_h}`$. It also hashes $`Q_h`$ other keys to $`(x_j, r_j)`$. A pair with $`r_j - r + \Delta_i (x_j - x) = 0`$ gives two keys that fit with different points. A search over all pairs finds one at four small sizes, with the Hankel matrix.<sup>[measured](../code/calc/security/attacks-varve-hashed-coin.py)</sup> There are $`Q_h^2`$ pairs; count only those with $`x_j \ne x`$, each good with chance $`3329^{-21}`$. Since $`r_j`$ is uniform, and so is $`\Delta_i (x_j - x)`$ by Lemma 1 of Varve's proof, the events of distinct pairs are pairwise independent up to a factor of about $`1 + 3329^{-21}`$. So at one expected match a match exists with chance about 1/2 or more, by the second moment, and $`Q_h = 2^{122.9}`$ calls a side suffice.<sup>proof</sup> If the MAC multiplies in a field, then for $`x_j \ne x`$ a pair is good exactly if the coin equals $`(r - r_j)/(x_j - x)`$, so a table of these $`Q_h`$ values finds it in about that time and memory.<sup>proof</sup> For a Hankel matrix we know the count of calls and no such fast search. A shared coin is drawn once, which leaves $`Q_h \cdot 3329^{-21}`$.

## Bounds on timelocks

### Keys from single parties

*[Proof](lower-bounds/own-keys.md#2-a-timelock-must-reach-many-makers),* for schemes that encapsulate with fresh coins and wrap, on an ideal KEM. Every key that a reader opens was made by one party, its maker. A random set of $`f`$ opens a message whose keys have $`k`$ makers with chance about $`\binom{f}{k} / \binom{N}{k}`$ or more. For $`2^{-64}`$ this needs $`k = f + 1`$ at $`N = 10`$, 25 and 37 and $`k = 28`$ at $`N = 100`$,<sup>[computed](../code/calc/seeds/numbers.py)</sup> each a ciphertext of 1,088 bytes at ML-KEM-768. Summed keys and keys made in MPC use the KEM's algebra or code, and escape.

### Hashed KEM key

*Counting, then an assumption.* There are $`5^{2048}`$ pairs $`(\mathbf{s}, \mathbf{e})`$ in range and $`3329^{1024}`$ vectors $`\mathbf{t}`$, so a hashed ML-KEM-1024 key has a secret with chance at most $`2^{-7226}`$. At ML-KEM-768 even width 3 leaves $`2^{-3407}`$. The shortest pair has width about 14 by the Gaussian heuristic and decrypts a fifth of the bits wrongly.<sup>[computed](../code/calc/seeds/numbers.py)</sup> Averaging over many such pairs would decrypt, but finding them is inhomogeneous SIS for a matrix that comes from a hash. A key derived linearly from published samples is an announced key in another basis. Obfuscating the map from view to key removes the obstacle, so it is not unconditional.

### No healing

*Proof.* Let ciphertexts to any future view be computed from public data at time $`t^\ast`$, and decrypt in every admissible run of later protocols. An adversary that holds the state of a quorum at time $`t^\ast`$, in the sitting committee and in each later one that is listed by then, runs those protocols alone, with the stolen states as the live parties, the rest as crashed and later joiners on keys of its own. This run is admissible, so it yields keys for every ciphertext made until $`t^\ast`$. Healing needs encryption keys that change, and then a horizon or old keys kept for far views.

## Seeds prepared ahead

Each entry below states the protocol, its claim and its catch. Sizes are given in the page on [forms of the seed](../ideas/seeds/seed-forms.md). Unless marked, the claims are sketches, and a *Free fields* paragraph under a table gives the argument for uniqueness. Secrecy is argued for the low-threshold seed one view later, the table of proved share hashes and publicly verifiable dealing, and for no other entry.

**What all forms share.** A *description* holds the tag of the chain, the epoch, the form, $`N`$, the number $`V`$ of views, the numbers that a table below reads, a field of $`2^{192}`$ elements or more (or vectors of this size) with a distinct nonzero point $`x_i`$ for each place $`i`$, and for each place a signing key and an ML-KEM key. $`\mathsf{dsc}`$ is its hash. **Each hash and each signed string starts with a label of its use and $`\mathsf{dsc}`$, and names the view, the dealer and the place at which its value stands.** A *list* of dealings names $`\mathsf{dsc}`$, a party reads lists under its own $`\mathsf{dsc}`$ only, and $`D`$ is the list that counts.

A view past $`V`$ has no seed, and neither has an epoch for which no final block of the epoch before names a list (in publicly verifiable dealing, whose final blocks hold valid dealings of $`f`$ places or fewer). Votes there carry no field. After an epoch nobody owes its posts, tables or bindings, so an application keeps what its seeds need. Commitments, digests, leaves, roots and hashes of points, keys, shares and pads have 48 bytes, but for the commitments to pairs $`(P(i), R(i))`$ of [one form](#commit-check-and-open-the-absent) and of [escrowed pair keys](#escrowed-pair-keys), which have 32. Secrets travel as on [links of a dealer](../specs/definitions.md#dealt-and-imported-keys), between listed places. A refusal closes nothing: tests of posts, votes and certificates read public values, and a false value passes a test on a secret point only by a guess. A step that answers an asker from stored values answers as often as it is asked, with the same bytes, so a repeat shows nothing new.

(E) *Final blocks form one chain. An epoch ends with a last block, and a party casts and takes votes of an epoch only once it holds all final blocks of the epoch before. The views of an epoch run once. A party enters a view only on a certificate that passes Table A, or on a finalization, and within an epoch no honest party votes on view $`u + 1`$ before a certificate of $`u`$ exists.*

(S) *A complete checked sharing,* as in [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536): *it runs under a name that hashes $`\mathsf{dsc}`$ and the dealer, a digest fixes one polynomial of degree $`f`$ for each value, each honest party at which it ends under this digest holds its points, it ends under one digest at all honest parties once it ends at one, and it hides and binds as the second proof of the next section asks.* A party that is copied, or restarts without its whole state of a sharing before this has ended at all honest parties, counts among the $`f`$.

**Table A.** All seeds below. A later table gives *the test of the form* for dealings and fields.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take the description | all fields | trusted | its final chain, once for an epoch; each ML-KEM key passed the input check of FIPS 203 at registration, which also refuses a [blank](../specs/definitions.md#blank-keys) key of either kind; a party acts at the place of its keys only |
| hold own secrets | two secret keys, a lasting secret | trusted | drawn once from fresh bytes, stored, never copied |
| see blocks | final blocks | trusted | its node, under (E) |
| make a post | none | formed | stored before it leaves, and sent again as stored |
| take a post | place; all bytes | picked; tested | the signature of this place; counts, lengths and degrees are formed |
| serve | digest | picked | to anyone, until the epoch of $`\mathsf{dsc}`$ ends: a post, with its acknowledgements, that $`D`$ names, or a list that it proposes or has voted for; a block for which it voted; a table, binding or certificate that has passed at this party |
| fetch | bytes | tested | on a digest that a proposed list, $`D`$, a block or a certificate names, then as in the row of their kind; it takes each one so named, also a further one of a place |
| ask, gather, assemble | replies, votes | free | it sends what passes the row of the taker; a party also answers itself |
| name dealings, at a leader | none | formed | a list that passes its own tests as a voter |
| vote for a block that names dealings | $`\mathsf{dsc}`$ of the list | picked | the description of the next epoch, under which it holds a place; a change of committee is not covered |
| | the list | picked | distinct places in rising order with one dealing each, $`f + 1`$ of them, or $`T`$ or more under (S); it holds each one under the digest named, and each passes the test of the form; no block below this one, final or not, names a list for this $`\mathsf{dsc}`$ |
| count | none | formed | $`D`$ is the list for $`\mathsf{dsc}`$ in the first final block that names one; in an epoch that has $`D`$, all steps below follow it |
| cast a vote | kind, view, block | trusted | its engine, under (E) |
| | field | formed | for this view and $`D`$, and none past $`V`$ or with no $`D`$; it leaves in notarize and nullify votes only, whose signature covers kind, view, block, place and field; no vote if a part is missing |
| take a vote | place, kind, view; block | picked; free | a listed place; notarize with a block, or nullify with none; a view of this epoch; past $`V`$, or with no $`D`$, a vote has no field |
| | field | tested | the signature, then the test of the form at the names that $`\mathsf{dsc}`$, $`D`$, view and place give |
| take a certificate, at anyone who holds the description and all final blocks of the epoch before | votes | tested | $`T`$ distinct places on one kind, view and block, each as in the row above; where the form reads tables or bindings, the sender names for each voter the digest of the one under which its vote passed, and the taker fetches what it lacks |
| | seed | formed | the hash of view and opened values, in the order of $`D`$ |
| restart | posts, points, rows, keys, tables, bindings, certificates, marks of acknowledged posts, spent attempts and served requests, counts | formed | its store, filed under $`\mathsf{dsc}`$ and the digest of the dealing; coins live in memory only, unless they hash a lasting secret with all names above |

### Low-threshold seed

All parties deal random sharings of degree $`f`$, and a Vandermonde extraction gives one unknown value a view. For this the agreed list $`D`$ names $`T`$ or more distinct parties of the committee as dealers, with one dealing each. The extraction reads them in the order of the list and takes $`\lvert D\rvert - f`$ values at each position of the batch, and a fixed map gives each value to one view of the list's epoch. A dealing names committee, epoch and dealer, the list takes only dealings under its own names, and an epoch has one list and runs once. A party takes one dealing for each name, stores its points before it answers in the check, and votes for a list only if the list has this form and each dealing on it has passed at the party. A vote signs its share. A certificate is valid if its shares, of $`T`$ distinct parties, lie on one polynomial of degree $`f`$.

**Table B.** The low-threshold seed, beside Table A.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | none | formed | fresh uniform values, by (S), on a batch that gives $`V`$ values at the yield $`T - f`$ |
| take points | points | trusted | by (S); one dealing for each name; stored before it answers in the check |
| test a dealing; read its points | digest | picked | (S) has ended at this party, under the digest that the list names |
| extract | none | formed | at each position of the batch, the sums $`\sum_{d \in D} x_d^{\,l}a_d`$ for $`0 \le l \lt \lvert D\rvert - f`$, read in order, each for one view |
| take a vote | share | free | after the signature of Table A; it counts inside a certificate only |
| take a certificate | shares | tested | on one polynomial of degree $`f`$, each at the point of its signer; the value at 0 is the opened value |
| assemble | votes | tested | each passed the rows *take a vote*; the first of each place, sorted by kind, view and block; it decodes again as votes come, and what it sends passes the row above; past $`V`$, or with no $`D`$, it takes $`T`$ votes |
| draw for view $`u \lt V`$, one view later | certificate | tested | one of view $`u + 1`$ of this epoch |

*Proof of uniqueness, given checked dealings on one agreed list* ((S) and the rows on $`D`$)*:* a degree check puts all honest shares on one polynomial of degree $`f`$. Then $`f + 1`$ signers are honest, and their shares fix it, whatever the free shares are. With $`w \le f`$ false shares among $`T + w`$, decoding succeeds, since $`T + w - (f + 1) \ge 2w`$. *Catch:* $`f`$ corrupt shares and one honest share give the value, from one honest vote or disk in plays at $`f = 1`$ and 2,<sup>[measured](../code/calc/security/attacks-seed-forms-reads.py)</sup> and a single vote has no verdict until others arrive.

*One view later (proof, given a sharing that shows cheaters only their own $`f`$ points of an honest dealing, also in check, complaints and repair, and that fixes each other dealing, from what they have seen, before the list is final).* At least $`\lvert D\rvert - f`$ dealers of the list are honest, and their columns of the extraction are invertible. Hence the extracted values are uniform and independent, given $`f`$ points of each dealing, and each serves one view. With one leader a view and no early votes, the first honest vote in view $`u + 1`$, for a view $`u`$ of the same epoch, is a notarize or nullify vote. A party casts it only after it holds a certificate or a finalization of $`u`$. So a certificate of $`u`$ exists, which has $`f + 1`$ honest votes. So the value carried in view $`u + 1`$ stays hidden until $`f + 1`$ honest parties have voted in $`u`$, which is the guarantee of BLS for view $`u`$. The last view of an epoch has no such draw. From the first notarization of the last block on, the adversary can read a draw at one honest vote and then end the epoch, so it picks between this draw and none. In plays every draw that stands is a win for it, against one in eight inside the epoch.<sup>[measured](../code/calc/security/attacks-seed-leaders.py)</sup>

### Commit, check, and open the absent

Dealers share a value polynomial $`P`$ and a mask polynomial $`R`$ of degree $`2f`$, built from degree-<i>f</i> parts so that any point can be rebuilt. Party $`i`$ posts $`H(P(i), R(i))`$. A coin $`\Delta`$ follows, and parties post $`R(i) + \Delta P(i)`$, tested on the degree-<i>f</i> parts. This hashed check of a masked share is that of [Atapoor et al., 2023](https://eprint.iacr.org/2023/992) and [Baghery, 2023](https://eprint.iacr.org/2023/1669). A false committed pair fits one $`\Delta`$ at most, and a pair found after the coin must hit a fixed hash.<sup>sketch</sup> So commitments to pairs can have 32 bytes in place of 48, here and under escrowed pair keys, whose committed keys keep 48; the sizes of both forms count them so. *Catch:* a party that misses the window has no commitment, so the others open its point. Each honest party opened lowers the release point by one, to $`9 - j`$ honest votes at $`N = 25`$ after $`j`$ are opened,<sup>[measured](../code/calc/security/attacks-seed-release-point.py)</sup> and if absent and corrupt parties together exceed $`f`$ it can fall to 1: one honest vote with 8 late parties at $`N = 25`$.<sup>[measured](../code/calc/security/attacks-seed-release-point.py)</sup>

### Escrowed pair keys

The keys that party $`i`$ shares with the dealers are Shamir shares of one secret. So any $`f + 1`$ dealers can open an absent party, and a dispute between two parties is settled by showing one committed key. Sharings are univariate of degree $`2f`$. Secrecy is not argued here. *Catch:* as above, and $`f + 1`$ dealer states kept too long open everyone.

### Dealings opened one by one

Each party derives one pad for each dealer from its 32-byte field, commits to each, and sends each to its dealer alone. A dealer lists the parties that answered, takes the polynomial through the lowest pads and posts corrections for $`f`$ others. A vote counts only if its field opens all commitments of its party. A certificate opens each of $`f + 1`$ counted dealings, rechecks all commitments, and counts a dealing that fails as empty, as [HashRand](https://eprint.iacr.org/2023/1755) does. *Claim:* one seed from collision resistance and one final chain.<sup>sketch</sup> Secrecy is not argued here. *Catch:* a dealer cannot wait for all, and each honest party off its list lowers that dealing's degree, and its release point to $`9 - j`$ honest votes at $`N = 25`$ with $`j`$ left off.<sup>[measured](../code/calc/security/attacks-seed-release-point.py)</sup> The log carries 18 kB a view at $`N = 25`$, on pads of two values.<sup>[computed](../code/calc/seeds/numbers.py)</sup>

**Table C.** Dealings opened one by one, and dealers in turn. A *try* numbers the lists of one dealer.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| answer a dealer | place, try | picked | the place at the other end of the link; a try that the description allows; no list is final yet; a field hashes its lasting secret with the view, and a pad hashes the field with both places and the try, so a repeat gets the same bytes |
| | receipt | formed | its signature on dealer, try and the commitments to these pads |
| take an answer | try; pads | picked; free | the try that it asked; one pad for each view; the dealer forms the commitments from them |
| | receipt | tested | the signature of this place, on these commitments |
| deal | none | formed | on $`n \ge T`$ answers, at degree $`n - f - 1`$; one list for a try; it erases the pads |
| test a dealing | try, list, commitments, receipts | tested | $`T`$ or more distinct places in rising order, each with its receipt for this dealer and try |
| | corrections | free | one for each view and each of the $`f`$ highest places |
| take a vote | field | tested | it opens the commitment of its place in each dealing of $`D`$ that lists it |
| open a dealing | none | formed | from $`n - f`$ listed voters; empty unless all $`n`$ commitments meet the polynomial |
| dealers in turn: order | seed | tested | $`m`$ places for each view, from a hash of the seed that the block with the list names; voters test that it is the seed of the first view of their epoch whose window holds $`f + 1`$ places, or, with no such view yet, the one that the last list named; a dealer and the places that answer it take the seed by the same test, a post names it and counts under it only, and a new seed takes a new try; readers take it from the final block |
| list | posts | picked | in place of the size in Table A: $`T`$ or more distinct places, each for the views of its turns |
| window | certificates of its views | tested | as in Table A; the shortest run of views up to this one, or back to view 1, with dealings of $`f + 1`$ distinct places of $`D`$ |

*Free fields.* Commitments fix all pads. So corrections decide only whether the listed points lie on one polynomial, before any vote and alike for all quorums, and those of an honest dealer do. A read of a dealer's keys gives its dealing until each listed place has seen $`D`$. With pads kept, one late read gives the seed, in 4 of 4 plays.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup>

### Dealers in turn

As above, but only $`m`$ parties deal each view, and a seed hashes the shortest recent window with $`f + 1`$ distinct dealers. The seed is unique by the argument under Table C.<sup>sketch</sup> [HydRand](https://eprint.iacr.org/2018/319) also rotates its dealers. *Catch:* if all $`m`$ dealers of the latest view are corrupt, the seed is known early. For an order that nobody chose this has chance $`\binom{f}{m} / \binom{N}{m}`$: 9% at $`m = 2`$ and $`10^{-6}`$ at $`m = 8`$, for $`N = 25`$.<sup>[computed](../code/calc/seeds/numbers.py)</sup> A list cannot wait for all and can leave out $`f`$ honest places, which raises the chance to $`\binom{2f}{m} / \binom{N}{m}`$, or 40% and 1.2%.<sup>[computed](../code/calc/variants/seed_forms_inputs.py)</sup> The network picks these places after the order is known, so it can aim at any one view if $`m \le f`$, as 4 of 4 plays on the first view with $`m = f`$ show.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> The first order comes from the description, where cheaters can choose it, and a network that holds back the first views until the dealings have ended keeps this seed for each later epoch. A view whose window holds $`f`$ places or fewer has a seed that cheaters can set, or pick among lists and tries where they hold the $`f`$ highest places.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> Table C holds the rows.

### Table of proved share hashes

Dealers encrypt sharings of degree $`2f`$ to listed ML-KEM keys and prove them correct. Each signs its dealing, whose proof names dealer and epoch, and a final block names the dealings of $`f + 1`$ distinct parties. Each party publishes hashes of its combined shares, with a zero-knowledge proof against the dealings. *Claim:* release at $`f + 1`$ honest votes under any schedule, once the counted dealers have erased, by the steps of the [next entry](#publicly-verifiable-dealing), where the proofs of honest tables are simulated too and a summed share shows only through its hash until its vote.<sup>sketch</sup> The seed is unique by the argument under Table D.<sup>sketch</sup> *Catch:* a late party's votes wait until its table arrives, and every party proves. Table D holds its rows.

### Publicly verifiable dealing

Each dealer encapsulates to every listed key, derives hash chains from the shared keys, and proves in zero knowledge that the pads under the chain links, with public corrections, lie on one polynomial of degree $`2f`$. Dealings are signed by their dealers, and both the chains and the proof name dealer and epoch. On the chain, the first valid dealings of $`f + 1`$ distinct parties count. A vote presents one link per counted dealer, checked by hashing it to the anchor of this dealer and voter the number of times its view fixes. In view $`u`$ that number is $`u`$, hence a link determines only the links of earlier views, which (E) has opened. Because no receiver acts in the set-up, no party is left out. *Claim:* release at $`f + 1`$ honest votes under any schedule, once the counted dealers have erased. Among the counted dealers one is honest. The values of the others are extracted from their proofs, its own proof is simulated, and its shared keys toward honest places are replaced by uniform ones, at one term for ML-KEM each and terms for failed decapsulations and guessed links. Which honest dealer counts is settled only after it posts, so these steps are taken for all $`2f + 1`$ honest dealers, or for a guessed one at a factor $`2f + 1`$. Either way ML-KEM enters $`(2f + 1)^2`$ times in each epoch, 289 times or 8.2 bits at $`N = 25`$.<sup>[computed](../code/calc/terms/seed_forms.py)</sup> After this replacement, a correction at an honest place lies under an unread pad, and the point at that place stays hidden until the place votes in the view, or in a later one, which by (E) comes after a certificate. Hence $`f`$ corrupt points and $`f`$ votes leave its value at degree $`2f`$ uniform, and the seed along with it. One seed follows from soundness and collision resistance.<sup>sketch, with the hash read as an oracle and as a circuit</sup> Lattice-based sharing of this kind appears in [Gentry, Halevi and Lyubashevsky, 2022](https://eprint.iacr.org/2021/1397). *Catch:* votes of $`f + 1`$ values, certificates of $`(f + 1)T`$ values, a proof system that evaluates ML-KEM and Keccak ([rung 4b](../ideas/ground/assumptions.md)), and counted dealers who jointly know the seeds until they erase.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup>

**Table D.** Publicly verifiable dealing, the table of proved share hashes and the [summed key](#summed-key). Proofs are zero-knowledge proofs of knowledge whose witnesses can be extracted without rewinding, also beside simulated proofs: while the key of an honest place is the challenge, the argument takes its shared keys in dealings of cheaters from their witnesses as the run goes on.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | keys of all places | formed | from the description; fresh coins for each place and for the proof, erased with keys, links and shares once the post is stored |
| test a dealing | ciphertexts, anchors, corrections or masked shares, proof | tested | one ciphertext for each place; the proof, on a statement that the tester forms from $`\mathsf{dsc}`$, the signer as dealer, the listed keys, the degree $`2f`$ and these bytes; for each place the witness holds the 32 bytes whose stock encapsulation gives its ciphertext and shared key |
| put dealings in a block, vote for it | posts | tested | in publicly verifiable dealing: whole in the block, each as in *take a post* and the row above |
| count, in publicly verifiable dealing | none | formed | in place of the rows on the list: the first valid dealings of $`f + 1`$ distinct places in final blocks of the epoch before |
| read a dealing | ciphertext | picked | its own, in a dealing of $`D`$; it takes these 32 bytes from the decryption inside Decaps; the shared key enters hashes only |
| take a vote | $`f + 1`$ links | tested | $`u`$ hashes, each naming dealer, voter and position, lead to the anchor of this dealer and voter; pad and point are formed |
| post a table of hashes | none | formed | one hash for each view, of the sum of its shares over $`D`$; fresh coins for the proof |
| take a table | hashes, proof | tested | the proof, on a statement that the tester forms from $`D`$, the signer, its listed key and these hashes; for each dealing the witness holds the 32 bytes whose stock encapsulation under this key gives the ciphertext and the shared key, so the key of implicit rejection is no witness |
| take a vote, with a table | share | tested | it meets the hash at the place of this view in a table of this voter; with no table yet, the vote waits |
| open | none | formed | the value at 0 of the polynomial of degree $`2f`$ through the $`T`$ points, each at the place of its voter, for each dealing of $`D`$, or once on the summed shares |
| summed key: deal, test a dealing | matrix | formed | a hash of $`\mathsf{dsc}`$ |
| test a dealing | public part for each view | tested | the same proof, which derives it from the value of this dealer and view |
| seal | message, label, epoch, view | trusted | its caller; the target passes step 2 of [Varve keys](../specs/varve-keys.md#3-sealing), on its own description and final chain; steps 3 and 4 with the transform of FIPS 203 on the ring of this form, and $`\mathsf{dsc}`$ for $`\mathsf{sid}`$ |
| | key | formed | the sum of the parts of $`D`$ for this view |
| open a message | epoch, view, label, sealed bytes | free | steps 4 and 5 of [opening](../specs/varve-keys.md#4-opening), on the ring of this form, with a seed of rejection that hashes $`\mathsf{dsc}`$, view and secret |
| | secret | formed | from the values that a certificate of this view opens, so all readers give one verdict; no verdict without one |

*Free fields.* The verdict at a reader is a function of the sealed object and the secret. Beyond these, the only free choices are a dealer's own values and the time at which it posts. One place of $`D`$ is honest, and a proof of knowledge made under another dealer's name cannot read its values. Over a field of characteristic 2, a copied dealing would cancel them in a sum: when the dealer is dropped from proof and hashes, a copy wins in 4 of 4 plays with a table, and in 4 of 4 for links on a sum.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> Uniqueness of the seed hinges on collisions. A corrupt dealer and voter find two 32-byte links under one anchor in roughly $`2^{128}`$ calls, so reaching the level of 48-byte digests requires 48-byte links, and votes and certificates grow by half. Whether the summed key stays secret is an open question, and the section on [the summed key](#summed-key) explains why.

### Late binding

Dealings give each view a bivariate polynomial of degrees $`2f`$ and $`f`$, and party $`h`$ holds one column. Party $`i`$ decodes its row from $`2f + 1`$ senders at any time ([high-threshold asynchronous sharing](https://eprint.iacr.org/2019/1015) recovers a share from $`f + 1`$ points that a commitment tests). It deals a mask of its own for each view at degree $`f`$, commits to share and mask by a hash, and derives a challenge from all commitments, those to the parts of its masks among them. It then publishes mask plus challenge times share, with one polynomial $`Z`$ that sums these values over its row. $`T`$ parties test $`Z`$ on their columns and sign the values with a digest of its post. For each view a binding pins its maker's true share or nothing, by the argument under Table E.<sup>sketch</sup> *Catch:* until its binding is signed, the votes of $`i`$ can be neither accepted nor refused, and columns must be kept, so $`f + 1`$ disks open all seeds, as plays at $`f = 1`$ and 2 show.<sup>[measured](../code/calc/security/attacks-seed-forms-reads.py)</sup>

**Table E.** Late binding. $`F_u(X, Y)`$ serves view $`u`$, and $`M_u(Y)`$ is a mask of party $`i`$, over an extension field that holds the challenges and has $`2^{192}V\binom{T}{f+1}`$ elements or more.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal, take points, test a dealing, extract | points | as the base | these four rows of Table B, and none of its others, on a batch that gives $`VT`$ values at the yield $`T - f`$; $`T`$ extracted sharings are the coefficients of $`X^0, \dots, X^{2f}`$ in $`F_u`$, each once |
| send points of a row | asker $`i`$ | picked | the place at the other end of the link; it gets $`F_u(i, h)`$ |
| take the row | points | tested | one vector from each sender, at the place at the other end of the link; one set of $`2f + 1`$ senders lies on polynomials of degree $`f`$ for all views |
| bind | none | formed | for all $`V`$ views at once; masks hash its lasting secret, $`D`$ and the view; $`c_u`$ hashes $`F_u(i, 0)`$ and $`M_u(0)`$; $`\Delta`$ hashes $`D`$, $`i`$, all $`c_u`$ and a digest of the part $`(M_u(h))_u`$ for each $`h`$; $`\chi_u = M_u(0) + \Delta F_u(i, 0)`$; weights $`w_u`$ hash $`\Delta`$, all $`c_u`$ and $`\chi_u`$ and the digests; $`Z = \sum_u w_u(M_u + \Delta F_u(i, \cdot))`$; its post, as in Table A, holds all $`c_u`$ and $`\chi_u`$, the digests and $`Z`$ |
| sign a binding, at $`h`$ | $`c_u`$, $`\chi_u`$, digests | free | under the signature of $`i`$; $`\Delta`$ and $`w_u`$ are formed |
| | its part | tested | from $`i`$, on the digest at its place |
| | $`Z`$ | tested | under the same signature; degree $`f`$; $`Z(0) = \sum_u w_u\chi_u`$; $`Z(h)`$ equals the sum over its part and its column |
| | signed string | formed | $`D`$, $`i`$, $`\Delta`$, all $`c_u`$ and $`\chi_u`$, and the digest of the post that passed, without its signature, which holds $`Z`$ and the digests of the parts |
| | a repeat, another binding | free | it tests and signs each time, and stores nothing |
| send a binding | signatures | tested | as in the next row, on the string that its stored post gives; stored, and sent to all places |
| take a binding | $`i`$, $`\Delta`$, $`c_u`$, $`\chi_u`$, digest of the post, signatures | tested | $`T`$ distinct places, on the string of $`D`$ and these values; a certificate names a binding by a hash of these values without the signatures; no step fetches the post |
| take a vote | share $`s`$ | tested | $`s`$ and $`\chi_u - \Delta s`$ meet $`c_u`$ in a binding of this voter; with no binding yet, the vote waits |
| open | none | formed | the value at 0 of the polynomial of degree $`2f`$ through the $`T`$ shares, each at the place of its voter |

*Free fields.* Digests fix the parts before $`\Delta`$ and before the weights. The $`f + 1`$ honest signers of a binding tested one post, since they signed its digest, and their points fix its $`Z`$. So a false share passes for one $`\Delta`$, and false $`\chi_u`$ for few weights, for each view, each set of $`f + 1`$ honest places and each hash call. If the weights leave out the digests, a cheater hashes weights for $`V(f + 1)`$ values of $`\Delta`$ first and fits its parts to all of them; with constant masks on $`V`$ values it won 4 of 4 plays in $`2^{16}`$ elements.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> If $`Z`$ is not signed, a cheater shows $`f`$ signers at a time a $`Z`$ of their own, through their true points and a false value at 0, and binds any share, in 4 of 4 plays.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> Masks of different parties are independent. On one polynomial of degrees $`2f`$ and $`f`$ they would show $`f`$ sums on $`F_u`$, and the seed shows at one honest vote in 4 of 4 plays.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> A cheater may bind many times. For each view a binding pins its true share or nothing.

### Dealings that can be rerun

A dealer expands a 32-byte value into points of degree $`2f`$ and help points of degree $`f`$, and publishes a hash of each. An opener interpolates a candidate from points of distinct parties that meet their hashes, one more than their degree, reruns the expansion, and counts the dealing as empty on any mismatch. A verdict of empty goes with these points. Rebuilding keys from hashed shares is from [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536), and the empty dealing from [HashRand](https://eprint.iacr.org/2023/1755). A late party rebuilds its key from $`f + 1`$ shares. If the key fails, shares of $`f + 1`$ distinct holders that meet the dealer's signed hashes at their places convict it, and only then holders send help points. *Claim:* one seed from collision resistance and one final chain, argued under Table F.<sup>sketch</sup> *Catch:* a table of 29 kB a view at $`N = 25`$, with a head of 32 bytes for each dealer,<sup>[computed](../code/calc/seeds/numbers.py)</sup> long votes, and $`f + 1`$ disks open all, as plays at $`f = 1`$ and 2 show.<sup>[measured](../code/calc/security/attacks-seed-forms-reads.py)</sup>

**Table F.** Dealings that can be rerun. $`k_j`$ is the key of place $`j`$ in one dealing. Hashes bind the field of a vote, so here its signature leaves the field out, and a short certificate can drop it.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | none | formed | a fresh value for each view, and its expansion; a fresh $`k_j`$, shared at degree $`f`$; hashes of points, help points, keys and shares; points under pads that hash $`k_j`$ and the view; the parts of all places are stored with the post, sent again as stored, and erased once $`D`$ is final or the epoch before has ended |
| acknowledge | $`k_j`$, help points, its share of each of the $`N`$ keys | tested | each meets its hash in the signed post, and so does each point under $`k_j`$; stored first; one post for a dealer, acknowledged again at a repeat |
| test a dealing | acknowledgements | tested | $`T`$ distinct places, on dealer and digest of the post |
| send a share of $`k_j`$ | asker $`j`$, dealer | picked | the place at the other end of the link; a dealing of $`D`$ |
| rebuild $`k_j`$ | shares | tested | $`f + 1`$ distinct holders, on the hashes for $`j`$ at their places; it shows them only if the key or a point under it misses its hash |
| convict, send help points | dealer, place $`j`$ | picked | a dealing of $`D`$; a listed place |
| | shares | tested | as in the row above, on the post that $`D`$ names, and the holder finds the miss itself; help points of this dealing only, at each repeat |
| take help points | points for all views | tested | $`f + 1`$ distinct holders, on the hashes at their places; they stand for its points in its votes |
| take a vote | for each dealing of $`D`$ its point, or $`f + 1`$ help points | tested | the hashes for this dealing, view and kind, at the place of the voter, or of $`f + 1`$ distinct holders |
| open a dealing | none | formed | from $`T`$ points or $`f + 1`$ help points; empty unless the rerun gives the hashes of all points and help points of the view |
| take a short certificate | kind, view, block, signatures | tested | as in Table A; a view up to $`V`$ |
| | for each dealing of $`D`$ a value | tested | the rerun gives these hashes, for this dealing and view |
| | or a verdict of empty | tested | $`T`$ points or $`f + 1`$ help points of distinct places, on their hashes, whose candidate fails the rerun |

*Free fields.* If some value reruns to all hashes, each point that meets its hash lies on its polynomials, so all openers find it. If none does, all find the dealing empty. Shares that meet the hashes of an honest dealer give its key, so no set of them convicts it.

### Columns in the vote

A dealer hashes all $`N^2`$ points of a polynomial of degrees $`2f`$ and $`f`$, one root a column, as in [Cheng et al., 2024](https://eprint.iacr.org/2024/1761). Its value is the constant if all points fit, and 0 otherwise. A vote carries the party's column for each of $`f + 1`$ dealers, or $`f + 1`$ points that show a miss. Columns and points count only at their places under their roots, and any $`T`$ columns then decide by recomputing all roots. All quorums read one value, by the argument under Table G.<sup>sketch</sup> *Catch:* $`(f + 1)^2`$ values a vote, and points that are kept for late parties, so $`f + 1`$ disks open all, as plays at $`f = 1`$ and 2 show.<sup>[measured](../code/calc/security/attacks-seed-forms-reads.py)</sup>

**Table G.** Columns in the vote. The column of $`j`$ is $`F(j, Y)`$, of degree $`f`$, and $`h`$ keeps the points $`F(\cdot, h)`$.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | none | formed | a fresh polynomial for each view; a leaf names both places, and trees have a fixed depth; parts as in Table F |
| acknowledge, at $`h`$ | $`N`$ points with paths for each view | tested | $`F(j, h)`$ at place $`h`$ under root $`j`$ of the signed post, for all $`j`$; stored first; one post for a dealer, as in Table F |
| test a dealing | acknowledgements | tested | as in Table F |
| send a point | asker $`j`$, dealer | picked | as in Table F; it sends $`F(j, h)`$ with its path |
| take the column | points | tested | $`f + 1`$ distinct places under root $`j`$; it keeps the column if this gives the root, and else the points |
| take a vote | for each dealing of $`D`$ a column | tested | $`f + 1`$ values, whose $`N`$ points give the root at the place of the voter, for this dealing and view |
| | or a miss | tested | a listed place, and $`f + 1`$ points at distinct places under its root for this dealing and view, whose column does not give it |
| open a dealing | none | formed | 0 at a miss; else from $`T`$ columns, and 0 unless all $`N`$ roots come out |

*Free fields.* If one polynomial gives all roots, each column that passes is its own and no miss exists. If none does, each quorum reads 0.

## Timelocks

Names, links and all rows of Table A hold here too, those on lists for Table H only, since the summed key takes the row *count* of Table D in their place. Under Tables I and J and under FHE, votes and certificates are those of [Varve](../specs/varve.md#6-votes), so a vote counts only with a passing field. The pads of Table I ride beside it and meet no test there. Votes under the other two forms of Table K carry no field. The key generation of Varve keys, under Tables I and J, keeps its state in memory only. In each form a sender takes message, label, epoch and view from its caller, and the duties of [the application](../specs/varve-keys.md#5-duties-of-the-application) stand, so a reader gets epoch, view, label and sealed bytes as one object. In place of $`y`$ the application keeps the certificate with the posts and bindings that test it (D, H), or the key (K).

### Point keys

Party $`j`$ hashes its point of the line $`X = 0`$ of the view's bivariate polynomial into an ML-KEM-1024 seed and announces the key with its view, under a root that it signs with the epoch. The sender shares its message key at degree $`f`$ over such keys of $`2f + 1`$ distinct parties for its target view. A certificate opens the line, so each reader derives all true keys and ignores what was announced. A false key spoils one slot, and $`f + 1`$ honest slots remain. All readers share one verdict, since it is a function of the sealed bytes and the line, as argued under Table H.<sup>sketch</sup> *Catch:* 27.5 kB a ciphertext at $`N = 25`$, and each party must bind its whole row.<sup>[computed](../code/calc/seeds/numbers.py)</sup>

**Table H.** Point keys, on Table E, where a share is now the whole row $`F_u(i, \cdot)`$, in bindings and in votes. Values and message key lie in a field of $`2^{256}`$ elements or more. Here $`c_u`$ hashes row and mask, $`\chi_u`$ is the polynomial $`M_u + \Delta F_u(i, \cdot)`$, and signers test $`Z = \sum_u w_u\chi_u`$ in place of the test at 0. The test on $`Z(h)`$ stays, and $`\chi_u`$ has $`f + 1`$ coefficients.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| announce | none | formed | the key seed hashes view, place and $`F_u(0, j)`$; a leaf names view and place; one root for $`D`$ |
| seal | message, label, epoch, view | trusted | its caller; the target passes step 2 of [Varve keys](../specs/varve-keys.md#3-sealing), on its own description and final chain |
| | places | picked | $`2f + 1`$ distinct places |
| | key of each | tested | its leaf names the target view and leads to a root that this place signed with $`D`$; the input check of FIPS 203 |
| | slots, head | formed | fresh coins for each slot; pad and tag hash the shared key with view, label, places, place and ciphertext; the pads of the $`f + 1`$ lowest places give the message key, and the others get corrections; the head holds these, a hash of the message key, and the message under a mask that hashes this key with view, label and places; each tag also hashes the head |
| open | line | formed | from a certificate of the view that the sealed bytes name, and no verdict without one; it gives the true key of each place |
| | epoch, view, label, places, slots, head | free | $`2f + 1`$ listed places in rising order and the formed lengths, else it refuses; a slot is good if its tag passes under the true key; it takes the $`f + 1`$ lowest good slots, and refuses if they are fewer or miss the hash in the head |

*Free fields.* The argument of Table E binds the row, point by point. Here $`Z`$ is a function of the signed $`\chi_u`$, so its place under the digest adds nothing. The verdict is a function of the sealed bytes and the line, so all readers share it. Among $`2f + 1`$ places $`f + 1`$ are honest, and the keys of the others open $`f`$ shares at degree $`f`$. Columns are kept as in late binding, so $`f + 1`$ disks give the line of every view.

### Shared coins

*An attack.* With one matrix for all parties, slots can share $`\mathbf{u}`$ and keep a 128-byte second part each. A corrupt party announces $`\mathbf{t} = c X^a`$ in coordinate $`j`$ and 0 elsewhere, with $`c \approx 3329/10`$. It passes FIPS 203's input check. The test on blank keys in Table A refuses it, but not the key with 1 in place of each 0, which adds at most 4 to the error below. Its part is $`c`$ times a rotation of the coins' coordinate $`j`$, plus the message bit times 1665 and an error of at most 106. The ten candidates for a coin in $`[-2, 2]`$ and a bit lie at least 332 apart,<sup>[computed](../code/calc/seeds/numbers.py)</sup> so each coefficient is read off. Three such keys give all coins at rank 3, and then every honest slot, in 3 of 3 runs at $`N = 25`$.<sup>[measured](../code/calc/security/attacks-timelock-shared-coins.py)</sup> [Liu, Sotiraki, Tromer and Wang (2025)](https://eprint.iacr.org/2025/1655) report attacks by crafted recipient keys on lattice multi-message encryption, and FIPS 203 (section 7.2) says that its check does not guarantee a properly produced key.

### Summed key

Each of $`f + 1`$ dealers derives a short secret and error from its part of the view's seed, and proves in zero knowledge that its public part follows from them. The key is the sum. Its secrecy is open: cheaters see an honest part before they pick theirs among hash calls, and we have no step from MLWE that bears this choice at the coins of FIPS 203. For other coins there is one. Let $`(\mathbf{s}_c, \mathbf{e}_c)`$ be the extracted sum of the cheaters' parts, $`\mathbf{t}_h`$ the rest of the key, $`\mathbf{u} = \mathbf{A}^\top\mathbf{y} + \mathbf{e}_1`$ and $`e_2 = e' + e''`$. Simulate the proof of one honest part and make $`\mathbf{t}_h`$ uniform by MLWE. The mask on the message is $`\mathbf{t}_h^\top\mathbf{y} + e'`$ plus $`\mathbf{s}_c^\top\mathbf{u}`$ plus $`\mathbf{e}_c^\top\mathbf{y} - \mathbf{s}_c^\top\mathbf{e}_1 + e''`$: an MLWE sample under $`\mathbf{A}`$ and $`\mathbf{t}_h`$, and one hint on the coins by a matrix that is fixed before them. Theorem 1 of [Pelican](../references.md#pelican) draws this matrix apart from $`\mathbf{A}`$, but its Lemma 1 on Gaussians holds for each fixed matrix.<sup>sketch</sup> The step needs Gaussian coins above smoothing, and $`e''`$ wider than they are by about the largest singular value of $`(\mathbf{s}_c, \mathbf{e}_c)`$. Cheaters pick this value among hash calls, and the root mean square of the singular values is already 128 at $`N = 25`$ and rank 4.<sup>[computed](../code/calc/terms/seed_forms.py)</sup> The primes below leave this out. At ML-KEM-768's parameters a sum of 2, 3 or 11 keys fails with chance $`2^{-83.5}`$, $`2^{-55.5}`$ or $`2^{-12.7}`$.<sup>[computed](../code/calc/seeds/numbers.py)</sup> Our form takes the prime 32,257 (64,513 from 40 parties) at rank 4, and rank 6 for more margin. *Catch:* these are not ML-KEM's parameters (rung 3), and proofs add rung 4b. The dealers are those of a publicly verifiable dealing, and Table D holds the rows.

### Dealt bits

A coefficient that is linear in dealt values and takes $`w`$ values depends on at most $`w - 1`$ of them (Cauchy-Davenport). So take eight proved bits from eight dealers, which a later coin assigns and flips. The key fits ML-KEM-1024's format with parameter 4 and failure $`2^{-87.7}`$.<sup>[computed](../code/calc/seeds/numbers.py)</sup> *Catch:* cheaters know whole coefficients with some chance, and secrecy reduces to MLWE with binary secret and error, of which these coefficients are known.

### Key generation in MPC

ML-KEM-768's key generation has seven Keccak calls on secret inputs, 264,256 AND gates at depth 48, and 6,144 bits that move to $`\mathbb{F}_{3329}`$. With packed sharing and abort a party sends 607 kB at $`N = 25`$.<sup>[computed](../code/calc/seeds/numbers.py)</sup> The release is the 32-byte seed $`d`$ itself, so the encapsulation key is fully standard, and the seed $`z`$ of implicit rejection must come from elsewhere. *Catch:* cost, depth and abort, and packing needs all $`N`$ parties.

### Varve keys from an encrypted seed

Holders of a threshold FHE key expand an encrypted seed into $`\mathbf{s}`$ and a noise vector, open $`\lfloor q\mathbf{A}/3329 \rceil \mathbf{s} + \text{noise}`$ modulo ML-DSA's prime $`q`$, and round back to a public key with error in $`[-3, 3]`$. *Catch:* release at a quorum still needs a sharing for each view, and the form inherits the assumptions of [Graupel](../ideas/test-hidden/graupel.md).

### Boxed shares and squares by fit

*Boxed shares.* After key generation each party encrypts its degree-<i>f</i> share, shares the box key at degree $`2f`$ through pads that hash a pairwise key with owner, holder and view, and forgets it. The owner encapsulates this key to the holder. Release takes from every holder one 32-byte pad for each owner, and a reader takes $`T`$ pads for each box that it opens. A corrupt owner spoils only its own box, as argued under Table I.<sup>sketch</sup> *Squares by fit.* Each party fixes its masked squares and then proves one random combination on its degree-<i>f</i> shares. Any $`2f + 1`$ proved parties whose values fit one polynomial of degree $`2f`$ through the origin give true squares, since each party fixed its squares before the weights were drawn;<sup>sketch</sup> the error takes a union over the $`\binom{N}{f}`$ sets. The weights of [rule K4](../specs/gyre-async.md#6-the-engine) have degree $`\pi`$, from 14 for one key to 28, so the error for each hash call is at most $`\pi\binom{N}{f}`$ over the size of their field. With $`2^{256}`$ elements this is under $`2^{-231}`$ at $`N = 25`$ and $`2^{-163}`$ at $`N = 100`$. It passes $`2^{-192}`$ from $`N = 70`$ on, where this level needs $`2^{192}\pi\binom{N}{f}`$ elements.<sup>[computed](../code/calc/terms/seed_forms.py)</sup> The set is found by search up to $`N = 31`$ and with dealers' hints above. Table J holds the rows.

**Table I.** Boxed shares. Party $`i`$ owns a box for each view, and each place $`h`$, also $`i`$, holds a pad of it. This stands in place of tail and $`\mathsf{off}`$ in [Varve keys](../specs/varve-keys.md), whose other steps stay.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| make pair keys | listed keys | formed | as owner, one encapsulation on fresh coins to the listed key of each place, for this batch; the ciphertexts stand in its post, so no owner waits and no holder is late |
| take a pair key | ciphertext | picked | its own, in a post of the owner; the shared key enters hashes only, which name owner and holder, since a cheater can copy a ciphertext |
| box | share | as the base | its points of $`\mathbf{s}`$ after step 8; the post is stored before its slices of step 9 leave; a leaf holds the key alone |
| | pads, box | formed | the polynomial through the pads of the $`T`$ lowest places gives the box key, and corrections for the others; a hash of each pad; one post for all views of the batch; it then erases shares, box keys, coins and the keys of others |
| sign the keys' root | none | formed | only once its post is stored |
| release | view | trusted | its engine: with a notarize or nullify vote on this view leave its pads for each owner whose post it holds; no vote waits for a pad |
| | or a certificate | tested | of this view, under the description of its epoch, also after that epoch; it then sends its pads for each post that it holds when asked, as often as it is asked, also if it cast no vote |
| open | key of the view | as the base | step 1 of [opening](../specs/varve-keys.md#4-opening) |
| | boxes, corrections, hashes | tested | a post of an owner, as in Table A; an owner with none is skipped |
| | pads | tested | $`T`$ distinct holders, on the hashes of this owner at their places |
| | shares | free | it decodes or searches for $`f + 1`$ whose secret has all coefficients in $`[-2, 2]`$, is packed to $`y`$ and passes step 3 of [opening](../specs/varve-keys.md#4-opening); no verdict without one |

*Free fields.* A corrupt owner spoils its own box only. An honest box opens at $`T`$ pads, of which $`f + 1`$ are honest, and the key needs one such box beside $`f`$ shares. Beside false pads a reader waits for all honest holders, while the adversary reads at the certificate.

### One proved check beside a replay

*Sketch.* Consider any $`2f + 1`$ parties producing candidate squares $`g_l`$ whose errors come only from cheaters. Once there are $`T`$ echoes on one list of candidates, a hash of the list yields weights $`w_l`$ in an extension field. Party $`j`$ shows $`\sum_l w_l a_l(j)^2`$ plus a mask of degree $`2f`$ that vanishes at 0 and is built from $`f`$ sharings of degree $`f`$. It proves this value by a sumcheck whose final claims are linear in its points. These open on the degree-<i>f</i> sharings, each under a fresh shared mask, a requirement that also holds for the sumcheck's messages. With $`2f + 1`$ proved points the polynomial is fixed, no matter who sent them, and its value at 0 is compared with $`\sum_l w_l g_l`$. Consequently safety requires no premise about silent parties. On a mismatch or a timeout the batch is void and gets replayed from its seeds, as in [Varve keys](../specs/varve-keys.md). This check would take the place of the fallback in [Gyre's asynchronous engine](../specs/gyre-async.md), with which that engine sends four times the bytes of its run through kings at $`N = 25`$, before complaints.<sup>[computed](../code/calc/seeds/numbers.py)</sup>

**Table J.** One proved check, and squares by fit, in place of steps 5 and 6 of [Varve keys](../specs/varve-keys.md#2-key-generation). All other steps are those of this base. K1 to K8 and P1 to P4 are rules of [the engine](../specs/gyre-async.md#6-the-engine), and R7 is one of [its rules for all boxes](../specs/gyre-async.md#3-rules-for-all-boxes). The step is always proved, and a pad of K2 hashes the shared key of the dealing under a kind of its own, with batch, both places and index. Challenges lie in an extension of $`\mathbb{F}_{3329}`$ with $`2^{256}`$ elements or more, and the deadline of step 6 serves the take. The name of the batch stands in each string.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| extract | masks | formed | as further outputs of step 4: $`f`$ sharings for the mask of the check, and masks of a proof for each place of $`A`$, all in the order of the batch, each for one use |
| make candidates | parts | as the base | K1 to K3, or steps 5 and 6 on $`2f + 1`$ slices; each point of $`a_l^2`$ leaves under its mask |
| echo | list of candidates | free | the count of the batch, each candidate under the signature of its king or sender; it echoes one list for a batch |
| by fit: fix squares, name a list | none | formed | one post with its points of all $`a_l^2`$ under their masks; the lowest place of $`A`$ names the first posts that it holds |
| by fit: echo | posts of masked squares | picked | first posts of $`T`$ or more distinct places of $`A`$; it echoes one list for a batch |
| draw weights | echoes | tested | $`T`$ distinct places, on the list that it holds; the weights hash this list (K4) |
| show the check | none | formed | once for a batch, under the held list (K5, K8) |
| help to verify $`j`$ | its check and proof | as the base | P4 and K6: from $`j`$; one proof for each place, whole, on $`T`$ echoes and under the held list; challenges are formed with the place of $`j`$, and masks are those of $`j`$ |
| take | checks | tested | $`2f + 1`$ distinct places whose proofs stand (K7); the value at 0 is $`\sum_l w_lg_l`$ |
| by fit: take | a set, by search or hint | picked | $`2f + 1`$ distinct listed places whose proofs stand; the weighted sums of their posts less their checks have degree $`2f`$ and vanish at 0; the squares come from these posts |
| go, void, replay | signatures, seeds | as the base | step 7; *go* only after a take, on the squares taken; no seed before $`T`$ *void* signatures; the replay reads joins, dealings, statements and seeds only, and a post is named by kind and prover |
| restart | none | formed | as the base: phase key, seeds, points and marks live in memory only, so a restarted process acts no more in the phase; echoes, checks, proofs and ends are signed under the phase key |

*Free fields.* The list stands before the weights, so errors in it cancel for few weights, for each hash call. One list has $`T`$ echoes, so each mask meets one set of weights and challenges. Beside $`f`$ points of each sharing, the mask of the check is uniform among polynomials of degree $`2f`$ that vanish at 0, so checks show $`\sum_l w_la_l^2`$ only. *Catch:* the replay of the new steps is unspecified, so one cheater can void every batch without being identified.

### Lattice IBE at degree f

*Sketch.* Work in $`\mathbb{Z}_Q[X]/(X^{256} + 1)`$ with a prime $`Q = gM + 1`$, and write $`\mathsf{dec}(y) = (z, \epsilon)`$ for $`y = gz + \epsilon`$ with $`M`$ centred digits $`z`$. The master key is $`\mathbf{a}`$ from a seed and $`\mathbf{b} = g\mathbf{I} - [\mathbf{I} \mid \mathbf{a}]\mathbf{R}`$ for a short shared $`\mathbf{R}`$. A view hashes to a target $`\mathbf{u}`$ and a matrix $`\mathbf{h}`$. Encryption is K-PKE for the matrix $`[\mathbf{a} \mid \mathbf{b} \mid \mathbf{h}]`$ and key $`\mathbf{u}`$, inside a Fujisaki-Okamoto transform. To extract, parties open $`\mathbf{w} = [\mathbf{I} \mid \mathbf{a}]\mathbf{p}`$ for a joint Gaussian $`\mathbf{p}`$ and a seed for digits $`\mathbf{x}_3`$, decode $`\mathbf{u} - \mathbf{w} - \mathbf{h}\mathbf{x}_3`$ to $`\mathbf{z}`$, and run the scalar rejection test on $`\mathbf{p} + \mathbf{R}\mathbf{z}`$ ([Lyubashevsky and Wichs, 2015](https://eprint.iacr.org/2014/1027), section 3). The key is the lower half of that vector with $`\mathbf{z}`$ and the seed. The trapdoor is of the kind of [Micciancio and Peikert, 2012](https://eprint.iacr.org/2011/501), and [Phoenix](https://eprint.iacr.org/2023/446) (Jeudy, Roux-Langlois and Sanders) joins this sampler with the approximate trapdoors of Chen, Genise and Mukherjee, for signatures.

*Reduction in outline.* (1) Plant a second trapdoor in $`\mathbf{h}`$ for every view (MLWE, column by column). (2) Replace each attempt by the ideal distribution, which is symmetric in $`\mathbf{b}`$ and $`\mathbf{h}`$ (Rényi divergence). (3) Sample keys with the planted trapdoors and program the digit seed, so that $`\mathbf{R}`$ is unused. (4) Guess the target view, and make its $`\mathbf{h}`$ and then $`\mathbf{b}`$ uniform. (5) The challenge is an MLWE sample. Step (2) needs a search game, so the claim is one-wayness, and the step's factor multiplies the later ones. Beside it the loss is the number of views that can be named, as for Boneh-Franklin, the 8 columns per view of step (1), the 16 columns of step (4), and that of the transform. The factor of step (2) is that of one attempt to the power of the number of attempts under $`\mathbf{R}`$, in all views and epochs, so the widths must be set for a bound on this number. Table K allows one attempt for a final block, so a bound on blocks serves. Within it, two keys for one view show nothing on $`\mathbf{R}`$, so no counter is kept, but a mask $`\mathbf{p}`$ must serve once. Two keys can give two verdicts, so readers take the first key on the chain. Table K holds the rows.

*Parameters.* Rank 8, $`Q \approx 2^{31.5}`$, $`M = 181`$, compression to 32, 16, 16 and 5 bits, and a BCH code on the message. The ciphertext has 16,576 bytes before the 32-byte tag of Table K, and the master key 64,512.<sup>[computed](../code/calc/seeds/numbers.py)</sup> The sketch fixes no widths, so an extraction has no price. At Moulin's 22 signs a coefficient, the signs of one mask (4,096 coefficients) alone cost a party 2.8 MB at $`N = 25`$, each priced as one square of the asynchronous engine at 44 bits; products, the test, repeated attempts and a wider prime come on top.<sup>[computed](../code/calc/seeds/numbers.py)</sup> *Catch:* $`\mathbf{R}`$ has degree $`f`$ for good, so $`f + 1`$ shares of any one epoch give it, and with it every key.

### Lattice IBE at the quorum

*Sketch.* At degree $`2f`$ nothing can be multiplied. *Flooding:* each of $`T`$ dealers adds a fresh wide Gaussian $`\mathbf{p}_j`$, fixed by a commitment before the digits are known, and $`\mathbf{p} + \mathbf{R}\mathbf{z}`$ is released with no test. The seed of $`\mathbf{x}_3`$ follows the commitments, since a dealer that knows it shifts its image and gets the key of another view, in 4 of 4 plays on scalars.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup> Each key is one hint on $`\mathbf{R}`$, near the MatrixHint-MLWE of [Pelican](../references.md#pelican) (Definition 3, after [Kim et al., 2023](https://eprint.iacr.org/2023/623)), but with digits that are not drawn ahead. So the width grows with the root of the number of keys. At $`2^{48}`$ hints, rank 15 and $`Q \approx 2^{60}`$, the ciphertext has 45,856 bytes before its tag.<sup>[computed](../code/calc/seeds/numbers.py)</sup> All dealers of a key must answer, and the margin of decryption must hold for the worst parts of cheaters within the bounds; this is not priced.

*Under FHE:* the trapdoor stays encrypted, a sampler with a box test is evaluated on ciphertexts, and the accepted key is opened under a short key of the view, which votes release through pads. At rank 9 the ciphertext has 18,912 bytes before its tag, and an attempt passes with chance 0.39 if a dealer drew the trapdoor. This form has no hashed block, so a view must never get two keys. The products that guard this in Table K are not in these figures.<sup>[computed](../code/calc/seeds/numbers.py)</sup>

**Table K.** Lattice IBE. The *identity* of a view hashes the master key, the tag of the chain, the epoch and the view. It stands for $`\mathsf{dsc}`$ in the hashes that a sender forms. Openings at degree $`f`$ are those of [the asynchronous engine](../specs/gyre-async.md#5-circuits), over this ring.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| make the master key | $`\mathbf{a}`$ | formed | from a hash of $`\mathsf{dsc}`$; $`\mathbf{R}`$ and $`\mathbf{b}`$ come from the engine |
| vote for a block that names the key | master key | formed | the output of its own run; the first final block that names a key fixes it |
| | cap and its parts | formed | from the description under which the key is made; the parts sum to the cap, one for each epoch that the key serves; a copy in the block must be equal |
| prepare attempts; hand $`\mathbf{R}`$ to the next epoch | points | trusted | an ideal part of the form; an attempt is named by run and index and holds $`\mathbf{p}`$, the digit seed and the values of [the scalar test](../ideas/test-hidden/one-scalar-test.md), each for one use; attempts serve one epoch; $`\mathbf{R}`$ passed its key test; later epochs read the master key in the block that fixed it |
| seal | message, label, epoch, view | trusted | its caller; the target passes step 2 of [Varve keys](../specs/varve-keys.md#3-sealing), and under FHE it is a keyed view; flooded and under FHE, its epoch has a part of the cap; fresh secret coins; tag and mask as in steps 3 and 4, on the KEM of this form, with the identity for $`\mathsf{sid}`$ |
| | master key, $`\mathbf{u}`$, $`\mathbf{h}`$ | formed | from its own final chain and the identity |
| name a request or a key, at a leader; vote for such a block | view with the next attempt of the pool, or with a set $`S`$; key | tested | one request for a block, on a view with a certificate (under FHE, a keyed view) and no passing key below; a key passes the test of *open a message* |
| join an extraction | view | tested | a certificate of this view, as in Table A; view and attempt stand in a final block; no key of this view that passes the test below is on the chain; identity, $`\mathbf{u}`$ and $`\mathbf{h}`$ are formed |
| | attempt: mask $`\mathbf{p}`$ and digit seed | picked | unspent in its own store, and marked spent before it echoes the pair of view and attempt; a restart drops open attempts |
| | echoes | tested | $`T`$ distinct places on this pair (R7 of the engine), before any point leaves |
| open $`\mathbf{w}`$, then the seed | points | as the base | the seed opens after $`\mathbf{w}`$; $`\mathbf{z}`$ is formed and passes the public filter of the test, else the attempt ends |
| test, then release | verdict | trusted | the scalar test on shares; no point of $`\mathbf{p} + \mathbf{R}\mathbf{z}`$ leaves before a pass |
| open a message | key | tested | the first key of this view that passes, among those in final blocks: the upper half follows from $`\mathbf{u}`$, and all parts meet their bounds; no verdict without such a key |
| | epoch, view, label, sealed bytes | free | it refuses a wrong length, a failed decapsulation or a failed tag |
| flooded: hold the key | points of $`\mathbf{R}`$, pair keys | trusted | a run that gives points at degree $`2f`$ and erases those at degree $`f`$; pair keys on links between listed places, for this master key |
| flooded: commit | view | tested | a certificate of this view; view and $`S`$ stand in a final block, and it serves such a request once; its count of answers in this epoch is raised on disk first, up to $`(f + 1)/(2f + 1)`$ of the part of the cap for this epoch, since a key takes $`f + 1`$ honest answers |
| | set $`S`$ | picked | $`T`$ distinct places, its own among them; a fresh $`\mathbf{p}_j`$, in memory only |
| flooded: show the image | commitments | tested | one from each of $`S`$, signed on identity and $`S`$; its own stands; once |
| flooded: answer | images | tested | each opens its commitment; the digit seed hashes identity, $`S`$ and all images, and $`\mathbf{z}`$ is formed; one answer for $`\mathbf{p}_j`$, under pads from pair keys that cancel over $`S`$ and name identity, $`S`$ and all commitments |
| under FHE: hold the keys | key shares, pair keys, encrypted trapdoor and seed, ciphertext of each short key | trusted | a dealer, for this master key and the table that the chain fixed |
| under FHE: evaluate | view | picked | a keyed view of the plan, which has a short key under the pad of [Varve keys](../specs/varve-keys.md) |
| | ciphertexts | formed | from the master key and the identity; the coins of all attempts follow from one encrypted seed and the identity, and the first attempt that passes is the key |
| under FHE: open | ciphertext | formed | it decrypts its own evaluation only; view and $`S`$ stand in a final block, and it serves such a request once; the ciphertext of an attempt is the key under a pad that the short key of this view gives inside the evaluation, times its verdict and times one less each earlier verdict |
| | set $`S`$ | picked | $`T`$ distinct places, its own among them; each share carries its weight for $`S`$, and pads from pair keys that cancel over $`S`$ and name identity, $`S`$ and ciphertext; a request starts at the first attempt |
| | shares of others | free | $`T`$ places; an opened verdict only says which ciphertext is next, and a false one opens 0, with no pad; a false share gives a key that fails the test; each share has fresh noise and raises a count on disk, as in the flooded form |
| under FHE: read the key | fields | as the base | $`T`$ passing fields of this view give the short key, as they give the tail in step 2 of [opening](../specs/varve-keys.md#4-opening); the key under its pad passes the test of *open a message* |

*Free fields.* At a reader the verdict is a function of the sealed object and the first key. A corrupt leader or coordinator picks among views with a certificate, attempts and sets, so it can waste attempts and counts. One pair of view and attempt has $`T`$ echoes, so a mask meets one view. In the flooded form a cheater may shift its image, and the seed then gives other digits. Many such runs that are open at once are not treated. Cheaters in $`S`$ can keep their answers or send false ones unnamed, and read the key alone until a set of honest places is named. Under FHE a false share names nobody and spoils its request.

## What dropped rules give away

[A toy](../code/calc/variants/seed_forms_inputs.py) plays the moves of Table L with four places and with seven, plus ten in one row. Across its 351 rows and 1,520 plays, each move fails in every play under all rules. Fields have 61 bits, or $`2^{16}`$ elements for plays in characteristic 2. A play indicates whether a listed move succeeds against a given set of rules in this toy, with the components listed at the end of this section treated as ideal. It does not show that a form is secure.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup>

**Table L.** Moves of a lying leader or coordinator beside $`f`$ cheaters. Each worked with the rule of its row dropped, or with all rules that "with" joins dropped together. Four rules are premises or duties of the engine, and two are the ends of the rule on links. *Known* means before the release point; the rank of linear forms in hidden draws decides what the adversary's view fixes. *One late read* is the only adaptive corruption among the moves.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup>

| Table | Rule dropped | What followed |
|-|-|-|
| A, B | size of the list with the count of values; distinct dealers; links to listed places only; listed dealers with links from listed places only; $`\mathsf{dsc}`$ in dealings and in fields; labels of use; count of values; one view for a value; the dealer in the name of a sharing (at times, in characteristic 2); no vote ahead; the view of a field; the kinds of votes that carry it; the next view for a draw | a seed was known |
| | a final list in the field of a vote, against a list that a message names; the bar on a second list at voters with the count of the first, where a message names the second; no vote on a missing point; sums on $`D`$ alone; one digest in (S) with the named digest; $`T`$ votes; distinct signers; degree; signature; field, view and $`\mathsf{dsc}`$ under it; one view in a certificate; the point of the signer; the digest of a fetched post | two seeds |
| | size of the list; dealings in hand; $`\mathsf{dsc}`$ in a list; one digest in (S); votes past $`V`$ and with no list; all final blocks before a vote; decoding, on signed and on sorted votes; no share in a vote past $`V`$ or with no list, at the assembler; the tests of a leader; serving of posts, for $`D`$ and for proposed lists, of acknowledgements, tables and bindings (on C to G); tables and bindings named with a certificate; the digest of a fetched binding | a stall, or no list for the tests of a leader and for serving of proposed lists and acknowledgements |
| C | the dealer in a pad; commitments formed by the dealer; pads to the place on the link; signed posts; $`f + 1`$ dealings; $`T`$ answers with the size of a dealer's list; stored posts; the try in a pad; the view in a field; in turn, the order from a hash, the test of its seed, at voters, dealers and answering places, a full window for this seed (at times) and a list of $`T`$ | a seed was known |
| | pads are erased; no answer once a list is final | a seed, from one late read |
| | a field opens its commitments; the recheck; in turn, the order in the block, the length of the window and its certificates | two seeds |
| | $`T`$ answers; receipts, at the dealer and at voters; distinct places in a dealer's list | no list or no seed |
| D | distinct dealers; $`f + 1`$ dealings; signed posts, $`\mathsf{dsc}`$ in all names, and coins for each place; the dealer in the proof with the dealer in hashes, on a sum in characteristic 2 (for links, with the list in the seed); $`u`$ hashes; no vote ahead; the view in a mask | a seed was known |
| | coins are erased | a seed, from one late read |
| | count of hashes; test on the anchor; proof of a dealing; anchor of this dealer and voter, and degree; proof of a table; coins as its witness; a table on $`D`$; place of the view; hash of a share; a vote waits; the signer in proof with hash | two seeds |
| | the dealer in the proof | two seeds with a table, and else no seed |
| | a ciphertext for each place; listed keys, at dealer and tester; the input check; coins as the witness of a dealing; whole dealings in a block (among ten places, where voters serve no post that a block names by digest); final blocks in the count | no list or no seed |
| | summed key: part under the proof; matrix at dealer with tester; the key is formed; a target ahead; fresh coins | the message was known |
| | matrix at the dealer, and at the tester; label; the secret is formed; certificate of the target | no list; a lost message; a copy opened; two verdicts (twice) |
| E | degree $`2f`$; masks of its own for each party; each coefficient once; the view in a mask; $`\mathsf{dsc}`$ with $`D`$ in a mask; rows to the place on the link; links to listed places only; all views at once with the stored post | a seed was known |
| | parts and commitments in $`\Delta`$; $`\Delta`$ is formed; parts meet digests; $`\chi_u`$ in the weights; digests in the weights (in $`2^{16}`$ elements); degree of $`Z`$, $`Z(0)`$ and $`Z(h)`$; $`Z`$ under the signed digest; this digest is formed; $`T`$ distinct signers; test of a share; binding of this voter; entry of this view; the place in signatures with commitments; opening at the place of the voter | two seeds |
| | $`2f + 1`$ senders for a row; their places; links from listed places only; all views at once; points and signatures at a repeat; a binding is sent, on tested signatures; opening at degree $`2f`$ | no certificate or no seed |
| F | fresh values; the view in a pad; a key for each place; the degree of points and that of the sharing of keys; shares to the place on the link; hashes and count in a rebuild; shown on a miss only | a value was known |
| | conviction: hashes; key of this place; the miss; the post in $`D`$; one dealing; distinct holders | the value of an honest dealer was known |
| | vote: hash and distinct help points; place; the place of the voter; view; kind; no third kind; dealing; an entry for each dealing; the rerun, on both kinds and on a short value; kind, hashes, count and failure in a verdict of empty; an item for each dealing | two seeds |
| F, G | each test of an acknowledgement (key with points in F); stored first; $`T`$ acknowledgements on the post, and distinct ones, at voters and where they are kept together; this test before they are kept; filing by digest, alone (F) and with one post; tests on help points and on the points of a column; stored parts; replies at a repeat | a stall, or no list for the test before acknowledgements are kept, stored parts and a second acknowledgement |
| | parts are erased | a dealing, from one late read |
| G | fresh polynomials; degree $`2f`$; points to the place on the link | a value was known |
| | column: root, length, place, view, dealing, an entry for each dealing; miss: paths, place, view, dealing, failure, distinct points; all roots | two seeds |
| H | signed root; leaf under it; target in the leaf; $`2f + 1`$ distinct places; listed places with the signed root; a target ahead; coins for each slot; $`\mathsf{dsc}`$ in root and leaves with $`D`$ on the root | the message was known |
| | the whole row is bound; true keys; certificate of this view; the lowest good slots, alone and with the hash of the key | two verdicts; two messages |
| | tags (at times); the label in pads, tags and mask; the head in tags | a spoiled, copied or changed message |
| I | keys for each direction with both names in a pad; degree $`2f`$; coins for each place; the view in a pad; a certificate, and one of this view, before a release | the key was known |
| | keys for each direction; keys of others, coins and shares are erased | the key, from one late read |
| | release on a certificate, also after the epoch and for late posts; keys in the post; the box before the slices of step 9 with the box before the root; no wait for an owner, at voters and at readers; signed boxes; hash and place of a pad; distinct holders; the search | no reader got the key |
| | the test of the secret; the key of the view from the chain | a false secret |
| J | the list in the weights (both forms); proofs stand; formed weights in a proof; the test at 0 (both forms); *go* after a take; listed posts; squares from these posts | false squares got a *go* |
| | masks on squares; $`f`$ sharings in the mask; masks for each prover; one echo, $`T`$ echoes and distinct echoes, on lists and on proofs; $`T`$ distinct *void* signatures; *go* or *void*; memory only | a sum on the signs |
| | count of candidates; a proof from its place; signed candidates | a short list got a *go*; no *go* (twice) |
| | passing fields in votes, as also under FHE | only the adversary read the tail |
| K | voters name their own key; a sender reads the chain; a target ahead; view and epoch in the identity; a certificate, and one of this view, at voters with joiners; formed digits; decoding; flooded, the images in the seed | a message, or the key of a later view |
| | the next attempt with each of an unspent attempt, its mark on disk, $`T`$ echoes and distinct echoes; a pool for one epoch; flooded: pads, their names, $`T`$ distinct places, images that open their commitments, one answer with either rule on commitments, masks in memory only | the trapdoor, on scalars |
| | label; tag; test of a key at voters with that at a reader; a part of the cap for the target; under FHE, a keyed target | a copied, changed, refused or lost message |
| | the first key on the chain | two verdicts, on an ideal ciphertext |
| | a request in a final block; none after the key, at voters; a certificate, and one of this view, at voters; one for a block; test of a key at voters with that before a join, or with that before a vote on a request | a spent pool, or no key |
| | flooded and under FHE: view and $`S`$ in a final block; a request is served once | only sets with cheaters gave a key |
| | release after a pass | 16 signs, on a model of the test |
| | the cap; its count on disk; its parts; parts are formed | keys past the cap, or no key |
| | under FHE: own evaluation; pads on shares; short key of the view; the pad inside the product; coins from the seed; the key times its verdict; times one less each earlier verdict | the trapdoor (a ciphertext of the leader's choice opens); the shared secret, on scalars; an early key (twice); two keys; a rejected key; a second key |

One move outside the table works under all rules: a leader aiming at the first view of [dealers in turn](#dealers-in-turn) knows its seed when $`m \le f`$, the case that entry gives, in 4 of 4 plays at $`m = f`$.<sup>[measured](../code/calc/variants/seed_forms_inputs.py)</sup>

The arguments do not read $`Z`$ under the signed digest (H), which the signed $`\chi_u`$ fix, nor the order of image and seed, a commitment from each place, signatures on these, the own commitment, the own place in $`S`$ and the bar on a join after the key (K), which we keep as second guards or from the pattern of commit and reveal. In Table L a copied dealing gives no known seed while hashes name the dealer (D). Under I the pads meet no test in votes, and junk pads beside $`f + 1`$ honest votes do not keep the key from a reader, since pads also leave on a certificate.

*Ideal in the toy behind Table L:* (S), proofs, KEM, signatures, links, the chain, key generation, the engine with its sumcheck and scalar test, and FHE; the summed key and IBE run on scalars, with no lattice instance.

## Lattice levels

The lattice levels are estimated by the [method for margins](../security/margins.md), which puts ML-KEM-768 at 196 bits of classical gates. On that scale, and before the losses of each reduction, the weakest lattice instance of each form costs, to the nearest bit:

- 199 to 210 bits for the summed key at rank 4, and over 300 at rank 6;
- 205 for IBE at degree $`f`$;
- 214 for the flooded form;
- 223 under FHE.<sup>[estimated](../code/calc/margins/quoted.py)</sup>

These instances have secrets and errors of deviation 1 for the summed key, as in ML-KEM-768, and 0.707 for IBE. For IBE at degree $`f`$, the guess and the 16 columns of step (4) alone take 24 bits at 864,000 views (a day at ten a second) and 68 bits at $`2^{64}`$ views, which leaves 181 and 137, before the factor of step (2) and the loss of the transform.<sup>[computed](../code/calc/terms/seed_forms.py)</sup>

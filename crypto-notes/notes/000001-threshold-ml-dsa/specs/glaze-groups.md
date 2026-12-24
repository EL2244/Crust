# Keys on small groups for joined Glaze: specification

This specification defines a long-term key for [the joined form of Glaze](glaze-joined.md) that each party derives from a small number of seeds. The specifications of [Glaze on a lasting engine key](glaze-lasting.md), [its short-life forms](glaze-sized-forms.md) and [Rime with earned responses](rime-earned.md) obtain their keys from it. Their proofs depend on the rows, classes, rests, dealer, record, store and caller duties fixed here.

Signing, pools and every byte that signers exchange follow the joined form. [The page](../ideas/test-hidden/glaze-group-keys.md) explains the key. [The proof](../proofs/glaze-groups.md) covers these steps for a dealt key, and [the crate](../code/glaze/groups) implements them. Each row relies on MLWE with continuous errors at that row's widths, an assumption distinct from the one underlying ML-DSA. Rows 140 to 148 use [the narrower key](../proofs/glaze-joined.md#a-narrower-key), of widths $`(0.7, 0.45)`$.

*Words.* The *host* of a party is that of the joined form: the machine with one store that runs it, with all parties and processes that use this store.

## 1. Scope and notation

"Section J3" refers to section 3 of the joined specification, and similarly for other numbers. H_x denotes the hash of section J1 with label glaze-groups/x, applied to parts as in that section. Numbers are encoded in little-endian order. Party indices start at 0. A set is represented as a bit mask in which bit i corresponds to party i, and name(Z) is the 8-byte encoding of this mask. Sets of the same size are *in order* when the lists of their members, each sorted in rising order, are in increasing lexicographic order. Define $`m = N - T + 1`$, $`D = \mathrm{lcm}(1, \dots, m)`$, $`g_0 = \min(h, 3)`$ and $`p' = 1{,}048{,}573`$. A *vector* consists of $`\ell + k`$ polynomials. Its *parts* are the first $`\ell`$ of them and the last $`k`$.

The rows, the class, the draws, the rests, a dealer, the record and the store are fixed below. Dealerless key generation invokes the same steps and is version 3 of [its specification](glaze-keygen.md#4-the-rounds).

## 2. Rows and classes

| row | widths, in thousandths | $`T`$, $`N`$, $`T'`$ | $`h`$ | dev1; dev2; dev0 | $`B`$ | $`m_1`$ | $`D_0`$ | slack | $`\Lambda`$ | $`n`$ | $`K_b`$ | bar | v |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 140 | 700, 450 | 7, 10, 7 | 2 | 102,500; 25,000; 50,000 | 3,603 | 123 | 163 | 781 | 885 | 8 | 2 | 996 | 2,377 |
| 141 | 700, 450 | 17, 25, 17 | 3 | 100,000; 26,000; 50,000 | 6,411 | 137 | 161 | 1,154 | 2,486 | 13 | 12 | 978 | 3,598 |
| 142 | 700, 450 | 17, 25, 17 | 4 | 105,000; 25,500; 60,000 | 5,981 | 125 | 161 | 1,093 | 2,320 | 13 | 10 | 984 | 3,034 |
| 143 | 700, 450 | 17, 25, 17 | 5 | 105,000; 25,500; 50,000 | 5,718 | 121 | 161 | 1,055 | 2,219 | 12 | 9 | 988 | 2,736 |
| 144 | 700, 450 | 17, 25, 25 | 3 | 100,000; 24,000; 50,000 | 2,856 | 49 | 0 | 699 | 1,351 | 10 | 4 | 1,006 | 440 |
| 145 | 700, 450 | 17, 25, 25 | 4 | 100,000; 24,000; 50,000 | 2,737 | 44 | 0 | 687 | 1,295 | 9 | 4 | 1,006 | 404 |
| 146 | 700, 450 | 13, 19, 13 | 2 | 102,500; 25,500; 50,000 | 5,858 | 146 | 162 | 1,076 | 1,980 | 12 | 7 | 988 | 3,869 |
| 147 | 700, 450 | 13, 19, 13 | 3 | 102,500; 24,500; 50,000 | 5,343 | 132 | 162 | 1,004 | 1,807 | 11 | 6 | 1,002 | 2,939 |
| 148 | 700, 450 | 7, 10, 7 | 3 | 97,500; 23,500; 50,000 | 3,510 | 120 | 163 | 770 | 861 | 8 | 2 | 1,010 | 1,971 |
| 149 | 1,000, 663 | 17, 25, 17 | 4 | 110,000; 27,000; 55,000 | 8,191 | 173 | 0 | 1,417 | 3,171 | 15 | 25 | 938 | 3,034 |

**Table 1.** All rows take ML-DSA-87's format, cells of 11 bits, the comb of 128 points, 32 centrings and 10 moves. Units are those of Table 1 of the joined form. The column v takes the place of the values v in section J3.<sup>[computed](../code/calc/variants/glaze_groups_rows.py)</sup>

The record of a row is that of section J2, followed by $`h`$ and v in 8 bytes each. CheckList admits these rows too, but only in the plain form and in [the tossed form](glaze-tossed.md), and cd names the form. It also asks that all rows of a list have one $`h`$, so a list never mixes these rows with others. A list may name a row for $`N`$ signers alone. The list bounds where honest parties sign, not who can form the key: any $`T`$ stores give the key, listed together or not, and a party in no listed set holds a full share too. A key on these rows has no $`\mathbf{u}_0`$, and the dealer and the load of section J3 refuse them.

| $`T`$, $`N`$, $`h`$ | $`\alpha_1, \dots, \alpha_m`$ | $`2^{24}\gamma_{2,2}, \gamma_{3,2}, \gamma_{3,3}`$ for $`T`$ signers | for $`N`$ signers |
|-|-|-|-|
| 7, 10, 2 | 18.52, 18.52, 52.38, 8.728 | 466,034; 0; 0 | 699,051; 0; 0 |
| 7, 10, 3 | 19.78, 16.22, 18.13, 19.47 | 484,635; 90,956; 118,835 | 684,180; 0; 153,005 |
| 13, 19, 2 | 54.66, 109.4, 772.9, 515.3, 772.9, 154.6, 51.53 | 133,055; 0; 0 | 199,656; 0; 0 |
| 13, 19, 3 | 56.69, 93.06, 247.7, 1,101, 825.2, 110.1, 55.01 | 136,320; 13,826; 15,738 | 190,488; 0; 21,049 |
| 17, 25, 3 | 91.68, 201.2, 738.8, 4,969, 6,211, 1,657, 2,485, 709.8, 29.58 | 79,107; 6,154; 6,771 | 110,274; 0; 9,140 |
| 17, 25, 4 | 84.2, 184.8, 678.5, 1,318, 6,587, 2,635, 2,635, 188.2, 94.09 | 79,102; 6,155; 6,771 | 110,269; 0; 9,141 |
| 17, 25, 5 | 79.95, 175.5, 644.2, 1,251, 1,399, 5,594, 2,797, 799.1, 99.89 | 79,095; 6,158; 6,771 | 110,259; 0; 9,142 |

**Table 2.** The classes, from [a search](../code/calc/variants/_group_keys.py), with [variances a thousandth larger](../code/calc/variants/_glaze_groups.py) at 7 of 10.<sup>[computed](../code/calc/variants/glaze_groups_rows.py)</sup> A build takes these numbers from its code, and never from a message.

*Windows.* A set $`Z`$ of $`z \le h`$ parties has one window, itself. Else list $`Z`$ rising at the places 0 to $`z - 1`$. With $`d = \gcd(z, h)`$, window $`w`$ holds the members at the places $`wd, \dots, wd + h - 1`$ modulo $`z`$, for $`w`$ from 0 to $`z/d - 1`$. Each member lies in $`\kappa_z`$ windows, which is 1 for $`z \le h`$ and $`h/d`$ above. Let $`\bar\kappa`$ be the least common multiple of $`\kappa_1, \dots, \kappa_m`$.

*Variances.* steps($`z`$) on a part of width w, in thousandths, is the least integer at or above 1,024 $`\alpha_z`$ (w / 1,000)², in exact decimals.

*Weights* are integers in units of $`1/(2^{24}D\bar\kappa)`$, for each size $`T'`$ among $`T`$ and $`N`$. C(a, b) is the binomial coefficient, and all quotients are exact.

```text
W[z][j] = 0, but W[2][2], W[3][2], W[3][3] = the entries of Table 2 for this size, times D kappa-bar
left[t] = 2^24 D kappa-bar / t - the sum over 2 <= j <= z <= g0 of W[z][j] C(t-1, j-1) C(m-t, z-j),   for t = T'-T+1 .. m
for z = 1 .. N-T'+1:   W[z][1] = left[m-z+1] / kappa_z;   left[t] -= W[z][1] kappa_z C(m-t, z-1) for each t
```

Then each left[t] is zero, and W[z][1] is a multiple of $`2^{24}`$ for $`z \gt g_0`$.

*The digest* cd is H_class on three parts: the records of this section in the order of the list; the listed sets in 4 bytes each with no count; and these numbers in 8 bytes each: $`h`$, $`p'`$, and for $`z`$ from 1 to $`m`$ steps($`z`$) on both parts, W[z][1], W[z][2], W[z][3] for $`T`$, and the same for $`N`$, also where no listed row has $`N`$ signers. It has 64 bytes.

## 3. Seeds, copies and rests

Each set of $`h`$ parties has a seed of 32 bytes, and each party has one of its own. A key has two public names of 64 bytes, sid and the salt. Sample is [Rime's sampler](rime.md) on [60 lanes](rime-variants.md#2-the-ml-dsa-87-parameter-set), at the stated variances as fractions over 1. It reads 64 strings of 952 bytes in turn from the start of the stream. A draw that fails ends the call.

```text
Root({i})   = H_root(sid, name({i}), the own seed of i), 64 bytes
Root(G)     = H_root(sid, name(G), the seeds of all sets of h that hold G, in order and joined),   2 <= |G| <= h
Copy(Z, H)  = Sample at steps(|Z|) on H_copy(salt, name(Z), name(H), Root(H)),   for a window H of Z
Part(i)     = floor((Copy({i}, {i}) + psi + 16 m) / (32 m)),   psi = Sample at 8,192 m^2 on both parts, on H_centre(salt, name({i}), 64 secret bytes)
Rest(i, S)  = floor((sum + 2^28 kappa-bar) / (2^29 kappa-bar)),   sum = the sum of W[|Z|][j] Copy(Z, H)
              over all Z that hold i and their windows H that hold i, where j counts the members of Z in S;
              for |Z| > g0 only sets with j = 1 count, and |Z| <= m
Sum(i, i)   = Copy({i}, {i});   Sum(i, j) = the sum modulo 2^32, over z = 2 .. m, of Copy(Z, H) for the first Z of z parties in
              order that has a window with i and j, and its first such window H;   a size with no such set adds nothing
Drawn(i)    = H_drawn(cd, salt, i in 2 bytes, Sum(i, 0) .. Sum(i, N-1), Rest(i, all N), and Rest(i, all but
              a run) for the runs of m-1 among the other parties, rising, from the places 0, m-1, 2(m-1), .. in cyclic order, joined, each value modulo 2^32 in 4 bytes), 64 bytes
```

A copy counts steps of $`2^{-5}`$, and Rest is $`D`$ times the rest. It takes the weights for the size of $`S`$, which is $`T`$ or $`N`$. Sums stay under $`2^{52}`$ in size for all values that Sample can return.<sup>[computed](../code/calc/variants/group_keys_key.py)</sup> Any program that returns these integers serves.

**The check** of party $`i`$ runs KeyCheck and the length test of section J3 on Rest($`i`$, $`S`$), for each listed set $`S`$ that holds $`i`$ and each listed row of its size. An empty list of sets stands for all sets of the listed sizes. The crate walks all sets on tables: the terms for $`|Z| \le g_0`$ are a polynomial of degree two in the set of idle parties, and the others a sum over its subsets, which stays under $`2^{31}`$ in units of $`2^{24}`$. [Lemma 5 on calls](../proofs/glaze-lasting-calls.md#3-streams-tosses-and-walks) shows that the walk gives the integers of the single rests. That a compiled build returns them is a premise of [Theorem H](../proofs/glaze-groups.md#4-the-theorem), which [tests](../code/glaze/groups/tests/rests.rs) compare on samples. A refusal of memory that the build can catch ends a piece of the check with no verdict. It is no failure, and the piece may run again.

**Shares.** The first part $`\mathbf{s}_1`$ of the key, the sum of all parts, lies on a polynomial $`f`$ of degree at most $`T - 1`$ modulo $`p'`$ in each coefficient, with $`f(0) = \mathbf{s}_1`$. Party $`i`$ holds $`f(i + 1)`$. For a set $`S`$ its scaled share is the centred residue modulo $`p'`$ of $`D\lambda f(i + 1)`$, where $`\lambda`$ is the product modulo $`p'`$ of $`(j + 1)/(j - i)`$ over the other members $`j`$ of $`S`$. Its last $`k`$ polynomials are zero.

## 4. The dealer

The dealer is trusted and is none of the parties. It takes the rows, the sets and the form that the committee's description names, refuses a list that CheckList refuses or that has no class, and forms cd from its code. It also takes the name did of this description: a hash of 64 bytes on the identity keys of all $`N`$ parties in order, their encapsulation keys, the list and cd, as in [key generation](glaze-keygen.md), and on a serial. This file reads did as a name only. Last, it takes 64 fresh bytes that are not all zero. Draw(a, G; n) is the first n bytes of H_deal-draw(key, a in 1 byte, the mask G in 4 bytes).

```text
1  key = H_deal(did, cd, the fresh bytes), 64 bytes;   sid || salt || rho = Draw(0, 0; 160)
2  the seed of G = Draw(1, G; 32), for each set of h and each single party;   the pair key of {i, j} = Draw(2, {i, j}; 32)
3  the part of i takes Draw(3, {i}; 64);   s = the sum of all parts;   t = the image of s under rho
4  for each degree from T-1 down to 1, f takes 256 l values below(p') of the one stream H_deal-shares(key), by polynomial and place
5  refuse unless the first T shares, interpolated, give s_1 at 0 and each other share at its point,
   and the first T-1 shares give no polynomial of s_1 at 0, and no polynomial of a share is zero
6  run the check of each party and form Drawn(i);   at a failure, of a draw or of the test of section 5 on zero seeds too, erase all and deal again on fresh bytes
7  hand each party the record and its store
```

## 5. Record, store and keys

The *record* is the count of rows (1 byte), their numbers (1 byte each), the count of sets (4 bytes), the sets (4 bytes each), cd, did, sid, the salt, $`\rho`$ and $`\mathbf{t}`$, which packs $`2^{13}t_1 + 4096 - t_0`$ in 23 bits a value, low bits first, for $`t_1, t_0`$ from Power2Round. Its name is kid = H_id(record), 64 bytes, for a deal, and H_run-id(record) for a run of [key generation](glaze-keygen.md).

The read of a record serves a deal alone. A reader takes kid from the dealer over the trusted channel, and did from the description that its own application approved, and neither from these bytes. It refuses another kid, did or length, a value $`2^{13}t_1 + t_0`$ outside $`[0, q)`$, a polynomial of $`\mathbf{t}_1`$ with under 128 different values, a list that CheckList refuses or that has no class, and another cd than its own for the plain or the tossed form.

The *store* of party $`i`$ holds, in this order:

- its $`N - 1`$ pair keys, by rising number of the other party;
- its own seed;
- the seeds of the sets of $`h`$ that hold it, in order;
- $`f(i + 1)`$ in $`[0, p')`$, at 20 bits a value;
- Drawn($`i`$);
- the tag H_store(kid, i in 2 bytes, all these bytes), of 32 bytes;
- a name: the first 14 bytes of kid and i in 2 bytes.

Another length or name is a slip of the caller, and the load reads no secret before it. A load then refuses another tag, a value of $`p'`$ or more, a share with a polynomial that is zero, an own seed of zeros and, under the record of a deal, a shared seed of zeros, since such a seed is known to all, passes each other test and [shows pieces as a leaked one does](../code/experiments/attacks-glaze/tests/groups_seeds.rs) (section 6). In a run the party that deals a shared seed may choose any value, so this seed is not tested. Whoever writes a store makes the same tests on values first. A file that changes this store takes the tests on zero seeds, and those of a writer, only where it names them. The own key is H_own(kid, i in 2 bytes, the pair keys joined), 32 bytes.

*Keys*(row, $`S`$) runs on the application's approval. It refuses unless the row is listed and $`S`$ rises, lies below $`N`$, holds $`i`$, has the size $`T'`$ of the row and, if the count of sets is not 0, is listed. Only then does it read a secret for $`S`$. It needs Drawn($`i`$) to come out as stored, and one such test after a load serves many sets. It tests the tag and the range of the share again on the values in memory. It forms Rest($`i`$, $`S`$) once and the scaled share twice, and runs all tests of a load in section J3 but that of the digest.

KeyCheck and the length test run twice, and each run also forms $`\kappa^{-1}`$ and $`\varphi`$ of section J3. Both runs must give one $`\kappa`$, $`\kappa^{-1}`$ and $`\varphi`$ and the same numbers of the row beside them, and both formings one share. The second forming reads the set that the key names. The result is a key of the joined form, under $`g`$ of the record's public key. Install and the group are those of section J4 on the record's list.

| at 17 of 25 | $`h = 3`$ | 4 | 5 |
|-|-|-|-|
| shared seeds | 276 | 2,024 | 10,626 |
| store, bytes | 14,224 | 70,160 | 345,424 |
| copies in a rest | 844 | 873 | 892 |

**Table 3.** Sizes.<sup>computed: [seeds and copies](../code/calc/variants/group_keys_key.py), [stores](../code/calc/variants/earned_keys_costs.py)</sup>

## 6. What the caller must ensure

Section J8 holds, but for the duties that only the dealer forms rests, that it hands out no seed and that no check runs at a request: here Keys does this, on the seeds of the store. Deal, load and Keys may show these values: the places of rejected draws below $`p'`$; the verdicts on draws, shares, seeds (one for each seed), tag, ranges, keys, Drawn, KeyCheck, length, second runs and second formings; and H_source(cd, sid, salt, the own seed, the shared seeds in order), 64 bytes, which names the passes of a party's check. The rules below join J8, and [the rules of the key](../proofs/glaze-group-keys.md#7-rules-limits-and-open-steps) and [those of the join](../proofs/glaze-groups.md#7-rules-limits-and-open-steps) say what fails without some of them.

- The dealer hands out nothing before all checks have passed. It reserves the public key as in section G11 of [Glaze](glaze.md), sends each store in secret, with the record under one keyed tag, and erases, in the order that step 3 of the reservation there gives, with a store for an entry, its bytes, key, the coefficients of $`f`$, all seeds, noises, parts, shares, pair keys and stores, roots, copies, tables, rests, $`\kappa`$, Drawn, $`\mathbf{s}`$ and all values formed from these. A deal that is dropped after a hand-out counts as started, and its description serves no other. Step 5 finds gross faults only: it does not see zero or repeated middle coefficients, nor a top one that is zero in most places. At 7 of 10, $`T - 1`$ shares then forge in the first two cases and give 1,785 of 1,792 entries of $`\mathbf{s}_1`$ in the third.<sup>measured: [zero](../code/experiments/attacks-glaze/variants/groups-middle-zero.toml), [repeats](../code/experiments/attacks-glaze/variants/groups-middle-repeats.toml), [top](../code/experiments/attacks-glaze/variants/groups-top-thin.toml)</sup> One kept coefficient beside $`T - 1`$ shares gives $`\mathbf{s}_1`$; at 7 of 10 this gave a forgery at degrees 1, 3 and 6.<sup>[measured](../code/experiments/attacks-glaze/tests/groups_stores.rs)</sup> With no feature for tests, the crate's dealer hands out stores only on passes, in memory, that name H_source(cd, sid, salt, the own seed, the shared seeds), the party and the piece of the check.
- The tag of a store has no key and finds faults only. No other test bounds a share, so a changed share under a true tag loads. It gives no signature, and beside $`T - 1`$ stores it can reveal the key: at 17 of 25 a share of known value gave a forgery after four releases.<sup>[measured](../code/experiments/attacks-glaze/tests/groups_fractions.rs)</sup> The host keeps stores under a keyed tag, and nobody else writes them. Else it encrypts them, or stops for good at a failure, since blind writes under repeated loads read a pair key. A keyed tag alone does not stop such writes; encryption or a stop at the first failure does.<sup>[measured](../code/experiments/attacks-glaze/tests/groups_stores.rs)</sup> The count of starts is one for each key and party, over all copies of its store, and a sound copy takes a count above all earlier ones.
- One pair key that leaks can give the key after a few releases, beside $`T - 1`$ stores. On the crate, with chosen parties, two releases gave a forgery at 17 of 25, where the points of the pair give the denominators 9 and 11 (10% of the honest pairs; 27% meet three coprime ones among 3, 5, 7, 9 and 11), and three did at 7 of 10.<sup>measured: [17 of 25](../code/experiments/attacks-glaze/tests/groups_fractions.rs), [7 of 10](../code/experiments/attacks-glaze/tests/groups_stores.rs)</sup> A share under the weight of another set gave one after three releases at 17 of 25, and on the key of Glaze on a menu five or six releases give the key at 17 of 25.<sup>[measured](../code/experiments/attacks-glaze/tests/groups_fractions.rs), [computed](../code/calc/variants/glaze_menu_key_plays.py)</sup> One seed of an honest group that leaks leaves little or no hidden variance: at 7 of 10, beside ideal offsets, at most 0.02 of the squared width in five of six cases, each with a forgery, and 0.14 in one.<sup>[measured](../code/experiments/attacks-glaze/tests/groups_seeds.rs)</sup> By the model it falls to 0.02 after $`2^{40}`$ releases on pairs and $`2^{44}`$ on triples.<sup>[computed](../code/experiments/attacks-glaze/tests/groups_seeds.rs)</sup>
- The dealer's caller holds the description, tests that identity and encapsulation keys are valid and differ, and seals store $`i`$ to place $`i`$. A party tests both own keys and did before it confirms the reservation. For this the dealer sends did beside the digest of step 1 of the reservation in G11, and the confirmation names did. This file fixes no bytes for did, so all hosts need one rule for it.
- No step of section 4 compares the two ends of a pair key or the holders of a seed. One field of a cheater's store that takes such a value of honest parties by a slip passes all tests, and so does a store that is sealed under another party's key. On the crate at 7 of 10 each of the three led to a forgery: through a pair key, through a seed (beside ideal offsets) and through a seal.<sup>measured: [variant](../code/experiments/attacks-glaze/variants/groups-field-slip.toml), [tests](../code/experiments/attacks-glaze/tests/groups_stores.rs)</sup> On a toy at 4 of 7 with distinct, nonzero pair keys, the tests pass a field that takes an honest pair key, and a test at both ends refuses it.<sup>[measured](../code/experiments/attacks-general/slips.py)</sup> So before the hand-out the caller tests on the packed stores that each pair key and common seed is equal at its holders and that all others differ, and forms each seal a second time from its record. No call does this.
- The application approves a description for runs, or for a deal by one dealer that it names, and never for both. Under did a reader takes the kid of a deal, and a party confirms a reservation or takes a hand-out, from the named dealer alone, so from nobody if did is for runs. The application forms did itself. It tests that the identity keys differ, that none is [blank](definitions.md#blank-keys), that its own stands at place $`i`$, and that list and cd are those of the record. A description serves one key, so a second key of a committee takes a serial in it, and each approval names $`g`$ of the key that is meant.
- A party builds its group from the record of its own store. On the rows of Table 1, the dealer and all parties run only builds that pass section 7.
- The long-term seeds behind a run may serve several descriptions, in both forms, as far as [section 5 on key generation](glaze-keygen.md#5-what-the-caller-must-ensure) allows, and no deal or renewal ([Corollary 4](../proofs/glaze-lasting-second.md#4-proof-of-theorem-1), under [premise (L) on seeds](../proofs/glaze-menu-descriptions.md#2-keys-beside-other-descriptions) and [the rule (H1) on names](../proofs/glaze-lasting-second.md#1-game-and-theorem), which hosts keep, and for static corruption and classical queries; the bounds for quantum queries take one description). Each doubling of the runs over these descriptions costs up to a bit ([Theorem 2](../proofs/glaze-menu-descriptions.md#3-the-theorem-on-several-descriptions)).
- A store of a run loads only by the Load of that run, with the whole certificate, and no caller or request chooses between the two kinds. The tag has no key, so a host that writes it anew under the name of a deal defeats this test. So the keyed tag of the host names the kind, and a dealt record loads only under the label for deals.
- At a failure of the tag, a range, a draw or Drawn, a party drops its pools and signs only once a sound copy loads on a sound build. A zero polynomial in the share, a seed of zeros that a load refuses, zero or equal keys, and two values of $`\kappa`$, $`\kappa^{-1}`$, $`\varphi`$, a number of the row or the scaled share count as such failures, and so does a check that fails in its second run in Keys after it has passed in the first. If KeyCheck or the length test fails in Keys, the party stops, writes a lasting stop mark before any refusal leaves, and drops its table, keys and pools. A crash before this write undoes the stop. The party ends the key for good only if the build that ran the check, after a new load, fails on the same row and set. No byte names this build, so the host keeps its name beside the store, and for a deal it takes the name from the dealer. The mark names kid and the party, and holds the row and set that failed. Under it the party does not sign, and Keys runs on this row and set alone, in this build. A drop and a sound copy keep it, and only a pass of this build on that row and set lifts it. A torn store reads as one of another length if it is cut short and as one of another name if a byte of its name has changed, and else it fails the tag. A refusal on public values does not count.
- Drawn reads the own copy, one copy for each size and partner, and four rests, which leave each party idle. It finds a build or a store that gives other values there. It does not see one that errs on other sets alone, nor a passing fault in a later rest. The comparisons in Keys see no fault in what both runs read, such as the rest or the stored share after the test of the tag; none in the copy of the rest that the key keeps, once its run has read it; none in the number of the party, the pair keys, the own key or $`g`$, which Keys forms once; and none after them. Each verdict shows whether a fault changed a value, so a fault that can be aimed reveals a secret bit in each call; at 7 of 10, 35,840 verdicts gave the scaled share and a forgery.<sup>[measured](../code/experiments/attacks-glaze/variants/groups-aimed-fault.toml)</sup> The comparison of $`\kappa^{-1}`$ and $`\varphi`$ never acts on a sound machine. A group forms the samplers of the nonce once and no step compares them with the row, so a fault there bends each later nonce, and enough releases reveal the rest.<sup>[measured on Glaze's crate](../code/experiments/attacks-glaze/tests/loads_groups.rs)</sup> A group forms the numbers of the score once too, of which a signer compares only $`m_0`$ and $`b`$ with its key, so a fault that moves score and relation alike, or the level or the window alone, bends each later test.<sup>[measured on Glaze's crate](../code/experiments/attacks-glaze/tests/loads_groups.rs)</sup>
- A lost own seed has no second holder, and this file specifies no repair, refresh or move.

## 7. Vectors

[The crate's vectors](../code/glaze/groups/vectors/glaze-groups.txt) pin, for each row, its numbers, record, variances, weights and cd, and a root, Drawn, a part and two rests on fixed seeds. They also pin two deals, with a store, an own key, a share and $`\kappa`$. [The test](../code/glaze/groups/tests/vectors.rs) names the inputs: sid, the salt, the secret bytes, did and the fresh bytes are 64 bytes of value 1 to 5. [A program in Python](reference/glaze_groups.py), written from this text, replays all lines.

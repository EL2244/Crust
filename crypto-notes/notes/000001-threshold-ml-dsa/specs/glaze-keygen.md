# Key generation for Glaze: specification

Below is a specification of key generation for Glaze in which no dealer takes part. $`N`$ parties generate a key with which the listed sets of $`T`$ or more parties sign. The setting is $`N \gt T`$ with at most $`T - 1`$ of the $`N`$ parties corrupt, and the list is arbitrary. The construction substitutes for the deal in [section 3 on the centred row](glaze-centred.md#3-the-list-the-key-check-and-the-nonce). [The proof](../proofs/glaze-keygen.md) covers versions 1 and 2, and [its quantum form](../proofs/glaze-keygen-quantum.md) admits quantum queries in the case of version 1. For version 3, section 4 points to the proof. [Corollary B6](../proofs/glaze-tossed-proof.md#4-the-theorem) is the result for the tossed form on one description, and [Lemma 2 on second committees](../proofs/glaze-lasting-second.md#2-keys-among-many-lists) addresses several descriptions in versions 2 and 3. [The crate](../code/glaze/keygen/README.md) implements all of them.

## 1. Overview

Each set of $`m = N - T + 1`$ parties holds a common seed, which its members expand into one piece of the key. Each smaller group forms a *root* by hashing the seeds that all its members know, and the noise in its estimate comes from that root. With this arrangement a party computes its share and its rest for a signer set without help from the others, and runs the key check on them before the key is accepted. The rounds match [Pingo's key generation](pingo.md#4-the-key), adapted to Glaze's key and with a commitment that hashes the opening itself.

| Round | A party sends to all | and to each other party |
|-|-|-|
| 1 | a commitment to a coin | a ciphertext, the seeds that it deals to this party, and a tag |
| 2 | the coin | a tag on all seeds that both hold |
| 3 | after the key check, a commitment to its contributions | a tag on the sum of all draws that both make |
| 4 | the contributions | |
| 5 | a signature on the name of the record | |

"Section G<i>n</i>" refers to section $`n`$ of [Glaze's specification](glaze.md), and "section C<i>n</i>" to section $`n`$ of [the centred row](glaze-centred.md). Rows, classes, the list, the string *sets*, CheckList, the row record and KeyCheck are used with the definitions of sections C2 and C3. Signing, the file and its name in a pool do not change. The *host* of a party is the machine that runs it, with all parties and processes that use its store ([Table A of the proof](../proofs/glaze-keygen.md#the-host)).

## 2. Conventions and numbers

Hk(label; parts; size) is cSHAKE256 with an empty function name and with the customization string "glaze/key-" followed by the label, fed the parts in order. The labels are `class`, `description`, `run`, `draw`, `coin`, `pad`, `tag`, `view`, `root`, `same`, `toss`, `piece`, `noise`, `centre`, `mask`, `commit`, `agree`, `list`, `id`, `pair`, `own`, `drawn`, `guard` and `store`. The output of Hk is 64 bytes unless a size is named or the output is read as a stream. The description fixes the length of each part. Integers are little-endian, and a shift to the right rounds down. Parties are numbered from 0, and a party's number is 2 bytes long. A set of parties that is a part of Hk is 8 bytes long, with bit $`i`$ for party $`i`$ (the string *sets* keeps its 4 bytes). Sets of equal size stand *in order* when their lists of members rise in lexicographic order. pack(x) writes each coefficient of x modulo $`q`$, as a value in $`[0, q)`$, in 23 bits with the low bits first, so a packed polynomial is 736 bytes long. A vector has $`\ell + k`$ polynomials, and its *image* is $`\mathbf{A}\mathbf{x}_1 + \mathbf{x}_2 \bmod q`$. Throughout, $`D = \mathrm{lcm}(1, \dots, m)`$. Sample(V1, V2) is [Rime's sampler](rime.md#9-the-accept-test-masks-and-the-sampler) with these variances on the two parts. It reads 64 consecutive strings from the start of a stream. Each string is a little-endian integer of 680 bytes on ML-DSA-65, or of 952 bytes on ML-DSA-87 with [60 lanes](rime-variants.md#2-the-ml-dsa-87-parameter-set). A draw can fail.

**Variances.** A class comes with the widths $`w_1, w_2`$ of its rows, in thousandths, and with the numbers $`\alpha`$ and $`\alpha_1, \dots, \alpha_{m-1}`$ of [Table 3a of Glaze's proof](../proofs/glaze.md#theorem). A class with $`T \ge 13`$ is *recentred*. A variance $`v\rho_p^2`$ is read as the fraction num / 2^16, where num = round(2^16 v w_p^2 / 10^6), to the nearest integer. This gives the pairs V_piece for $`v = \alpha`$, V_s for $`v = \alpha_s`$ and, on a recentred class, V_own for $`v = 100/m`$.

**Weights.** For a signer set of $`T'`$ parties, a group of $`s \lt m`$ parties that holds the signer and $`a`$ further signers has the integer weight beta(s, a), in units of $`2^{-30}`$. The pairs $`(s, a)`$ with $`s - 1 - (N - T') \le a \le s - 1`$ and $`a \ge 0`$ stand by rising $`s`$ and then by rising $`a`$. The weights are constants for each $`T`$, $`N`$ and $`T'`$, the same in both formats. They are the least-squares weights of a share on these estimates at the numbers of Table 3a, with one weight for all groups of a pair $`(s, a)`$, solved in exact fractions and rounded to the nearest integer. [The script](../code/calc/variants/glaze_keygen.py) writes all 277, and the list in [tables.rs](../code/glaze/keygen/src/tables.rs) is normative. The lines "T N T' weights", in decimal with single spaces, each ended by a line feed and in the order of that file, have the SHA3-256 digest 5e9f203e06d29710166332e67e81f6dc9f0623b062f604eeff4fc2a2ab40ee6c. At 5 of 7 the weights are 207,922,318, 250,002,440 and 62,496,381.

**The description.** A party has a lasting seed of 64 bytes. Its identity key is ML-DSA-87.KeyGen_internal on 32 bytes of cSHAKE256 of this seed under "glaze/enrol-identity". Its encapsulation key is ML-KEM-1024.KeyGen_internal on 64 bytes (d, then z) of cSHAKE256 of the seed under "glaze/enrol-kem".

```text
cd          = Hk(class; the record of each listed row, in the order of the list;
                 for V_1 .. V_(m-1), V_piece and V_own in turn (zeros if the class is not recentred), num of part 1 and of part 2, 8 bytes each;
                 for each size of a listed row, rising, its weights in 4 bytes each, signed)
description = version (1 byte: 1, or 2 or 3 as below) || level (1 byte, 192 or 228: the argument's set, section G10) || list || sets || cd
              || for each party its identity key (2,592 bytes) and its encapsulation key (1,568)
did         = Hk(description; description)
(G0)  the lengths are exact; version and level are as above; CheckList passes for the class of the first row, which has N > T;
      cd is the digest of the reader's own numbers; the N identity keys are distinct, and the N encapsulation keys are distinct,
      pass FIPS 203, section 7.2, and are not blank
```

Parties and verifiers receive the description over a trusted channel. No variance or weight is read from it. The version identifies the form and KeyCheck, and in versions 2 to 4 also the test on the length of a rest (version 4 is specified in [the forms](glaze-joined-forms.md#5-key-generation-version-4)). A build that changes these tests uses new version values for it, so that it refuses older descriptions in (G0), on a public field, and writes no stop. Only their lengths separate the keys in a description, so whoever forms a description refuses a key of another length. A party's number is the position of its keys in the description, and in no other list. Each listed key comes from its owner, and a party under whose keys anyone else can read or sign counts as corrupt, since the tests on [blank keys](definitions.md#blank-keys) catch slips only.

**Version 2** serves [the joined form](glaze-joined.md). Its description has the version byte 2 and the level byte 192, and its list names rows of Table 1 there. CheckList, the records in cd, the numbers of KeyCheck and the tested values of Keys are those of that file. In cd each record is followed by the number v of its section 3, in 8 bytes. The records are those of the plain form or of [the tossed form](glaze-tossed.md), and (G0) takes the form whose records give cd, in version 3 too. Responses in version 2 are taken modulo $`p' = 2^{20} - 3`$: step 13 packs, and Keys returns, the centred residue of the integers xhat modulo $`p'`$, in place of their residue modulo $`q`$. No step reduces them modulo $`q`$ first. The joined form's test that a rest is not too short reads v and follows KeyCheck, in (G5) and in step 14. Keys then runs the tests of a load in the joined form, except the test of the digest, and a failure of these counts as a failure of (G9), though they come after the check, which has passed by then. The duties of section 8 of the joined form join those of section 5, first the count of starts, which is one for all processes on a store. All else stays. Under a description of one version, a call for the keys or the group of the other version is refused.

## 3. Seeds, shares and rests

Each *holder set* $`H`$ of $`m`$ parties has a seed of 32 bytes. For the set at index $`x`$ among all holder sets in order, the member of rank $`x \bmod m`$ *deals* it; indices and ranks count from 0. A *group* is a set of 1 to $`m`$ parties. A run has a name sid and a salt.

```text
Root(G)  = Hk(root; sid, G, the seeds of all holder sets that contain G, in order)
Piece(H) = Sample(V_piece) on Hk(piece; salt, H, Root(H))         for each holder set H
Noise(G) = Sample(V_s) on Hk(noise; salt, G, Root(G))             for each group G of s < m parties

ShareAndRest(i, S):                       S is a listed set, or has a listed size if the count of sets is 0, and holds i
 1  xhat = the sum over the holder sets H with i of (D / |H meet S|) Piece(H)
 2  e_G  = Noise(G) + the sum of Piece(H) over all H that contain G,   for each group G with i of fewer than m parties
 3  acc  = the sum over these G of beta(|G|, |G meet S| - 1) e_G,   with the weights for |S|
 4  rhat = xhat - ((D acc + 2^29) >> 30)

L_H(x)    = the product over u outside H of (x_u - x) / x_u modulo q,   with x_u = u + 1
Sum(i, j) = the sum modulo 2^32 of Piece(H) and Noise(G) over all H and G that hold i and j;   Sum(i, i) = Noise({i})
            as a part of Hk, each value takes 4 bytes, polynomial by polynomial
```

The share is xhat / D and the rest rhat / D. Only the response reads the share, so xhat is kept modulo $`q`$, centred. Any arithmetic that yields these integers is acceptable. Let $`Y = 2^{30}\,\mathsf{xhat} - D\,\mathsf{acc}`$, so that rhat = -((2^29 - Y) >> 30). A draw whose set holds $`i`$ and $`a`$ other parties, $`j`$ of them outside $`S`$, enters $`Y`$ with an integer weight $`W(a, j)`$:

```text
W(a, j)     = -D beta(a + 1, a - j)                                                               for a < m - 1
W(m - 1, j) = 2^30 D / (m - j) - D (the sum over s, a of beta(s, a) C(m - j - 1, a) C(j, s - 1 - a))
```

For every value that Sample can return, each value is less than $`2^{13}`$ in absolute value, the sum of all draws with a given $`a`$ is less than $`2^{29}`$, and $`Y`$ is less than $`2^{54}`$. Sums modulo $`2^{64}`$ therefore give $`Y`$. The crate has two programs. The first adds each draw to one sum for each set, $`a`$ and $`j`$. For the *second forming* of (G5) and (G11) it processes each set twice, each time on separate sums, adds a draw to Sum after both, and compares the two results before and after the rounding of $`Y`$. The second program computes all rests at once: it writes $`W(a, j) = \sum_c \tau(a, c)\binom{j}{c}`$ by finite differences, sums the draws of each $`a`$ over supersets, multiplies by $`\tau`$, and sums over the subsets of each set of idle parties.

## 4. The rounds

A run of party $`i`$ takes its count among the runs of $`i`$ on the description, and 64 fresh bytes. Put run = Hk(run; lasting seed, did, i, count in 4 bytes, bytes) and Draw(kind, x; size) = Hk(draw; run, kind in 1 byte, x in 4 bytes; size). A message is the value for all, then one part for each other party in order. A reply is the list of the $`N`$ values for all, then the parts for this party. Each length is exact. Below, $`j`$ runs over the parties other than $`i`$, and $`l`$ over all parties. A run lives in memory and takes each round once and in order. A failed test sends nothing and ends the run, and a run is never copied, resumed or shown. An empty box still travels with its ciphertext and tag.

```text
Round 1   (G0);   (G1) both own keys stand at index i; the count lies in 1 .. 2^20;
               the lasting seed and the bytes are not zero, and they differ
 1  coin = Draw(0, 0; 64);   cm_i = Hk(coin; did, i, coin)
    seed_H = Draw(1, x; 32) for each H that i deals, at index x among the holder sets with i
 2  for each j:  (ct_ij, ss_ij) = Encaps_internal(ek_j, Draw(2, j; 32));   y = did, i, j, cm_i, ct_ij, ss_ij
        box_ij = (the seeds that i deals and j holds, in order) xor Hk(pad; y; that length);   tag_ij = Hk(tag; y, box_ij; 32)
 3  send cm_i, and ct_ij || box_ij || tag_ij to j
Round 2   (G2) the own cm stands at index i, and each tag_ji holds under ss_ji = Decaps(ct_ji)
 4  open the boxes;   sid = Hk(view; did, cm_0 .. cm_(N-1))
 5  send coin, and same_ij = Hk(same; sid, i, j, ct_ji, ss_ji, Root({i, j}); 32) to j
Round 3   (G3) for each l, the own place too, coin_l opens cm_l
          (G4) same_ji = Hk(same; sid, j, i, ct_ij, ss_ij, Root({i, j}); 32) for each j
 6  rho || salt = Hk(toss; sid, coin_0 .. coin_(N-1); 32 + 64);   A = ExpandA(rho)
    on a recentred class:  psi = Sample(V_own) on Hk(centre; salt, {i}, Draw(5, 0; 64))
          (G5) no draw of a piece, a noise or psi fails, and KeyCheck(rhat, D, row) passes for each listed set S that holds i
               (each set of a listed size, if the count is 0) and each listed row of size |S|;   a second draw of Noise({i}) is equal;
               if the count is not 0, a second forming of each xhat and rhat from the same draws is equal
 7  f = the sum of L_H(x_i) Piece(H) over the H with i;   y_i = the image of f
 8  on a recentred class:  v_i = psi + the sum of Piece(H) over the H that i deals;   for each j, with + if j > i and - otherwise,
        v_i = v_i +- one value below q for each coefficient, in order, from Hk(mask; salt, {i, j}, Root({i, j})),
        3 bytes a try with the top bit cleared
 9  op_i = pack(v_i), if any || pack(y_i) || Draw(3, 0; 32);   send com_i = Hk(commit; sid, i, op_i),
    and agree_ij = Hk(agree; salt, i, j, Root({i, j}), Sum(i, j); 32) to j
Round 4   (G6) the own com stands at index i, and agree_ji = Hk(agree; salt, j, i, Root({i, j}), Sum(i, j); 32) for each j
10  send op_i
Round 5   (G7) for each l, the own place too, op_l opens com_l, and its values lie below q;
               the N points (x_l, y_l) lie on one polynomial F of degree T - 1 or less;
               on a recentred class each value of u_0 = the sum of all v_l, centred, is under 2^18 in size
11  t = F(0), less the image of u_0 on a recentred class
12  lst = Hk(list; sid, com_0 .. com_(N-1));   record = did || sid || lst || salt || rho || pack(u_0), if any || pack(t)
    kid = Hk(id; record);   k_ij = Hk(pair; kid, {i, j}, Root({i, j}); 32) for each j
13  body = k_ij for each j || if the count of sets is 0, the held seeds in order || Hk(drawn; salt, i, Sum(i, j) for each j, Sum(i, i); 32),
           else pack(xhat) || pack(rhat) for each listed set that holds i, as they stand in the string sets
    a digest of the roots, seeds and entries under guard, taken in round 3, must still hold
    if the host holds a key under the name g of this public key, from a deal or under another kid, the run ends here;
    else it records g under kid, in the same atomic and durable act
    write i || record || body || Hk(store; kid, i, body; 32) to disk, and read it back;   then send ML-DSA.Sign (FIPS 204, Algorithm 2) under the
    identity key on kid || i in the context "glaze/certify", hedged with Draw(4, 0; 32);   erase the run
Load(kid, i)   (G0);   (G8) the record has its length and the name kid, begins with did and has values below q, and for each l signature l verifies on
               kid || l under the identity key of l, which is not blank, in that context. These N signatures are the certificate.
          (G9) i lies below N, and the string of step 13 begins with i, has its length and ends in Hk(store; kid, i, body; 32)
          No failure of Load changes anything
          In (G8) and in each (G9), kid = Hk(id; the record in the string)
Keys(row, S)   on the application's approval of the set; one call may take several pairs
          (G10) the row is listed, S rises, lies below N, holds i, has the row's size and is listed (or the count is 0);
               (G9) again, and kid is the one that passed (G8)
14  xhat, rhat from the body, centred, or by ShareAndRest on the seeds, with sid and salt from the bytes of (G9)
          (G11) on seeds, no draw fails, a second forming of xhat and rhat from the same draws is equal, and the value under drawn is the one in the body
    kappa = KeyCheck(rhat, D, row);   these, with g, the row, S, D and what section C3 derives from them, are the tested values
    Keys also gives the pair keys of the body and the own key Hk(own; kid, i, these pair keys in order; 32), for Glaze's hedge (hidden since N > T)
```

The signer of step 13 stops after a fixed number of attempts, no fewer than [the least bound of the standard](mldsa-interface.md#duties-of-every-construction) (1,000 in the crate), and the run then ends without a signature. [The quantum proof](../proofs/glaze-keygen-quantum.md#1-model-and-counts) counts calls under this cap.

The public key is pkEncode($`\rho`$, $`\mathbf{t}_1`$). All of $`\mathbf{t}`$ is public, and $`\mathbf{u}_0`$ is read centred. The coordinator forms the record from the values that it relays, by steps 4, 6, 11 and 12, and a verifier reads a record after (G0) and (G8). A party stores the description, the certificate and the string of step 13. Any process may run Load at any time, and a process signs only on a store that has passed it. It takes the list, the sets, the level, $`\rho`$, $`\mathbf{t}_0`$ and $`\mathbf{u}_0`$ from the description and the record, never from a request. The coordinator relays messages and holds no secret. No refusal names a party.

On an unchanged store the check in step 14 passes, since it is the program of (G5) run on the same integers. A failure of (G9), of (G11) or of the check there indicates a faulty store or build, or a passing fault. The party then acts as section C3 prescribes: it stops signing, and if a second run confirms the failure it drops its pools and signs no more under this key. (G5) runs each check once and, if the count of sets is 0, forms each rest once, so a passing fault there can pass a rest that fails. Step 14 then reveals this verdict under a live key, and a second run confirms it. (G9) and (G11) precede the check and reveal nothing about a rest, so after they fail a sound copy of the store or a sound build may be used again, provided nobody else can write to the store. Each of their verdicts does reveal whether a fault changed a value, so a fault that can be aimed leaks one bit per call, and [10,240 calls give the key](../code/experiments/attacks-glaze/variants/keygen-fault-aimed.toml) alongside four corrupt parties at 5 of 7. Three kinds of fault do this: a fault that sets or clears a bit, whose verdict reads this bit; a fault that [skips a step](../code/experiments/attacks-glaze/variants/keygen-fault-aimed-skip.toml) or changes a factor, in one forming or in Sum, whose verdict reads whether a value is zero; and [a fault in <i>Y</i>](../code/experiments/attacks-glaze/variants/keygen-fault-aimed-y.toml) between the two comparisons of the second forming, whose verdict can read low bits of $`Y`$. A refusal of memory that the build can detect, or a worker that does not run, ends a run or a call of Keys; it is not a fault and changes nothing. Whoever can write to a store of secrets counts as corrupting its party, since [a false store can load, and blind writes with loads read it](../code/experiments/attacks-glaze/tests/loads_store.rs), [also under a tag](definitions.md). Nobody else may therefore write to it.

For one description, the proof of security needs none of agree, drawn, guard, the second draw, the second forming and the tests of degree and size, if F is read through the first $`T`$ points. With at most $`N - T`$ corrupt parties, $`T`$ honest points fix F, so a false image ends the run. The bound on $`\mathbf{u}_0`$ refuses a long false part such as $`(\mathbf{x}, -\mathbf{A}\mathbf{x})`$, which would leave $`\mathbf{t}`$ unchanged and prevent honest sets from signing. The first four of these stop builds or passing faults that draw other pieces or noises from the same seeds, among the parties of a run and in a later process, or that change roots, seeds or entries between round 3 and step 13. They do not stop a build that changes Noise({i}) in all processes of party $`i`$, or a build that all honest parties run; only section 7 stops these. On a toy instance the first passes all tests of the run, the key signs, and the budget is 1.18 against 1.00.<sup>[measured](../code/calc/variants/glaze_keygen_inputs.py)</sup> No test of a run, of Load or of Keys compares the two ends of a pair key, which step 12 forms once. The second forming stops a passing fault in one of the two sums of a share or rest. It does not stop a false build, [a fault in what both sums share](../code/experiments/attacks-glaze/variants/keygen-fault-set.toml) (the set, the weights, a step that serves both), or a fault after the comparison. Outside version 3, Keys forms $`\kappa^{-1}`$ and $`\varphi`$ once (and in version 1 also $`\kappa`$), and in versions 2 and 4 it compares only $`\kappa_0`$ to $`\kappa_{127}`$, so a passing fault there skews every later nonce or score, and enough releases [reveal the rest](../code/experiments/attacks-glaze/tests/loads_groups.rs). In every version a group forms the samplers of the nonce once, and a fault there [has the same effect](../code/calc/security/attacks-glaze-bent-nonces.py). It also forms the numbers of the score, its level and its window once, so a fault there [can skew every later test](../code/calc/security/attacks-glaze-bent-tests.py).

**Version 3** makes [a key on small groups](glaze-groups.md), whose section $`n`$ is "K<i>n</i>" here. The description has the version byte 3 and the level byte 192, its list names rows of K2, and cd is that of K2. Holder sets have $`h`$ parties in place of $`m`$, and the member of rank $`x \bmod h`$ deals the seed at index $`x`$. Root, Part, Sum, Drawn and the check are those of K3. Values below $`p'`$ take the low 20 bits of 3 bytes a try, and pack20 writes them in 20 bits. We write kid′ for the name of the record of K5. It serves the inner tag, the name in the store and the own key only, and kid stays the name of step 12. The labels `point` and `cover` are new. Rounds 1 and 2, (G0) to (G4), step 6 up to the matrix, step 12, (G8) and the first line of (G10) stay, with no $`\mathbf{u}_0`$. The other steps read as follows.

```text
Round 1   step 1 also draws the own seed = Draw(6, 0; 32), which is never sent
Round 3   a_i = Part(i) on Draw(5, 0; 64)
          (G5) no draw fails, of Part, Sum, Drawn or a rest, the check of i passes, and a second draw of Part(i) and of Drawn(i) is equal
 7  j derives from i if (j - i) mod N < T;   P(i, j) = values below p' for l polynomials from Hk(point; salt, i, j, Root({i, j})) if so,
        and else from Hk(cover; salt, i, j, Root({i, j}))
    f_i has degree T - 1 or less modulo p', f_i(0) = the first part of a_i, and f_i(j + 1) = P(i, j) for each j that derives from i
    e_ij = pack20(f_i(j + 1) + P(i, j) modulo p') for each other j, and the empty string if j derives
 8  v_i = the image of a_i, +- values below q for k polynomials from Hk(mask; salt, {i, j}, Root({i, j})) for each j, as in step 8 above
 9  op_i = pack(v_i) || Draw(3, 0; 32);   send com_i, and e_ij || Hk(agree; salt, i, j, Root({i, j}), Sum(i, j), pack20(P(i, j)), e_ij; 32) to j
Round 4   (G6) the own com stands at index i, each value agree holds on e_ji, and each e_ji has values below p'
10  share = f_i(i + 1) + the sum over j of P(j, i) if i derives from j, and else of e_ji - P(j, i), modulo p';   send op_i
Round 5   (G7) each op_l opens com_l and has values below q
11  t = the sum of all v_l
13  body = the store of section K5, on the pair keys, seeds, share and Drawn(i), under the record of K5 for did, sid, salt, rho and t, which must pass the tests of a reader there;
    the share has no zero polynomial and the own seed is not zero, or the run ends before it writes and signs;
    a digest under guard of roots, seeds, Drawn(i) and the points or the share, taken in round 3 and again in round 4, must hold in the next round;
    the rest of step 13 stays
Load      (G0), (G8) with the tests of a reader in K5, which a verifier runs too, and (G9);   then the body is read as in K5, under the name for a run, and the keys of a set are formed as there;   no other call reads it
```

A file that changes these rounds or this store adopts these tests of step 13, of the dealer and of a writer only where it names them. A run accepts any seed from the party that deals it.

In this version the second forming covers steps 7 and 10. A party forms three values twice: each $`e_{ij}`$, the sum of the points that it keeps in round 3, and the share. A difference ends the run before any message leaves. The limits above still apply: both formings read one part and one list of roots, and in step 10 one kept sum and one reply. Each call of Keys in K5 forms the scaled share of its set twice and the rest once, with no second forming. A file that changes these rounds adopts this test only where it names it. Otherwise no test detects a passing fault in the forming of a sent point, of the kept sum or of the share, except a test of degree, as in [the tied form on paper](../proofs/glaze-group-keys.md#9-an-option-against-the-veto).

[Lemma 4 on small groups](../proofs/glaze-group-keys.md#3-what-stays-hidden) proves the rounds of its section 2 modulo $`q`$, and Corollary H1 of [the joined form on groups](../proofs/glaze-groups.md) carries this to $`p'`$ for one description; [Lemma 2 on second committees](../proofs/glaze-lasting-second.md#2-keys-among-many-lists) carries it to several descriptions. The steps here differ from those of the lemma as follows:

- roots, copies and parts take the labels of K3;
- the second draw covers Part and Drawn;
- points and share are formed twice;
- the body always holds the seeds;
- Keys tests the inner tag in place of (G9) and forms a rest once;
- agree also reads P;
- two names are used;
- Drawn reads cd and rests;
- steps 13 and (G8) test $`\mathbf{t}_1`$;
- step 13 and a load test the share for a zero polynomial and the own seed for zeros;
- guard is taken anew in round 4;
- the check names its passes by a digest of the seeds.

Unlike version 1, the proof needs agree, since without it the coordinator alone keeps a veto. The duties of K6 and of section 8 of the joined form are added to those of section 5, except those of a dealer and the serial in a description. Every rule on a name, on filing and on $`g`$ reads kid. After a failure on a secret, the rule of K6 applies. Builds must also pass K7. The positions of rejected tries in points and covers, the verdicts on points, on a share and on the own seed, and H_source of [the specification on small groups](glaze-groups.md), the digest that names the passes of the check, may be revealed.

[The limits of the key](../proofs/glaze-group-keys.md#7-rules-limits-and-open-steps) apply. One party can keep a veto or widen the key, by sending a point off its polynomial, sharing another vector, or adding a vector to its image, and the key is still certified. Under a veto, a set signs only if the author or the coordinator corrects the sum, or if the offsets cancel in it. A trial needs a coordinator that the group trusts, and it can miss. At every size, the $`N`$ cyclic runs of $`T`$ parties expose a lone author of false points. The author has $`N - T`$ free offsets, one at each party to which it sends a point. The $`k`$-th run without the author, counted onward from its position, is the first to contain its $`k`$-th receiver, at a weight that is nonzero modulo $`p'`$, so the offsets cancel in all these runs only if all are zero. A family whose sets without the author all miss one receiver lets an offset through there.<sup>proof; at three sizes [computed](../code/calc/variants/group_keys_trial.py)</sup> A false point that is not corrected stops the sets containing its honest receiver, so the trial identifies nobody. kid binds no point, so a replayed run can load another share under the true certificate. [A script](../code/calc/security/attacks-glaze-group-keys-runs.py) runs these attacks on the rounds of the proof modulo $`q`$: a false point, another vector, and another share under the certified kid.

At 17 of 25 a point is 4,480 bytes long, and a party sends eight of them. On triples a party sends 93 kB in all, receives 350 kB and stores 20 kB in addition to the description and the certificate.<sup>[measured](../code/glaze/keygen/tests/groups.rs)</sup>

## 5. What the caller must ensure

Sections G11 and C8 apply, with the run in place of the dealer, except for the dealer's test on all $`N`$ pair keys, which no run makes. The reservation of G11 concerns deals: a host accepts the key of its own run without a digest, and after step 13 no stored digest admits a deal under $`g`$. Keys replaces the sentences of G5, G11 (3), C3 and C8 that bar a party from forming a rest or from checking it at a request, since it repeats the integers and the pass of (G5). The duties below are added to these, and for most of them [the proof](../proofs/glaze-keygen.md#6-rules-and-limits) states what fails without them. The crate leaves the steps between its calls, the trial among them, to a host. [Table A of the proof](../proofs/glaze-keygen.md#the-host) gives their inputs and is binding.

- All parties, and all later processes on a store, run builds that pass section 7 on each kernel.
- The application approves each start and increments the count of runs on disk before the run starts, and [the count follows the seed to a new disk](../proofs/glaze-lasting-repeats.md#5-containment-and-guards). Each run takes 64 fresh secret bytes. A run is never stored, copied or resumed, and it is as secret as a store, including when it fails or stalls.
- The string of step 13 is durable before the signature leaves, and it is not dropped after a timeout. It is filed under kid and $`i`$, beside the description, and no later run replaces it, since the certificate may come from anyone at any time.
- The store stays secret and unchanged, and a party takes it only from its own run. The tag has no key apart from the store, so [anyone can write a string that loads under the true kid](../code/experiments/attacks-glaze/variants/keygen-limits.toml); its author knows all its values, and it lacks the pair keys shared with honest signers. The keyed tag of G11 and C8 covers the whole string and is written with it, before the signature leaves, and the host tests it at Load. Its key is durable before step 13, is not derived from the lasting seed, and is kept as long as any string under it. A copy of the store passes this test only under the same key, so a lost or damaged key ends every string under it.
- A lasting seed serves descriptions of this file and nothing else. The proofs cover several descriptions of versions 1 to 3 on one seed for static corruption and classical queries ([version 1](../proofs/glaze-keygen.md#4-several-descriptions), [versions 2 and 3](../proofs/glaze-lasting-second.md#4-proof-of-theorem-1)). The bounds for quantum queries ([version 1](../proofs/glaze-keygen-quantum.md), [versions 2 and 3](../proofs/glaze-lasting-quantum-keys.md#2-the-key-of-a-run)) cover one description, as does the guess of the corrupt set for version 1 ([limit 9 of the proof](../proofs/glaze-keygen.md#6-rules-and-limits)), so a key that rests on them takes seeds that serve its description alone. So does a key of a form whose own file asks for this. Together with a recording of round 1, the seed opens the seeds dealt to its party, so the party erases it, along with all runs in flight, once the last description that it is to serve has a key that the group uses. A later run then needs new keys and a new description. Until then [a read of the seed opens all recorded runs on all its descriptions](../code/experiments/attacks-glaze/variants/keygen-limits.toml).
- The key of a group is never listed as an identity key. Whoever forms a description refuses a [blank](definitions.md#blank-keys) identity key, under which (G8) fails.
- A certified key may sign badly, and more than $`N - T`$ corrupt parties can keep a veto on it. On a recentred class [one party can widen it](../code/experiments/attacks-glaze/variants/keygen-veto.toml), so that honest sets seldom or never sign while sets containing corrupt parties still do, and the group should therefore try several sets before it names a kid. One signature shows nothing, since most sets contain a corrupt party. The trial counts the fraction of blocks that sign, through a relay that the group trusts, since a signature does not identify its set. The trial runs on every class, recentred or not. Sets, rows, count and bar are fixed in advance, and the group names no kid whose fraction on some set lies below the bar of its row, which is set a margin below the rate of an honest key. This file fixes no rate, count of blocks or margin, and the group chooses count and bar before the first block. The count serves progress, no bound rests on it, and no proof covers the trial. A false share can pass the second forming (section 4), and some forms have none, so the group signs once with each listed set, on every class, before it names a kid. A trial signs one fixed string, which each party forms itself as the ASCII label glaze/trial followed by did and kid. The trial's signatures remain valid once the kid is named, and a stock verifier accepts them, so no application takes this string as a message. The trial finds a false share only beside honest parties, since releases on it reveal the hidden piece. Where all sets serve, no trial covers the shares that Keys forms later, and only (G11) and section 7 guard them. In version 3 this holds on each list, with the tests of K5 in place of (G11) and K7 beside section 7. Any $`T`$ parties can form the key, whether or not they are listed together.
- Several runs can certify several keys, so the group names the kid that it uses, with record and certificate, over the channel of the description, to parties and verifiers alike. It names one kid for a description and never a second, since a late or repeated announcement of the first would wipe the strings of the second. It tests (G8) before this single announcement. A host notes a named kid only for its own string whose record begins with the did of the channel that names it. No string is dropped and no seed is erased on the coordinator's word. A party wipes the strings of other runs only after its own Load of the named kid has passed, and erases a seed only after that, or once its application has given up the description. The wipe covers strings of that description alone, and a seed is kept while another description uses it; otherwise a key that loads on a second list ends the party's share of a key on the first. A host records $`g`$ under kid at step 13 and from then on refuses any other key under it, as section G11 requires. Step 13, Load, a drop and the acceptance of a dealt key run under one lock over all the host's processes, each with its test and its write as one act, and a Load that drops another key passes only once each process has dropped it. The lock covers only the test of $`g`$ and its write (at a step of the reservation, each test of [Table D of Glaze's proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) that reads the store, with its write): no process holds it while it verifies, sends or waits for another process, and it is released when the process that holds it ends. Such a Load writes kid with a mark that names the key it drops and holds fresh bytes as in G11, and it clears this mark and no other, under the lock, once each process has dropped the key or has ended. A Load that finds such a mark continues the drop, and passes only after that. A mark that names its own kid as the key to drop refuses it. Once (G8) and (G9) pass in Load, the host holds $`g`$ under this kid, or drops any other key under $`g`$ with everything that G11 lists and records $`g`$. A kid that never passed Load yields to one that does. A host with no line in a record drops no share for it, since a wholly corrupt group can certify any $`g`$. As a verifier it lets the record go before a deal under its $`g`$ only if it counts the description as fit. A false deal under a copied public key can therefore end a run, but it cannot bar a certified key. Groups and tables are built from the record of the host's own store.
- The application approves each set before Keys. Outside version 3, where all sets serve, one call makes all draws again. The tested values live in memory and serve their set and row alone. A host that keeps them loads them only in a process whose Load of kid has passed, so that (G0) precedes each check, and guards them as section C3 guards an entry, since a share under another set [reveals the hidden piece](../code/experiments/attacks-glaze/tests/loads_shares.rs), as an attack on a dealt key shows.
- Steps on secrets run in constant time. The following may be revealed: the verdicts of (G1), (G2), (G4), (G5), (G6), (G9), (G11) and of steps 13 and 14, the test at which (G5) fails, the positions of rejected tries in a mask, and [the trace](../proofs/signer-tries.md#1-what-time-shows) of an ML-DSA-87 signer, which tests hints after the low bits.
- The host sets a limit on address space, since a container's limit kills a process before it is wiped, and keeps a run out of swap and core files. It also gives each thread the stack size that the build names (1 MB in the crate), and runs all parts of the work in the party's process.

## 6. Sizes and work

A party sends $`192 + 1664(N - 1)`$ bytes, plus $`32(m - 1)`$ bytes for each seed that it deals, its opening, and a signature of 4,627 bytes. An opening is $`736k + 32`$ bytes long, or $`736(\ell + 2k) + 32`$ on a recentred class. In version 3 a dealt seed costs $`32(h - 1)`$ bytes, a party also sends $`N - T`$ points of $`640\ell`$ bytes, and an opening has $`736k + 32`$ bytes on each class. A record is 256 bytes longer than an opening, the description is $`4{,}160N + 66`$ bytes plus its list and sets, and the certificate is $`4{,}627N`$ bytes.

| Format; $`T`$ of $`N`$ | seeds; noises of a party | kB sent; received, at most | store in kB: all sets; for each listed set | MB hashed into roots in a pass |
|-|-|-|-|-|
| 65; 5 of 7 | 15; 7 | 19.6; 75.2 | 0.5; 16.2 | under 0.01 |
| 65; 7 of 10 | 84; 46 | 26.7; 109.8 | 2.7; 16.2 | 0.03 |
| 65; 11 of 15 | 1,001; 470 | 69.7; 190.0 | 32.1; 16.2 | 0.6 |
| 87; 13 of 19 | 18,564; 12,616 | 621.8; 971.0 | 594; 22.1 | 40 |
| 87; 17 of 25 | 735,471; 536,155 | 21,625; 21,565 | 23,535; 22.1 | 6,117 |

**Table 1.** Sizes in versions 1 and 2, with the certificate counted among the bytes received. The store is counted without pair keys and public strings.<sup>[computed](../code/calc/variants/glaze_keygen.py)</sup>

## 7. Test vectors

[The crate's vectors](../code/glaze/keygen/vectors) pin cd for the list of each centred row with $`N \gt T`$, and five whole runs at level 192: the lists (1, 101) with all sets and with two, (3, 103) and (4, 104) with all sets, and (25, 118, 119) with two sets of two sizes. Each run has the count 1. The lasting seed of party $`i`$ and the bytes of its run are 64 bytes of SHAKE256 on "harness/seed", 8 zero bytes and "vectors/party/i" or "vectors/run/i", with $`i`$ in decimal. Each run gives cd, the names in the record and kid, and digests (32 bytes of SHAKE256) of the description, all messages, the public key, the string of party 1, and the share, rest, $`\kappa`$ (at the last row of the list) and pair keys of the second member of one set. Values take 8 signed bytes there, and the own key stands at the own place. The digest of messages reads, for each round, all replies and then all messages, and last the certificate for each party. Each comes as a zero byte, a byte for the direction (1 from the party), the round from 0, the party and the length in 8 bytes each, and then its bytes. The first replies are empty. [The tests](../code/glaze/keygen/tests) name the sets. For version 2, in files of their own, they pin cd for each admitted row alone, and three runs at 7 of 10, on the lists (211) and (223) with all sets and on (201) with two, by kid and the same digests. Two lines pin draws on rows 221 and 222, as for rows 7 and 25 below. One line pins the share and rest of party 0 in the set of the first 13 parties on row 212, on the seeds below, where shares pass $`p'/2`$, and one those in the set of the last line below on row 213, where they pass $`q/2`$. Both give the share as its centred residue, in 8 signed bytes a value, and the program of Keys must meet them. For version 3 one run on the list (148) with all sets gives the description, the messages, the names, kid, the record of K5 and the string of party 1. Two more lines pin draws of party 0 on rows 7 and 25, with each seed 32 bytes of value 7 and sid and salt zero: that of the last set of each size, and psi under 64 bytes of value 7, at 4 bytes a value. On the same seeds three lines pin all rests of party 0 on the lists (1), (4) and (9, 10), by size and in the order of the idle sets. One line pins its share, not reduced, and rest in one set on row 26, and a last line its share in this set on row 12, where values pass $`3q/2`$, as the centred residue modulo $`q`$. These five lines take 8 signed bytes a value. Each program for rests must give the first three, and the program of Keys the last two. For the tossed form, one line pins cd for the list (221, 225), two pin did and kid of a run on (223) with the two sets of (201), and two pin those of a run of version 3 on (148) with the set of the first seven parties. The lines on the signature and on the key for tests serve this crate only.

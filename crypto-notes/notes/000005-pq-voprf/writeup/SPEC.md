# Sylvanite: specification

Sylvanite is a two-message post-quantum oblivious PRF with verifiable and partially oblivious suites. The encodings and the behaviour of conforming parties are specified in this document, with the aim that independent implementations compute the same keys, requests and outputs. The OPRF is specified in sections 1 to 10. Section 11 specifies how keys are referenced, listed and rotated and defines profiles for Privacy Pass tokens and for password hardening.

The [paper](../sylvanite.pdf) explains the construction and states the definitions, theorems and assumptions. A table of protocol symbols in the paper relates the names used here to those of the paper and of the [Lean proofs](../lean/README.md). Claims are mapped to their proofs in [SOUNDNESS.md](../SOUNDNESS.md). The constants are defined in params/suites.json. That file is normative, and the tables in section 2 and Appendix A are generated from it. The known answers in vectors/ were produced by the reference implementation in ref/ and cover sections 3 to 9. Section 11.5 has a single known-answer record, in code/sylvanite/tests/passwords_known.rs.

MUST, SHOULD and MAY are to be interpreted as in RFC 2119. Algorithms, limits, and statements in the indicative mood about what a party does are requirements as well.

## 1. Overview and notation

Each session is made up of a request and a response. The server holds a key k in F_p. It publishes a Module-LWE encryption of k along with a proof that it is well formed. The client evaluates the PRF at x by picking a random blind mu, computing an encryption of mu (k + x) homomorphically and proving that this ciphertext is well formed. The server decrypts it and replies with chi(mu (k + x)), where the *symbol* of z is chi(z) = z^gp for the exponent gp given in 2.1. Dividing by chi(mu) and hashing gives the client its output. The verifiable suites put further plaintexts, the *check slots*, into the same ciphertexts; each holds a dummy or a copy of the input under a fresh blind. The server returns a hash of the values in those slots, which a deviating server can only guess.

| suite | id | mode | tag | outputs per request | counterpart in RFC 9497 |
|---|---|---|---|---|---|
| P192T | 2 | plain | yes | 1 | POPRF without verifiability |
| V192 | 3 | verifiable | no | 1 | VOPRF |
| V192T | 4 | verifiable | yes | 1 | POPRF |
| B192 | 5 | batch | no | 31 | batched VOPRF |

No other id names a suite. The *verifiable suites* are V192, V192T and B192. *Verifiable mode* refers only to the first two of them. P192T is the *plain suite*; with an empty tag it corresponds to the OPRF mode of RFC 9497. The tag is a public byte string that both parties know (info in RFC 9497). In the suites without tags it is empty.

**Notation.**
- A word is an unsigned 64-bit integer, and LE64(w) is the 8-byte little-endian encoding of w. A string of words is identified with the concatenation of the encodings of its words. A digest has Nh bytes (2.1), a whole number of words. a || b is the concatenation of a and b. Reading bytes as words MUST fail unless the length is a multiple of 8. A quoted string is shorthand for its ASCII bytes.
- Indices start at 0. A range a..b is half-open (i in a..b means a <= i < b), and v[a..b] denotes the corresponding part of v. Both endpoints belong to a list written x_0, .., x_r. A list over several indices is ordered lexicographically, the last index varying fastest.
- floor and ceil are as usual. The value of x mod q is in 0..q. cent(x) denotes the integer in [-(q-1)/2, (q-1)/2] congruent to x mod q. brv(i, b) is i with its b low bits reversed. bit(i, t) = floor(i / 2^t) mod 2.
- R = Z[X]/(X^N + 1), R_q = R/qR and R_d = Z[Y]/(Y^d + 1). R_d is embedded in R via Y = X^s, where s = N/d. Coefficient i of a is written a[i]. Vectors and matrices of ring elements are flattened row by row, each element by ascending coefficient (for a^, by ascending index). ||a||^2 is the sum of the squares of the integer coefficients.
- F = Z/qZ and K = F[theta]/(theta^e - bK). An element of K is written as its e coefficients, lowest first. "Plane c" of a vector over K is the vector formed by the coefficients of theta^c of its entries.
- M^T is the transpose, taken without conjugation.
- A letter bound by a definition is local to that definition, as n is in 3.2 and in 5. Some similar symbols denote different objects: k (row width in 2.2 and 6 to 8) and k_b (PRF key); y0 (2.1) and y_0 (a mask; in 9.6 a response value); s, s0 (5) and s_0 (6.4); h (9.3) and h_i (6.1); gamma_i of 7.2 and gamma_j of 9.4; W of 5 and of 7 and 8.

## 2. Parameters

### 2.1 The PRF field and lengths

All suites share one field F_p, whose order is the norm of a short ring element. p is a prime with p - 1 = lp gp, and every prime factor of lp exceeds 2^25. For d in {256, 64}, t_d in R_d has norm p, t'_d in R_d satisfies t_d t'_d = p, and y_d in F_p satisfies y_d^d = -1 and t_d(y_d) = 0. A suite uses the values t, t' and y0 = y_d that correspond to its d. The constants other than t'_d, which t_d determines, are listed in Appendix A, and all are stored in suites.json as field.p, l, g and rings.d.t, t_prime, y0. The search that produces them is described in params/primes/README.md.

<!-- BEGIN lengths -->
| name | value | meaning |
|---|---|---|
| Nh | 56 | bytes of a digest, a seed and an output |
| Np | 83 | bytes of an element of F_p |
| Nw | 12 | words reduced mod p to hash or sample into F_p |
| bits of p | 662 |  |
<!-- END lengths -->

### 2.2 Suites

The names in the tables are used as follows.
- N and d are the degrees of R and R_d, and n is the rank. A request has G ciphertexts, each with a vector of m ring elements that holds the slots (4.2). f check slots are folded into one chunk (9.3). e and bK define K, and du and dv are the bits kept by compression (4.4).
- tau is the number of PRF key blocks k_b (2 in the suites with tags). In batch mode, reps is the number of check slots that repeat the input of each main slot (9.4 step 1).
- L and CL are the weight and the bound in (K2) of 9.1. Bd and Wd bound the projected vectors s_0 and s_1 of a request (7.1, 9.4 step 6). Fh2 bounds ||h~||^2 in TagLift (9.3).
- J_a, T_a^2 and zb_a are the rows, bound and width of projection a (6.4), with index g in the key proof. The parameters of the proofs are those of section 6; nu is the number of sumcheck rounds (7.2) and nrep the number of repetitions (8.3).
- A ladder fixes a Gaussian sampler and its width (5). The ladders lad_r (for r_g and e0_g), lad_w (for w_g), lad_y1 and lad_y2 (for the masks y_0 and y_1) and lad_beta (for Coset) are used in 9.4, and lad_g for the mask of the key proof in 9.1. kappa_beta is the argument kb of Coset (5, 9.4 step 3).
- The groups of the key proof, their bound F2 on the squared norm and their bit lengths fb and nb are those of 8.1. A spectral group is also bounded at each complex root of X^N + 1.

<!-- BEGIN suites -->
| shape | JSON key | P192T | V192 | V192T | B192 |
|---|---|---|---|---|---|
| N | deg | 256 | 512 | 512 | 512 |
| n | n | 9 | 7 | 7 | 7 |
| d | d | 256 | 64 | 64 | 64 |
| m | m | 1 | 5 | 5 | 8 |
| tau | tau | 2 | 1 | 2 | 1 |
| G | cts | 1 | 1 | 1 | 4 |
| ns | slots | 1 | 40 | 40 | 256 |
| n_main | n_main | 1 | 1 | 1 | 31 |
| reps | reps | 0 | 0 | 0 | 7 |
| f | fold | 1 | 20 | 20 | 1 |
| q | q | 2146959361 | 281255933378561 | 281255933378561 | 281255933378561 |
| qb | qb | 31 | 48 | 48 | 48 |
| gen | gen | 19 | 3 | 3 | 3 |
| e | e | 7 | 5 | 5 | 5 |
| bK | beta | 2 | 2 | 2 | 2 |
| du | du | 18 | 26 | 26 | 27 |
| dv | dv | 15 | 21 | 21 | 21 |

| bounds | JSON key | P192T | V192 | V192T | B192 |
|---|---|---|---|---|---|
| L | weight | 73 | 134 | 152 | 127 |
| J_0 | j1 | 264 | 272 | 312 | 496 |
| J_1 | j2 | 208 | 224 | 232 | 352 |
| T_0^2 | t1_sq | 31640000000000 | 7531000000000000000 | 12760000000000000000 | 37640000000000000000 |
| T_1^2 | t2_sq | 12500000000000000 | 4640000000000000000000000000 | 5718000000000000000000000000 | 54030000000000000000000000000 |
| zb_0 | zb1 | 22 | 31 | 31 | 32 |
| zb_1 | zb2 | 26 | 46 | 46 | 47 |
| Bd | B | 1769100 | 799910000 | 785130000 | 748750000 |
| Wd | W | 163090000 | 40709000000000 | 37209000000000 | 42048000000000 |
| CL | CL | 34770 | 16310000 | 19210000 | 16350000 |
| Fh2 | fh_sq | 975 | 0 | 30181480 | 0 |
| kappa_beta | kappa_beta | 52 | 52 | 52 | 52 |
| log2 width of lad_r | lad_r | 12.89 | 21.10 | 21.60 | 21.42 |
| log2 width of lad_w | lad_w | 18.91 | 35.53 | 36.06 | 36.20 |
| log2 width of lad_y1 | lad_y1 | 18.38 | 27.07 | 27.57 | 28.11 |
| log2 width of lad_y2 | lad_y2 | 23.10 | 40.80 | 41.24 | 42.13 |
| log2 width of lad_beta | lad_beta | 55.97 | 55.84 | 55.72 | 55.75 |
| log2 width of lad_g | pk.lad_g | 15.17 | 23.28 | 23.28 | 23.28 |

| client proof | JSON key | P192T | V192 | V192T | B192 |
|---|---|---|---|---|---|
| D | client.log_d | 2^14 | 2^14 | 2^14 | 2^14 |
| k | client.k | 34 | 59 | 73 | 117 |
| nr | client.rows | 97 | 113 | 127 | 270 |
| nu | client.mu | 7 | 7 | 8 | 9 |
| l | client.ell | 22 | 24 | 25 | 27 |
| eta | client.eta | 25 | 20 | 22 | 29 |
| gr | client.grind | 15 | 15 | 15 | 15 |

| key proof | JSON key | P192T | V192 | V192T | B192 |
|---|---|---|---|---|---|
| D | pk.log_d | 2^16 | 2^16 | 2^16 | 2^16 |
| k | pk.k | 64 | 128 | 128 | 128 |
| nr | pk.rows | 216 | 438 | 824 | 764 |
| l | pk.ell | 22 | 25 | 25 | 25 |
| eta | pk.eta | 31 | 29 | 29 | 29 |
| nrep | pk.rho | 7 | 5 | 5 | 5 |
| gr | pk.grind | 22 | 22 | 22 | 22 |
| J_g | pk.jg | 432 | 320 | 320 | 320 |
| T_g^2 | pk.tg2 | 109236458669 | 6345133100032350 | 6345132343044364 | 6345133100032350 |
| zb_g | pk.zbg | 18 | 26 | 26 | 26 |
| group 0: F2, fb, nb | pk.groups | 9576, 14, 23 | 36547, 16, 24 | 72679, 17, 25 | 58238, 16, 25 |
| group 1: F2, fb, nb | pk.groups | 585, 10, - | 13154, 14, - | 26100, 15, - | 33333, 16, - |
| group 2: F2, fb, nb | pk.groups | 1957, 11, - | 30181480, 25, - | 60362960, 26, - | 30181480, 25, - |

A group with nb = "-" is not spectral. Ladders and the tables bd are in Appendix A.

| bytes (informative) | JSON key | P192T | V192 | V192T | B192 |
|---|---|---|---|---|---|
| body | sizes.pk | 28824 | 291896 | 476216 | 540728 |
| pi_pk_mean | sizes.pi_pk_mean | 51277 | 123576 | 181480 | 172480 |
| pi_pk_max | sizes.pi_pk_max | 52224 | 124672 | 182576 | 173576 |
| ct | sizes.ct | 5664 | 18368 | 18368 | 91392 |
| proof_mean | sizes.proof_mean | 28522 | 43956 | 50880 | 91517 |
| proof_max | sizes.proof_max | 29464 | 44992 | 51968 | 92720 |
| request_mean | sizes.request_mean | 34186 | 62324 | 69248 | 182909 |
| request_max | sizes.request_max | 35128 | 63360 | 70336 | 184112 |
| response | sizes.response | 83 | 139 | 139 | 2629 |
| pk_max | - | 81050 | 416570 | 658794 | 714306 |
| request_least | - | 23480 | 50816 | 57344 | 170224 |
| request_loose | - | 40728 | 69632 | 76944 | 191392 |

A wrong answer passes the check slots with probability about p_max = 2^-39 (V192), 2^-39 (V192T), 2^-42 (B192).
<!-- END suites -->

Some JSON keys differ from the names used here (j1 is J_0, beta is bK, mu is nu, rho is nrep). The JSON key mode is 0 (plain), 1 (verifiable) or 2 (batch). request_least and request_loose are the least length and the loose maximum of a request, as 10.6 defines them, and are normative for 11.4. p_max is the probability for a single response, under a key accepted as in 9.2 and with rnd as in 9.4. The paper's bound on wrong outputs is p_max times the number of rejected responses after which all clients stop (10.4), plus a statistical term for each session and terms in the number of hash calls.

**Derived quantities and fixed constants.**
- A request has ns = G m s slots. Slots 0..n_main are the main slots, and the remaining ns - n_main are the check slots. The check slots are hashed in n_c = ceil((ns - n_main) / f) chunks, with n_c = 0 in plain mode.
- qb is the bit length of q. gen is the least primitive root mod q, and root(M) = gen^((q-1)/(2M)) mod q for M a power of two.
- kappa = 8. Caps: 32 Blind attempts, 256 KeyGen attempts, 64 tag tries, 256 tries per sampled element. kappa scales the cosines of 4.5 and 8.1.
- Inputs and tags are shorter than 65535 bytes.

**Conditions.** Every suite satisfies: N | 512; 2D | q - 1; theta^e - bK is irreducible; 2^(zb-1) <= (q-1)/2 for all zb; k >= 2 nu (client proof); k | N/2 and 1 < l <= k + 1, so that ex, the number of shifted mask rows per repetition in 8.3, is 3 (key proof); n La <= 2^17 in each Gauss call (5); 4 | J and 8 | c in each Bin call; ns = n_main in plain mode; n_main = 1 in plain and verifiable mode; ns - n_main - n_main reps >= reps in batch mode; 2^f is smaller than each prime factor of lp. params/check.py tests these conditions, along with the inequalities used in the proofs.

**Parameter digest and version.** pd is the Nh-byte prefix of SHAKE256("Sylvanite-v1-params" || js), where js is a canonical JSON text of the suite's constants in these tables and Appendix A. The function digest in params/check.py computes pd, and implementations use the value listed in Appendix A. The lengths from 2.1 and the constants given in the text are covered by the version byte. The version byte (0x01, in domain words and key encodings) MUST change whenever a normative constant or step changes.

## 3. Hashing and encodings

### 3.1 Domain words and hash functions

SHAKE256 (FIPS 202) is the only primitive used in sections 3 to 9. Its uses, apart from the derivation of seeds in 9.1, are separated by a domain word at the start of every call,

    tg(kind, index) = 0x53 * 2^56 + 0x01 * 2^48 + id * 2^40 + kind * 2^32 + index,

where id is the suite id, kind is a byte listed in the table below and index < 2^32; tg(kind) is short for tg(kind, 0). Kinds 0x3d, 0x3e, 0x7f and 0xbf are used by the security proofs and MUST NOT be assigned. Byte 7 of every such call is 0x53. The hashes for pd (2.2), derived seeds (9.1) and passwords (11.5) start with "Sylvanite-v1-", whose byte 7 is 0x74, and differ from each other in the byte after that text. Hashes that an application defines in addition to this protocol MUST have a value other than 0x53 in byte 7 and MUST NOT start with that text.

- H(tg, m) = SHAKE256(LE64(tg) || m), with Nh bytes of output, for a string of words m.
- HF(tg; f_1, .., f_r) = SHAKE256(LE64(tg) || LE64(len f_1) || f_1 || .. || LE64(len f_r) || f_r), with Nh bytes of output, for byte strings f_i; each len f_i is a count of bytes.
- HP(tg; f_1, .., f_r) takes the first Nw words of the same SHAKE256 output, reads them as a little-endian integer and reduces it mod p.
- Stream(tg, seed, sid) takes a digest seed and a word sid. It is the sequence of words in block_0 || block_1 || .., where block_j = SHAKE256(LE64(tg) || seed || LE64(sid) || LE64(j)), 136 bytes of output. A stream is opened at word 0 wherever Stream(..), Ch(..) or st(..) is written. Each read of a named stream (st, cs) continues where the previous read stopped, so that no word is read twice.

In the table, kid is the key identifier H(tg(KID), d_body || d_proof) of 9.1, where d_body and d_proof are the digests of body, the encoded public matrices, and of the key proof pi_pk. In CHECK, Y and Z are the encoded symbols of the main slots and of the folded check slots (9.5). In H2, F is not the field F but the encoded PRF symbol: enc(F_i) in Finalize (9.6) or enc(chi(z)) in Evaluate (9.7).

| kind | name | use | index |
|---|---|---|---|
| 0x00 | KID | H(d_body \|\| d_proof); H(body); H(pi_pk) | 0; 1; 2 |
| 0x01 | H1 | HP(kid, tag, input) | 0 |
| 0x02 | H2 | HF(kid, tag, input, F) | 0 |
| 0x03 | TAG_HASH | HP(kid, tag) | try |
| 0x04 | CHECK | HF(kid, tag, ct, Y \|\| Z) | 0 |
| 0x05 | KEYGEN_SEED | H(seed \|\| pd) | attempt |
| 0x06 | RHO | H(sigma) | 0 |
| 0x07 | BLIND_HEDGE | HF(rnd, kid, tag, input_0, ..) | 0 |
| 0x08 | BLIND_SEED | H(hedge) | attempt |
| 0x10 | X_A | Stream, seed rho | 0 |
| 0x11, 0x12, 0x13 | X_KEY, X_PRF_KEY, X_GUARD | Stream, KeyGen attempt seed | 0 |
| 0x18, .., 0x1d | X_SLOTS, X_W, X_BETA, X_R, X_E, X_Y | Stream, Blind attempt seed | 0 |
| sys + 0 | INIT | client: HF(kid, tag, eh, ct); key: H(pd \|\| body) | 0 |
| sys + 1 | ROOT | H(h_0 \|\| rt) | 0 |
| sys + 2 | LEAF | H(packed leaf) | D + x |
| sys + 3 | NODE | H(left \|\| right) | heap index |
| sys + 4 | ABSORB | H(h \|\| message) | round |
| sys + 5 | CHAL | Stream, seed h | round |
| sys + 6 | QUERY | Stream, seed h, sid = nonce | 0 |
| sys + 7 | COINS | Stream, attempt seed | 0 |

sys = 0x40 for the client proof and 0x80 for the key proof.

### 3.2 Packing

Encodings are canonical, meaning that each value has one accepted string.

Pack_b(v_0, .., v_(n-1)), for 0 <= v_i < 2^b, is the string of ceil(n b / 64) words that holds the integer sum v_i 2^(i b), ordered from the least significant word up. Unpack_b(n) reads ceil(n b / 64) words. It MUST fail if a word is missing, or if some bit at position >= n b is set. PackF = Pack_qb on elements of F; UnpackF MUST in addition fail if some v_i >= q. A "section" is one Pack call.

An element a of F_p is encoded as enc(a), which is Np bytes in little-endian order. Decoding MUST fail if the value is >= p.

### 3.3 Public sampling from a stream

- Unif(st) allows 256 tries: each takes a word, keeps its low qb bits, and returns the value if it is < q. If all 256 tries fail, Unif fails. Unif(st, n) makes n such calls in order and fails if one of them does.
- Bin(st, J, c), with 4 | J and 8 | c, is the J x c matrix in which entry (4 a + u, j) equals bit(B, 2u) - bit(B, 2u + 1) for u in 0..4. Here B is byte a c + j of the stream, taking each word's bytes in little-endian order.
- Query(h, nonce) is computed from st = Stream(tg(QUERY), h, nonce). Fail unless nonce < 2^32 and the low gr bits of the first word are all zero. Then, starting at the second word, repeat l times: read words until the low log2 D bits of a word form a value not chosen before, at most 256 tries, else fail. Return the l values sorted into ascending order.
- Grind(h) returns the least nonce < 2^32 whose first word passes, or fails if there is none. A prover MUST use this nonce and no other. A verifier accepts any nonce for which Query succeeds.
- WideP(st) reads Nw words from st and returns their value as a little-endian integer, mod p.

## 4. Arithmetic

### 4.1 NTT

For M a power of two, NTT_M maps a polynomial a over F of degree < M to the vector with entries NTT_M(a)[i] = a(pt_M(i)), i in 0..M, where pt_M(i) = root(M)^(2 brv(i, log2 M) + 1). This map is a ring isomorphism from F[X]/(X^M + 1) onto F^M, with inverse INTT_M. pt_M(M - 1 - i) = pt_M(i)^-1. a^ is short for NTT_N(a). t^-1 is the inverse of t in R_q (the inverse exists since p != q).

### 4.2 Slots

For a in R and i in 0..s, slot i of a is the element slot(a, i) of R_d whose coefficient at index c is a[i + s c], c in 0..d. Across G vectors a_0, .., a_(G-1) of m ring elements each, slot j = (g m + col) s + i refers to slot(a_g[col], i). The plaintext in a slot is read by the map pi on R_d, pi(a) = sum_c a[c] y0^c mod p, a ring homomorphism with kernel t R_d.

### 4.3 Fractions and lifts

Lift maps an element of F_p to a short preimage under pi. For mu in F_p and c in 0..d, let num_c = (mu t'[c]) mod p. Frac(mu)[c] = floor(2^128 num_c / p). num'_c is num_c if 2 num_c < p, and num_c - p if not. Lift(mu) = (t num') / p, with the arithmetic done in R_d; this division is exact, and pi(Lift(mu)) = mu. Bit 127 of Frac(mu)[c] is set exactly when 2 num_c > p. Lift can also be computed by rounding the product of t and the centred top 64 bits of Frac.

### 4.4 Compression

Compress_b(x) = floor((2^(b+1) x + q) / (2 q)) mod 2^b for x in 0..q. Decompress_b(y) = floor((q y + 2^(b-1)) / 2^b) for y in 0..2^b. Both are applied coefficientwise.

### 4.5 Cosines

COS[u] = round(2^9 cos(pi u / 512)) for u in 0..257 (values in Appendix A; the rounding never has to break a tie). T takes an integer u and forms v = (512 / N) u mod 1024, replacing v by 1024 - v if v > 512. Then T(u) = COS[v] if v <= 256 and -COS[512 - v] otherwise, so |T(u) - 2^(kappa+1) cos(pi u / N)| <= 1/2.

## 5. Secret samplers

Each sampler reads a fixed number of words from its stream, in order. A narrow base Gaussian is sampled from tables, and wider Gaussians are obtained from it by ladders of convolutions.

**Tables.** Let w_0 = 1, w_j = 2 (2045/2048)^(j^2) for 1 <= j <= 255, and Z = sum w_j (all exact rationals). a_j is floor(2^31 w_j / Z) when j < 96 and 0 when j >= 96, and Rm = 2^31 - sum a_j = 549. b_j = floor(2^127 (2^31 w_j / Z - a_j) / Rm), after which 2^127 - sum b_j is added to b_0. FAST[j] = a_0 + .. + a_j for j in 0..96; SLOW[j] = b_0 + .. + b_j for j in 0..255. A width s refers to the weight exp(-pi x^2 / s^2), and the base width is s0 = sqrt(pi / ln(2048/2045)).

**Base(st, M)**, for M <= 2^17, reads 32 + ceil(M/2) words c_0, c_1, ... For i in 0..16 it computes u = floor((c_(2i+1) 2^64 + c_(2i)) / 2) and pool_i = #{j : SLOW[j] <= u}. Each subsequent word is split into two 32-bit values, the low half first. For each of the first M values x, mg = #{j : FAST[j] <= floor(x/2)}; if mg = 96, mg is replaced by the next unused pool entry, or by 0 if none remains; the output is -mg when x is odd and mg otherwise.

**Ladder.** A ladder is a list of La - 1 pairs (z1, z2), with W_0 = 1 and W_j = z1^2 W_(j-1) + z2^2. In every ladder, z1, z2 > 0, gcd(z1, z2) = 1, W_j <= 82 W_(j-1), and outputs are at most 2^61 in size (mx_0 = 255, mx_j = z1 mx_(j-1) + 255 z2). The width of a ladder is s0 sqrt(W), with W the last of the W_j.

**Gauss(lad, st, n).** Let x = Base(st, n La). Output i is the value of y obtained by starting from y = x[i La] and setting y = z1 y + z2 x[i La + j] at each step j = 1, .., La - 1.

**Coset(lad, kb, c, st)** takes n 128-bit values c_i and requires 1 <= kb <= 60 and a ladder of width at least max(2^55.5, 6 * 2^kb). It draws X = Gauss(lad, st, n) and then reads n more words v_i. top = floor(c_i / 2^(128 - kb)) - 2^kb floor(c_i / 2^127); fr = floor(c_i / 2^(64 - kb)) mod 2^64; up is 1 if v_i < fr and 0 otherwise. Output i is floor((X_i - top - up + 2^(kb - 1)) / 2^kb).

**CBD2(st, n)** reads ceil(n/16) words. Output i is b0 + b1 - b2 - b3, with b_u equal to bit 4 (i mod 16) + u of word floor(i/16).

**Bits(st, n)** reads ceil(n/64) words. Output i is bit i mod 64 of word floor(i/64).

**Shuffle(st, v)** reads |v| words c_i. For i = 0, 1, .., it sets j = floor(c_i (i + 1) / 2^64) and swaps v[i] with v[j].

## 6. Proof core

Both proofs commit to rows of polynomials with a Merkle tree, test their degree, send masked projections of the vectors that must be short, and open the tree at positions determined by grinding. These steps are common to both proofs and are specified here. The rounds that check the algebraic constraints differ and are specified in sections 7 and 8.

Each proof has its own sys and its own parameters (D, k, nr, l, eta, gr): D leaves, row width k, nr witness rows, l opened positions, eta degree-test masks, gr grinding bits. With dg = k + l, a row is a polynomial over F with D1 = dg + 1 coefficients. A proof is a string of words, with its sections in the order in which they are sent. The prover's coins come from cs = Stream(tg(COINS), sigma, 0) for the attempt seed sigma. "Restart" means that the party abandons this attempt seed and continues with the next attempt of 9.1 or 9.4, reusing and releasing nothing that came from the seed. Any failure of Unif, Query or Grind causes the prover to restart and the verifier to reject.

### 6.1 Transcript

h_1 = H(tg(ROOT), h_0 || rt). Round i = 0, 1, .. has the challenge streams Ch(i, sid) = Stream(tg(CHAL, i), h_(i+1), sid) and the message words msg_i, exactly as sent, and h_(i+2) = H(tg(ABSORB, i), h_(i+1) || msg_i). The last such value, after the final round, is h_last. h_0 is set in 7.1 and 8.1, and rt is the root of 6.2.

### 6.2 Commitment

For rows P_0, .., P_(nt-1) and each x in 0..D, node[D + x] = H(tg(LEAF, D + x), PackF(P_0(pt_D(x)), .., P_(nt-1)(pt_D(x)))). Then node[i] = H(tg(NODE, i), node[2i] || node[2i + 1]) for i = D - 1, .., 1. rt = node[1] is sent first. The last eta rows are the masks M_0, .., M_(eta-1). The nq = nt - eta rows before them are under test, and rows 0..no are opened (nt and no are set in 7.2 and 8.3).

### 6.3 Round 0, degree test

Gamma = Unif(Ch(0, 0), eta nq), indexed so that Gamma[j][i] sits at position j nq + i. C_j = M_j + sum_(i < nq) Gamma[j][i] P_i. msg_0 = PackF(C_0[0..D1], .., C_(eta-1)[0..D1]) is one section.

### 6.4 Round 1, projections

Projection a (a = 0, 1 in the client proof, a = 0 in the key proof) has J_a rows, vector s_a over F of length c_a, mask y_a in F^(J_a), bound T_a^2 and width zb_a. Then R_a = Bin(Ch(1, a), J_a, c_a) and z_a = cent(R_a s_a + y_a). Unless -2^(zb_a - 1) <= z_a[i] < 2^(zb_a - 1) for all i and ||z_a||^2 <= T_a^2, the prover restarts. msg_1 concatenates the sections Pack_(zb_a)(z_a + 2^(zb_a - 1)). The verifier rejects unless ||z_a||^2 <= T_a^2. That sum is over the integers and MUST NOT wrap or trap: on hostile input it can reach J_a 2^(2 zb_a - 2), which exceeds 64 bits in some suites.

### 6.5 Openings

nonce = Grind(h_last) and pos = Query(h_last, nonce). The prover sends the word nonce, then one section PackF of P_i(pt_D(x)) for x in pos ascending, i in 0..no (position-major), the *columns*, and then the siblings. To produce the siblings, start from cur = (D + x for x in pos) and, log2 D times, scan cur from left to right: where cur[u] is even and cur[u+1] = cur[u] + 1, take both; otherwise send node[cur[u] xor 1]; in either case append floor(cur[u] / 2) to the next list.

At each x the verifier derives the nq - no unopened tested values by the rule of 7.3 or 8.4 and sets M_j(x) = C_j(x) - sum_(i < nq) Gamma[j][i] P_i(x). It hashes the leaves and recomputes the root by the same scan, and it rejects unless that root equals rt and every word of the proof has been consumed.

## 7. Client proof

The client proves that its ciphertext has a short opening. Since the constraints are linear, the projections are followed by a masked sumcheck over the rows, which checks one random combination of the constraints.

### 7.1 Relation

Public: the NTT forms (4.1) A^, B^, U^, V^ of the public matrices of 9.1; kid; tag; (h, h~) = TagLift(kid, tag) (9.3) if tau = 2; and ct = cu || cv (9.4). For g in 0..G, u_g = Decompress_du(cu_g) in R_q^n and v_g = Decompress_dv(cv_g) in R_q^m. h_0 = HF(tg(INIT); kid, tag, eh, ct), where eh is enc(h) if tau = 2 and is empty otherwise. The verifier MUST compute h_0 itself.

Witness: r_g in R_q^n, beta_g in R_q^(tau m), y_0 in F^(J_0), y_1 in F^(J_1). If tau = 2, beta_g = (beta_(g,0), beta_(g,1)) in blocks of m. The committed vector is

    W = (r_0, .., r_(G-1), beta_0, .., beta_(G-1), y_0, y_1, 0, .., 0) in F^(nr k),  nr = ceil((G N (n + tau m) + J_0 + J_1) / k).

Over R_q, the derived values are e_g = u_g - A^T r_g - U beta_g, wh_g = t (v_g - B^T r_g - V beta_g) and, if tau = 2, e'\_g = t^-1 (beta_(g,1) - h~ beta_(g,0)). Both t and h~ are embedded in R, and L is the weight of 2.2. The projected vectors, of lengths c_0 = G N (2n + 2 tau m + (tau - 1) m) and c_1 = G m N, are

    s_0 = (r_0, .., r_(G-1), e_0, .., e_(G-1), beta_0, .., beta_(G-1), L beta_0, .., L beta_(G-1), [e'_0, .., e'_(G-1) if tau = 2]),
    s_1 = (wh_0, .., wh_(G-1)).

### 7.2 Prover

Let nu be the least integer such that nr + 2 nu <= 2^nu, and let top = 2^nu - 1. There are 2 nu reserved indices: res(0) = 0, res(top) = 1 and, for j = 1, .., nu - 1, res(2^(nu-j)) = 2j and res(top - 2^(nu-j)) = 2j + 1. For i in 0..nr, idx(i) is the i-th non-reserved integer of 0..2^nu in ascending order. For r = (r_1, .., r_nu) in K^nu, eq(r, i) = prod_(j in 1..nu+1) (r_j if bit(i, nu - j) = 1, else 1 - r_j).

1. Rows, with nt = nr + 2e + eta, nq = nr + 2e and no = nr + e. For i in 0..nr: P_i[c] = W[i k + c] for c < k and P_i[k..D1] = Unif(cs, l + 1). Each remaining row is then Unif(cs, D1), in order: e rows holding the planes of U1 in K[X], e rows holding the planes of U0, then M_0, .., M_(eta-1). Set U0[0] = -U1[1] in each plane. Commit (6.2), then run rounds 0 and 1 (6.3, 6.4).
2. Let J = J_0 + J_1 and take Unif(Ch(2, 0), e J), whose element c J + i is coefficient c of gamma_i in K. Let z = (z_0, z_1) mod q, and let a in K^(nr k), tv in K be the unique values, with a = 0 on the padding, such that for every W

        <a, W> - tv = sum_i gamma_i ((R_0 s_0 + y_0, R_1 s_1 + y_1)_i - z_i).

   Define tables over i in 0..2^nu with entries in K^k: ta(idx(i)) = a[i k .. (i+1) k], ta(i) = unit vector number res(i) for reserved i, and 0 elsewhere; tw(idx(i)) = P_i[0..k], tw(0) = U0[0..k], tw(top) = U1[0..k], and 0 elsewhere.
3. For j = 1, .., nu, with half = 2^(nu-j): c0 = sum_(i < half) <ta(i), tw(i)>, c2 = sum_(i < half) <ta(i + half) - ta(i), tw(i + half) - tw(i)>. msg_(1+j) = PackF(c0, c2) consists of 2e elements in a single section. r_j = Unif(Ch(2 + j, 0), e), taken as an element of K; if r_j is 0 or 1, restart. For i < half, replace ta(i) by ta(i) + r_j (ta(i + half) - ta(i)), and update tw in the same way.
4. Vp = sum_(i < nr) eq(r, idx(i)) P_i + eq(r, 0) U0 + eq(r, top) U1 in K[X]. msg_(2+nu) = PackF(plane 0 of Vp[0..D1], .., plane e - 1) forms a single section.
5. Produce the openings (6.5) with h_last = h_(nu+4).

Proof: rt || C || z_0 || z_1 || nu sumcheck sections || Vp || nonce || columns || siblings.

### 7.3 Verifier

Parse all sections canonically and recompute the transcript. Check the norms of z_0 and z_1, that no r_j is in {0, 1}, and Query. At each x in pos, with X = pt_D(x), let U0(X) = eq(r, 0)^-1 (Vp(X) - sum_i eq(r, idx(i)) P_i(X) - eq(r, top) U1(X)); its e planes, plane 0 first, are the unopened values. Check the root (6.5) and compute a and tv. Set cl = tv, and for j = 1, .., nu set cl = c0 + (cl - 2 c0 - c2) r_j + c2 r_j^2. Accept iff

    cl = sum_(i < nr) eq(r, idx(i)) <a[i k .. (i+1) k], Vp[0..k]> + sum_(reserved i) eq(r, i) Vp[res(i)].

This order of checks (lengths, norms, grinding, root) rejects forgeries early and SHOULD be kept, although it does not affect the verdict.

## 8. Key proof

The server proves once per key that U and V encrypt a key with short randomness, where the randomness is bounded in norm and, for P_r and P_u, also at every complex root of X^N + 1. The bounds are certified by bit decompositions, which keeps the degree of the constraints at most two.

### 8.1 Witness and certificate

Public: body = rho || B^ || U^ || V^ (section 9.1) and h_0 = H(tg(INIT), pd || body). Hf = N/2, and k divides Hf. The ne = 2 n tau m + tau m^2 + tau secret ring elements E_0, .., E_(ne-1) are, in order, P_r (n x tau m), P_u (n x tau m), P_v (m x tau m) and k~_0, .., k~_(tau-1), the lifts k~_b = Lift(k_b) of the PRF key blocks (9.1) embedded in R. Group 0 is P_r and P_u, group 1 is P_v, group 2 is the k~. Each group has constants F2, fb and, if it is spectral, nb and bd[0..d/2]. cls(i) = i mod d if that is < d/2, and d - 1 - (i mod d) otherwise.

For each group let Gr = sum over its elements of E conj(E) in R, where conj(X) = X^-1, and let g_j = Gr[j] for j in 0..Hf (integers). The certificate values are
- F2 - g_0, which must lie in 0..2^fb;
- if the group is spectral, for i in 0..Hf: bd[cls(i)] - 2^kappa g_0 - sum_(j in 1..Hf) T(j (2i + 1)) g_j, which must lie in 0..2^nb.

(K1) holds iff all of them are in range. The committed vector W in F^(nr k) is the concatenation of
1. for each element E: E^[0], .., E^[Hf - 1], E^[N - 1], .., E^[Hf] (so E^[c] and E^[N - 1 - c] are Hf apart);
2. for each spectral group: g_0, .., g_(Hf-1);
3. the guard mask y_0 of the projection (J_g values), then zeros until the length is a multiple of k; call this offset bo;
4. for each group in order, the fb bits of its first value and then the nb bits of each further value, least significant bit first; then zeros until the length is a multiple of k.

The length of this concatenation is nr k. The prover commits zeros as padding. No constraint requires the padding to be zero (item 6 of 8.2 only makes the padding after the bits 0 or 1), and security does not rely on it. The projected vector s_0 is the coefficient vector of (E_0, .., E_(ne-1)), which equals INTT_N of part 1, with J_0 = J_g, T_0^2 = T_g^2 and zb_0 = zb_g.

### 8.2 Constraints

The constraints are listed below in order. Each has the form lhs = rhs, where lhs is a polynomial in the entries of W. E^, g, y and bits denote entries of W, and coef(E) = INTT_N(E^).
1. i in 0..J_g: (R_0 s_0)_i + y_0[i] = z_0[i].
2. b in 0..tau, j in 0..N such that s does not divide j: coef(k~_b)[j] = 0.
3. i in 0..n, j in 0..tau m, c in 0..N: sum_a A^[a][i][c] P_r^[a][j][c] + P_u^[i][j][c] = U^[i][j][c].
4. i in 0..m, j in 0..tau m, c in 0..N: sum_a B^[a][i][c] P_r^[a][j][c] + P_v^[i][j][c] + [j mod m = i] (t^-1)^[c] k~_(floor(j/m))^[c] = V^[i][j][c].
5. Group by group, in order, with S_c = sum over its elements of E^[c] E^[N - 1 - c] and bits(.) = sum_u 2^u b_u over the bits of that value:
   - spectral groups: for c in 0..Hf, S_c - g_0 - sum_(j in 1..Hf) (pt_N(c)^j + pt_N(c)^-j) g_j = 0; then g_0 + bits = F2; then, for i in 0..Hf, 2^kappa g_0 + sum_(j in 1..Hf) T(j (2i + 1)) g_j + bits = bd[cls(i)];
   - other groups: Hf^-1 sum_(c < Hf) S_c + bits = F2.
6. i in bo..nr k: W[i]^2 - W[i] = 0.

There are nc = J_g + tau (N - d) + (n + m) tau m N + (2 Hf + 1 per spectral group, 1 per other group) + (nr k - bo) constraints. For a vector x in F^nc, sum x_u lhs_u = sum_i a[i] W[i] + sum_((i, i')) sum_(c < k) delta_(i,i')[c] W[i k + c] W[i' k + c]. In this sum, (i, i') runs over the row pairs (i, i + Hf/k) with i in the first half of an element of part 1, and over (i, i) for rows from bo/k on. tv = sum x_u rhs_u. For v in F^k, I(v) = INTT_k(v) is a polynomial of degree < k.

### 8.3 Prover

DQ1 = 2 dg + k, ex = ceil((DQ1 - D1) / k), sh(u) = min((u + 1) k, DQ1 - D1) for u in 0..ex, and hs(f) = sum_i (-1)^i f[i k].
1. Rows, with nt = nr + nrep ex + nrep + eta, nq = nr + nrep ex + nrep and no = nr + nrep ex. For i in 0..nr, P_i = I(W[i k .. (i+1) k]) + (X^k + 1) b_i, where b_i = Unif(cs, l + 1) is read as coefficients. The remaining rows are each Unif(cs, D1), in this order: Bm_(j,u) at row nr + j ex + u, then Am_0, .., Am_(nrep-1), then M_0, .., M_(eta-1). Define Tm_j = Am_j + sum_u X^sh(u) Bm_(j,u) and subtract hs(Tm_j) from Am_j[0]. With the updated Am_j, hs(Tm_j) = 0. Commit, then run rounds 0 and 1.
2. Draw Unif(Ch(2, 0), nrep nc). Its elements j nc .. (j+1) nc make up x_j, and x_j fixes a_j, delta_j and tv_j. Q_j = Tm_j + sum_(i < nr) I(a_j[i k .. (i+1) k]) P_i + sum_((i,i')) I(delta_(j,(i,i'))) P_i P_i'. msg_2 = PackF(Q_0[0..DQ1], .., Q_(nrep-1)[0..DQ1]), all in one section.
3. Produce the openings (6.5) with h_last = h_4.

Proof: rt || C || z_0 || Q || nonce || columns || siblings.

### 8.4 Verifier

Parse canonically, recompute the transcript, and check the norm of z_0 and Query. Reject unless k hs(Q_j) = tv_j for all j. At each x in pos, with X = pt_D(x), recover Am_j(X) = Q_j(X) - sum_u X^sh(u) Bm_(j,u)(X) - sum_i I(a_j[..])(X) P_i(X) - sum I(delta_j)(X) P_i(X) P_i'(X). Check the root (6.5).

## 9. Protocol

### 9.1 Key generation

KeyGen(seed) takes a secret, uniformly random seed of Nh bytes. For attempt a in 0..256:
1. sigma = H(tg(KEYGEN_SEED, a), seed || pd), and from it rho = H(tg(RHO), sigma). A^[i][j] = Unif(Stream(tg(X_A), rho, i n + j), N) for i, j in 0..n.
2. S (n x m), E (n x m), P_r (n x tau m), P_u (n x tau m) and P_v (m x tau m) each come from one call of CBD2 on Stream(tg(X_KEY), sigma, sid), with sid 0 for S, sid 1 for E, sid 2 for P_r, sid 3 for P_u and sid 4 for P_v. k_b = WideP(Stream(tg(X_PRF_KEY), sigma, b)) and k~_b = Lift(k_b) for b in 0..tau. Kt is the m x tau m matrix that is zero except for Kt[i][b m + i] = k~_b.
3. B = A S + E, U = A^T P_r + P_u and V = B^T P_r + P_v + t^-1 Kt over R_q. body = rho || PackF(B^) || PackF(U^) || PackF(V^).
4. Restart unless both (K1) (section 8.1) and (K2) hold. (K2) requires that, for G' = t (E^T P_r - S^T P_u + P_v) + Kt over R, the inequality L^2 (||t E_i||^2 + ||t S_i||^2) + ||G'_i||^2 <= CL^2 holds for every i in 0..m. E_i and S_i are columns, and G'_i is row i (all tau m entries).
5. y_0 = Gauss(lad_g, Stream(tg(X_GUARD), sigma, 0), J_g). pi_pk is the key proof (section 8) with attempt seed sigma. Its prover can restart.
6. d_body = H(tg(KID, 1), body), d_proof = H(tg(KID, 2), pi_pk) and kid = H(tg(KID), d_body || d_proof). Return pk and sk.

A failure of Unif in step 1 also causes a restart. After 256 attempts, KeyGen fails with KeyGenError. A seed MUST be used with one suite and for one purpose only.

**Encodings** (in bytes; 0x01 is the version byte, and id and a are one byte each):
- pk = 0x01 || id || body || pi_pk.
- sk = 0x01 || id || seed || a || d_proof || kid, which is 3 + 3 Nh bytes.
- ek = 0x01 || id || kid || enc(k_0) [|| enc(k_1)], which is 2 + Nh + Np tau bytes. This evaluation key is for parties that run Evaluate but not BlindEvaluate, and its holder can compute every output under every tag. k_0 + h k_1 MUST NOT be stored or exported.
- pk and request are not self-delimiting. In any message they either come last or carry a length.

**Loading.** Any failure is DeserializeError.
- Loading sk or ek MUST check the length, the version and the id.
- Loading sk reruns steps 1-3 for the stored a. It MUST recompute kid from body and d_proof and compare it with the stored kid, and it MUST recheck (K2), but not (K1).
- Loading ek decodes the k_b (3.2). ek SHOULD be stored with integrity protection, or checked against a recorded output after loading, because nothing binds the k_b to kid, and any party can compute the outputs if k_b is 0, or mostly 0.

**Derived seeds.** An application with a master secret of at least Nh bytes derives seed = SHAKE256("Sylvanite-v1-DeriveKey" || 0x00 || id || LE64(len master) || master || label), with Nh bytes of output. A shorter master is InvalidInput. This function corresponds to DeriveKeyPair in RFC 9497. The proofs cover no other derivation, and they assume a master of Nh uniform bytes that is used for one suite, is never corrupted and takes each label once. id 0 is reserved for checksums of stored keys.

### 9.2 Key validation

The privacy of a request depends on validation, since under a key without a valid proof a single request can reveal the input. The version and the suite come from the client's configuration and are never taken from the server. ValidateKey(pk) performs these steps:
1. Check that the version byte is the configured version (for an existing record of section 11, the version given in 11.2) and that the suite byte is the configured suite.
2. Unpack rho, B^, U^ and V^ canonically and expand A^.
3. Verify pi_pk (8.4) against the parameters configured in the client, then compute kid.

If any step fails, ValidateKey fails with InvalidKey. A client MUST NOT run Blind under a key unless
- (a) it has run ValidateKey on that key, or
- (b) kid appears on a list of validated key ids that the client trusts for its own privacy (compiled into the client, for example), and the client has done steps 1 and 2 and has recomputed kid from body and d_proof.

Caching of validated keys is specified in 11.1.

### 9.3 Inputs and tags

Blind and Evaluate fail with InvalidInput, and BlindEvaluate fails with InvalidRequest, if an input or a tag is too long, or if tau = 1 and the tag is not empty.
- TagLift(kid, tag) applies when tau = 2. For c in 0..64 it computes h = HP(tg(TAG_HASH, c); kid, tag) and h~ = Lift(h), and it returns (h, h~) as soon as ||h~||^2 <= Fh2. After 64 tries TagLift fails with InvalidInput (InvalidRequest in BlindEvaluate). h_1' denotes h, and h_0' = 1 in every suite.
- x(input) = HP(tg(H1); kid, tag, input). If x = 0, the error is InvalidInput.
- chi(z) = z^gp mod p.
- For values z_j with j in n_main..ns, chunk u (u in 0..n_c) is fold_u(z) = prod_i z_(n_main + u f + i)^(2^i), the product running over i in 0..f with n_main + u f + i < ns.

### 9.4 Blind

The argument rnd of Blind(pk, tag, input_0, .., input_(n_main-1), rnd) is Nh fresh uniform bytes. Any other number of inputs, or any other length of rnd, is InvalidInput (10.3). Compute (h, h~) = TagLift(kid, tag) if tau = 2, x_i = x(input_i) and hedge = HF(tg(BLIND_HEDGE); rnd, kid, tag, input_0, .., input_(n_main-1)). Each attempt a in 0..32 uses sigma = H(tg(BLIND_SEED, a), hedge) and st(kind, sid) = Stream(tg(kind), sigma, sid), and does the following:
1. Slot sources. src[j] = j for j < n_main. In verifiable mode, b = Bits(st(X_SLOTS, 0), ns - 1), and src[1 + i] = 0 if b_i = 1, else none. Batch mode instead uses v = Shuffle(st(X_SLOTS, 0), (0 repeated reps times, 1 repeated reps times, .., n_main - 1 repeated reps times, then none up to length ns - n_main)) and src[n_main + i] = v[i].
2. w_g = Gauss(lad_w, st(X_W, g), m N), read as m ring elements, and gamma_j = pi(slot j of w). If any gamma_j is 0, restart. A slot j whose src[j] is not none gets mu_j = gamma_j / x_(src[j]) and blind_j = mu_j. A slot with src[j] = none gets mu_j = 0 and blind_j = gamma_j.
3. For each g in 0..G and each b in 0..tau, c lists Frac(h_b' mu_j) for the m s slots j of ciphertext g in ascending order (d values each), and kv = Coset(lad_beta, kappa_beta, c, st(X_BETA, g tau + b)). Writing kv_j for the d values of slot j, the slot of beta_(g,b) that corresponds to slot j is t kv_j + Lift(h_b' mu_j) in R_d.
4. r_g = Gauss(lad_r, st(X_R, g), n N) and e0_g = Gauss(lad_r, st(X_E, g), n N). cu_g = Compress_du(A^T r_g + U beta_g + e0_g) and cv_g = Compress_dv(B^T r_g + V beta_g + t^-1 w_g), both over R_q. cu = Pack_du(cu_0, .., cu_(G-1)), cv = Pack_dv(cv_0, .., cv_(G-1)) and ct = cu || cv.
5. y_0 = Gauss(lad_y1, st(X_Y, 0), J_0) and y_1 = Gauss(lad_y2, st(X_Y, 1), J_1). Compute proof, the client proof of section 7, with attempt seed sigma. Its prover can restart.
6. Restart unless ||cent(s_0)||^2 <= Bd^2 and ||cent(s_1)||^2 <= Wd^2 (7.1). This check is made after step 5 has succeeded, and not before.
7. Return request = ct || proof and state = (kid, tag, inputs, src, blind, ct).

If none of the 32 attempts returns, Blind fails with BlindError. The state is secret and MUST be used in at most one Finalize.

Every call MUST take rnd from the system generator. A server that knows rnd can use the request to search a dictionary for the inputs, and a correct guess reveals the check slots, after which an incorrect response passes Finalize. If rnd is repeated under one key and tag, equal inputs give identical requests and copies of one state, and the proofs do not cover such calls.

### 9.5 BlindEvaluate

BlindEvaluate(sk, tag, request):
1. Separate ct (G N (n du + m dv) / 8 bytes) from the proof. If tau = 2, run TagLift. Verify the proof (7.3). If any of this fails, return InvalidRequest and nothing else. S MUST NOT be touched before the proof is accepted, except to compare its copies or a checksum (10.6), which may end the call with a fault error.
2. phi_g = cent(t (v_g - S^T u_g)), z_j = pi(slot j of phi), Y = enc(chi(z_0)) || .. || enc(chi(z_(n_main-1))).
3. If the mode is plain, response = Y. Otherwise Z = enc(chi(fold_0(z))) || .. || enc(chi(fold_(n_c-1)(z))) and response = Y || HF(tg(CHECK); kid, tag, ct, Y || Z).

Zero values receive no special treatment.

### 9.6 Finalize

Finalize(state, response):
1. Require that the length be Np n_main (plain mode) or Np n_main + Nh. Decode y_0, .., y_(n_main-1) from Y (the first Np n_main bytes), and require y_i^lp = 1 for all i.
2. F_i = y_i / chi(blind_i).
3. If the mode is not plain, let sel_j = F_(src[j]) (or 1 if src[j] is none) and Z_u = chi(fold_u(blind)) fold_u(sel), and require that the last Nh bytes equal HF(tg(CHECK); kid, tag, ct, Y || enc(Z_0) || ..).
4. output_i = HF(tg(H2); kid, tag, input_i, enc(F_i)).

Any failure is VerifyError and releases no output.

### 9.7 Evaluate

Evaluate(sk or ek, tag, input): if tau = 2, compute (h, h~) = TagLift(kid, tag). Let x = x(input) and z = k_0 + x (tau = 1) or k_0 + h k_1 + x (tau = 2). If z = 0, fail with InvalidInput. Return HF(tg(H2); kid, tag, input, enc(chi(z))). If Blind returns and z != 0 for each input, Finalize returns these values on the honest response.

A *test of an output* takes a further string and returns true iff Evaluate returns that string. If Evaluate reports an error, the test returns false.

## 10. Implementation requirements

Sections 3 to 9 specify what the parties compute. The requirements below deal with timing, reuse of secrets, errors and faults.

### 10.1 Constant time

Running time and memory access MUST depend only on these public values:
- lengths of inputs (if an application's input lengths are secret, it SHOULD pass a fixed-length hash as input);
- tags, kid, d_proof and whatever TagLift computes;
- rho, body and ct of each attempt, discarded ones included, and the number of attempts;
- pk and requests on arrival, and responses from the moment they are sent or received;
- released proofs and anything a verifier computes from them;
- in every attempt, the matrices R_a, the nonces and positions tried, and which words Unif rejects;
- the one-bit verdict of every restart test ((K1), (K2), range and norm of each z_a together, each r_j, 9.4 step 2, 9.4 step 6), of the tests x = 0 and z = 0, of every check performed during the loading of sk or ek, of Finalize, and of any comparison of an output, a recomputed response, a recomputed key, two copies of S^T or a checksum.

A test of an output (9.7) reveals only its verdict, and not whether x = 0 or z = 0. Every other value is secret. Among the secret values are:
- seed, sigma, S, E, P_*, k_b, k~_b, G', g_j and the certificate bits;
- inputs, x_i, rnd, hedge, src, w_g, gamma_j, mu_j and blind_j of 9.4, kv, beta_g, r_g, e0_g;
- in both provers: s_a, the masks y_a, R_a s_a, the coins, the rows left unopened, and the messages, hash values and other challenges of a discarded attempt;
- phi, z_j, Z, F_i, sel and outputs.

### 10.2 Reuse and replay

- A restart discards everything derived from sigma. At most one proof is ever released for a given attempt seed, because opening one commitment twice reveals the witness.
- A party that regenerates a key from its seed MUST reproduce every byte of pi_pk and MUST NOT publish one if its kid does not match the recorded kid. Where no kid was recorded, it MUST compute the key twice and compare the results, because a single faulty bit can produce a second valid proof, and the PRF key can be computed from the pair. The only exemption is the first run on a freshly drawn seed, and it does not extend to a run on a derived seed.
- A sent request MUST NOT be rebuilt with any part changed. While no response has yet gone to Finalize, the client MAY resend the identical request. Any Finalize call that inspects the response, even just its length, destroys the state.
- No request is bound to a session. A server either counts every response against its quota, or caches (kid, tag, ct) -> response for the requests it accepts and counts a repeated request only once. Any given ct admits many valid proofs, and a cache keyed on (kid, tag, request) is also sound.
- Before TagLift and verification, a server SHOULD authenticate or rate-limit, and check the request length, since the client proof does not act as a proof of work.

### 10.3 Errors

The kinds of error are DeserializeError (for sk, ek and the key reference kref = id || kid of 11.1), InvalidKey, InvalidInput, InvalidRequest, VerifyError, BlindError and KeyGenError.
- If the id or kid of a kref does not match the key's, the error is InvalidKey (or a fault error in the case of a key regenerated against the kref). Should the interface permit a second Finalize on a state, that call fails with VerifyError or with an error for an unknown state.
- A kref of the wrong length gives DeserializeError when read by itself and InvalidKey when passed with a key. An rnd of the wrong length produces InvalidInput, or, in an interface that draws the rnd, the generator's error.
- Implementations MAY define further errors for a failed generator or a detected fault, such as a regenerated key that differs. Such errors release no result, but the set of requests that trigger them can reveal secrets (10.6).
- A server SHOULD answer all bad requests with one undifferentiated error.

### 10.4 Rejected responses and other failures

In each session of a verifiable suite a deviating server gets one attempt, which succeeds with the error probability p_max (2.2) and otherwise shows up at the client as a rejected response. Clients count rejected responses and stop at a limit, because this probability accumulates across sessions and clients.
- The client MUST put a limit on the number of VerifyError per server (8 a day, for instance), counting over all of the server's keys and suites and, if it has storage, across its own restarts. On reaching the limit, the client opens no further session with the server and leaves every open session unfinalised. A server can drive a client to its limit and thereby recognise it.
- The count is raised for a session before its response is checked, and lowered again if the session succeeds or is dropped without Finalize. The limit holds only if a stored count is raised atomically and durably before the check, is never rolled back or erased, and renews by a trusted clock.
- Outside the scheduled refills of the token client (11.4), the client SHOULD raise the count only when a response is about to be checked. A client that raises it when it sends a request counts its open sessions, which lets a server push it to the limit by withholding responses.
- After any error (InvalidKey, a missing key, a refusal or a timeout included), the client MUST NOT fall back to a different key, suite, version or tag; these stay as its configuration and 11.2 select them.
- The client MUST NOT reveal which check failed.
- Selective refusal by the server is not prevented, and it shrinks the anonymity set. Clients SHOULD report their counts of VerifyError to another party.
- The transport is another means of fingerprinting a client. Privacy between clients requires forwarding through a relay that passes on message bodies only (RFC 9458).

### 10.5 The plain suite

A deviating server is not detected by P192T, and such a server can make the outputs depend on the session.
- Its responses are malleable by any party (y -> u y with u^lp = 1). They MUST be delivered over a server-authenticated channel that binds each response to its request, or be authenticated jointly with the request by the enclosing protocol, before Finalize.
- It MUST NOT be used for tokens, or wherever else outputs are later presented to the server and must be unlinkable.

### 10.6 Key lifetime, faults and sizes

**Key lifetime.** At most 2^64 slot evaluations are made under one key, summed over all tags. The count is requests times (ns + n_main), plus calls of Evaluate on adversarial inputs, tests of outputs included, whichever holder of the PRF key makes them.

**Faults.** A server SHOULD protect phi, z and chi against faults, for instance by computing each of them twice, under two copies of its key. If such a server continues to answer after a mismatch, one damaged copy suffices to reveal the key, because the verdicts depend on the request and the key.
- It MUST compare the copies before and after each call uses them. It MUST halt as soon as copies or responses differ, without releasing anything from calls still in progress, although the running time of those calls can still reveal their verdict. A fault can also crash a call, and a crash MUST be treated as a halt. A halt SHOULD remain in effect after a restart, and a crash SHOULD NOT write keys to storage, as a core dump does.
- A persistent fault in the expanded public matrix, or in tables that both computations read, can also reveal the key. Against such faults the server SHOULD also compare a secret checksum over the loaded key and its tables before and after each answer, and halt if the checksum is wrong. The checksum does not cover faults in the program's code or constants, or faults that occurred before the load (SOUNDNESS.md, section 5), so servers SHOULD have ECC memory. Clients have no checksum.
- The test y^(lp+1) = y, applied to y = chi(z_i), checks only the exponentiation. A client can force the valid result y = 0, and that result is returned unchanged.
- Secrets SHOULD be erased after use.

**Sizes.** A proof consists of a fixed part and one digest per sibling, with at most l log2 D siblings. The lengths of pk and of a request therefore lie between a least length, with no siblings, and a *loose maximum* that is Nh l log2 D bytes longer. The maxima *_max of 2.2 are exact and smaller. Parsers MUST bound allocations by either maximum.

## 11. Keys and profiles

Keys are the subject of sections 11.1 to 11.3; Privacy Pass tokens follow in 11.4 and password hardening in 11.5. Within these sections, "suite" denotes a version paired with a suite; times count seconds since 1970, at 86400 to a day. A *record* is anything an application stores for later sessions under the same key; a hardened password is one example.

### 11.1 Key references

A key's reference is kref = id || kid, and it MUST come from an authenticated source.
- pk is content-addressed. For as long as evaluation is offered, it is served immutable at /.well-known/sylvanite/ followed by the lower-case hex of kref, either on the server's origin or on any other host.
- The client fetches pk without credentials, over the same relay as its requests, and before pk is needed (for tokens, during the refill). It aborts if pk exceeds a maximum of 10.6; if not, it runs ValidateKey and requires id and kid to equal kref.
- It MAY then store kref and the *short key* 0x01 || id || body || d_proof. Loading follows 9.2(b) and fails with InvalidKey. If the storage is writable by others, the client MUST recompute kid, check that it appears in an integrity-protected list of validated key ids, and recompute everything derived from body. Any change of ValidateKey or of the parameters clears that list. A list in the sense of 9.2(b) MUST NOT originate from the server.
- Being data supplied by the key host, a stored key can fingerprint the client. If unlinkability matters, bundle the key with the client or fetch it the same way every time.

### 11.2 Lists of keys

A request shows the server its kid and tag. Consequently, clients are unlinkable only among those that share the same kref and tag and run code that the server does not control. All claims of unlinkability assume *key consistency* (RFC 9576 section 6.2): that clients select the same key. One means to this end, and the one specified here, is a dated list of keys that is bundled with the client and checked by a publisher. Lists carry no signature, so they MUST reach clients over an authentic channel that neither the server nor any site controls.

**Directories and lists.** A *directory* consists of entries of the form (suite, kref, not-before, not-after). An entry is *valid* while not-before <= now < not-after. A directory is invalid if any of its entries has a suite and id that disagree or has not-after <= not-before; entries of other versions are ignored. A *list* is a directory stamped with a date at which it was the latest. The rules below are stated in terms of a configured *window*, say 7 days:
1. The entries of a suite are listed in decreasing order of not-before, spaced at least one window apart.
2. Each entry is valid for at least one window. At most two entries of a suite are valid at a time. An entry ends at most 30 days after the not-before of any newer entry of its suite.
3. No kref ever occurs in more than one entry.
4. An entry is published at least one window plus one day before its not-before (a publisher without history waits that long before its first list, unless no client holds an earlier key). It never changes, ends at most 800 days after it is published, and stays listed until its not-after.

**Client.** The client rejects a list that, taken on its own, violates any of rules 1 to 3, and any list older than one window. It considers, for a time t, the newest entry of its suite that has started by t. That entry is selected if it is valid at t; if not, the client starts no session. Nothing from earlier lists is kept or tested. A session for an existing record uses the kref and version stored in the record, and is started only if they remain listed in the client's configuration.

**Publisher.** The publisher of lists MUST
- be independent of the server and serve the same lists to every client;
- keep to rules 1 to 4 across all entries ever listed, considered jointly, and maintain a single request address (the issuer-request-uri of 11.4);
- never list an entry that starts before, and ends after, the not-before of a dropped entry of its suite, so that no older key is selected again, even for a time t behind the publisher's clock;
- stamp each list with its true date, taken from a steady clock that never runs backwards, is less than 22 hours ahead of any client's clock and is at most 3000 seconds behind it.

A client cannot verify that the publisher meets these requirements. On the publisher's side, code/tokens/src/mirror.rs checks the rules, the address, older keys and the direction of the clock. It does not check the notice that rule 4 requires for a token type (11.4) never listed, so that the first key of such a type reaches all clients together only if the publisher keeps that notice itself. The publisher and the clients MUST use the same window, and it MUST exceed the lead of the publisher's clock over any client's by more than an hour; a day is enough.

When these requirements are met, clients whose lists are in date select the same key, if any, except where a key starts or ends between their times t. A key that ends less than 22 hours after the time on a client's clock can already have left the newer lists, so that one client selects it and another selects none; the token client of 11.4 avoids this by taking only a key that lasts to the end of the next period. A client without a list, or with one that is too old, also selects no key. Both cases are observable. A clock that is far off can leave a client as the only one using a key.

### 11.3 Rotation

- Outputs depend on kid and cannot be updated, so that a new key, proof or parameter set changes all of them. Records SHOULD store the version and kref and use the output to wrap a random key. Migration requires one evaluation under each key.
- Clients start sessions under a key past its not-after for existing records only; the server remains able to respond to those sessions.
- Keys SHOULD be short-lived, because a key in use cannot be revoked through the list. After a key is stolen, the server keeps it listed and served until its not-after, stops accepting its outputs, and adds a new key with notice.

### 11.4 Privacy Pass

The profile follows RFC 9578 section 5. V192, V192T and B192, with version byte 0x01, take the token types 0x5300 + id; these type numbers are not registered.

**Directory.** The directory is the one of RFC 9578 section 4, with not-before and not-after as required members. The suite is named by the token type; entries of any other type are ignored. A list is made up of its date (8 bytes, big-endian) and the directory, with a combined size of at most 65536 bytes.
- Times are JSON integers below 2^64, with no sign, fraction or exponent. The encoding of token-key and of the binary parameters of the RFC 9577 headers is padded, canonical base64url.
- The directory is invalid in each of these cases: an element of token-keys that is not an object; an element whose token-type is missing, or whose token-type is not an integer of that form below 2^16; an object with more than 64 members, with a name containing a byte outside 32 to 126, or with two names that match when ASCII case is ignored; a token-key that differs in length or id from what its type requires; an issuer-request-uri that is not a string of bytes from 33 to 126; a directory nested to a depth greater than 128; or more than 1024 entries of these types.
- The issuer assigns distinct truncated ids to concurrently valid keys of one type. It serves every entry valid by its clock.

**Messages.** Integers are big-endian. varlen(x) is the length of x encoded as the shortest variable-length integer of RFC 9000 section 16; any longer encoding is malformed.
- token-key = kref; token_key_id = SHA-256(token-key); truncated_token_key_id is the last byte of token_key_id; Nk = Nh, Nid = 32.
- input = token_type || nonce || challenge_digest || token_key_id; authenticator = output; Token = input || authenticator. challenge_digest is SHA-256 of the TokenChallenge (RFC 9577). The token client has no challenge at a refill and forms one from the type, the issuer, an empty redemption_context and the origin_info of the cell (defined under *Token client* below).
- TokenRequest = token_type || truncated_token_key_id || varlen(request) || request || [V192T: Extensions], carried in a POST body; TokenResponse = response.
- A TokenRequest with an unknown type, one that cannot be parsed, or one whose request has a length outside request_least to request_loose (2.2) is *malformed*. A TokenRequest whose truncated id matches none of the valid keys or whose tag falls outside the issuer's policy (the set of tags it accepts), or on which BlindEvaluate fails, is *refused*.
- Requests and responses have the media types application/private-token-request and -response; B192 uses application/private-token-amortized-batch-request and -response [BATCH]. Media types carry no parameters; the issuer compares them case-insensitively.
- A generic batch ([BATCH] section 6, application/private-token-generic-batch-request and -response) holds up to 16 requests. Its request is varlen(r) || r, where r concatenates the TokenRequests. Its response is varlen(r) || r, where r holds, for each request, 0x00 if that request is refused and 0x01 || token_type || TokenResponse otherwise.
- **V192T.** tag = the whole Extensions structure [EXT], at most 256 bytes with its 2-byte length included, with types in non-decreasing order; any other value is malformed. The issuer MUST refuse tags outside its policy before verifying; clients MUST accept only tags from a small public set. At redemption the same bytes go in the extensions parameter [EXT], through which a challenge can also name a tag.
- **B192** issues n_main tokens with independent nonces for one challenge; every one of these tokens counts against any quota.

**Status codes.**
- Status 415 is the answer to an unknown media type. A single request receives, in order of precedence, 422 if it is malformed, 415 if the media type does not belong to its type, 422 if it is refused, and 200 otherwise. A generic batch receives 422 if the batch or any of its requests is malformed, 400 if no request is accepted, 200 if all are accepted, and 206 otherwise. These errors carry no detail.
- The issuer authenticates the client and, prior to BlindEvaluate, atomically charges the client's quota with the tokens of all requests that refer to a valid key and tag, and refunds nothing. A quota answers the whole body with 429; a body longer than any well-formed one may get 413. Issuer faults give 500 or 503. A key serves one token type, and BlindEvaluate under it MUST run only for issuance.
- The client accepts only status 200 and, at refills, requires an exact match of the media type.

**Redemption.** Check token_type, that token_key_id names a valid entry, challenge_digest and the tag policy, and test the authenticator (9.7). Then fail if the nonce is already recorded, and otherwise record it atomically and durably, before accepting the token, for as long as the token could be redeemed. Redemption under a key therefore also ends at its not-after. All servers that accept the same challenge MUST share one store of nonces with one writer, and that store is never lost, restored or recreated while its keys are valid. A key's not-after is never postponed. Once entries have been dropped, every token that expires no later than they did is refused, whatever the clock shows. A key's not-after SHOULD exceed the next key's not-before by two periods of the token client (below), since otherwise clients can be without a key for a period.

**Token client.** The client separates the presentation of tokens from their issuance, to ensure that no challenge ever causes a request to the issuer. It presents tokens from its store and refills the store at times it determines. It is configured with
- an issuer, a type and at most 16 distinct *cells* (each a value of origin_info and, for V192T, of the extensions);
- a batch size (1 to 16 requests; for B192, one);
- the window of 11.2, and a *period* whose length is from a day to 2^32 seconds (it SHOULD be shorter than the window and at most 15 days); periods begin at multiples of their length;
- a limit, at least twice the number of cells, on the count of 10.4 in the last 86400 seconds. With one try for each cell and period, a refill finds the count below this limit unless the clock has gone back. The limit applies separately to each issuer, type, period and set of cells; for a client with several configurations this is weaker than 10.4.

All clients of an issuer MUST have the same configuration: type, window, period, cells in one order, batch size, limit, list of origins (or none), and addresses of the issuer, of requests and of keys. Each MUST hold a uniform MAC key of its own, or all hold none; under this MAC the stored short key is loaded without a check of the proof (*Refill* below). A store MUST keep one configuration and one MAC key for its life. The clocks of the clients MUST be at most 3000 seconds from one another. The theorem of the paper takes each clock to run ahead by a fixed offset, plus at most 300 seconds more at each reading.

The operations are presentation, refill and forgetting. Every operation begins with new memory, and operations share only stored records. Privacy requires that the records and their names stay secret, that only the client writes them, atomically and durably, that they are never lost, copied or rolled back, that the store is set up once and empty, and that the clock never runs backwards. Revalidation or the MAC protects only the stored key against other writers.

*Presentation.* Presentation takes place during a single visit to one site (on the client's list of origins, if one is set), triggered by a 401 received over TLS or loopback without a redirect.
- The client chooses the first challenge with its issuer and type, an empty redemption_context, the origin_info of a cell that allows the site and, for V192T, either no extensions or the extensions of that cell. origin_info allows a site when it is empty or when it lists the site, with case and the port 443 ignored; issuer and cells are matched as exact byte strings. The client skips challenges in which challenge, token-key, max-age or, for V192T, extensions is malformed or appears more than once; it never compares token-key.
- It removes from the store the oldest token fetched for this period and for the first such cell, and only then sends that token. Visits sharing a store wait for one another in the interval between reading and writing it.
- It makes one attempt per visit, reads no list, contacts no other party and MUST NOT start a refill. It aborts 300 seconds after starting and refuses a header field longer than 16 KiB.

*Refill.* Refills happen once for each cell and period, at times the client chooses, and are never a reaction to a challenge or to how many tokens remain.
- The client reads the list, notes the period in its store, and requests one batch under the key selected for the start of the period, on condition that this key lasts to the end of the next period. The POST goes to the configured URL or to an issuer-request-uri on the issuer's configured origin. The client makes no second attempt once the period is noted. It revalidates the stored pk (or loads its short key under a MAC, if those who write the store have no access to the MAC key), or otherwise fetches and stores pk, in the interval between noting the period and sending the request; the key host sees this fetch. The MAC takes the place of the list of validated key ids in 11.1: its key is uniform, and it is computed only after ValidateKey has accepted pk, over a version number of ValidateKey, pd, the type and kref. The proofs cover the first Nh bytes of SHAKE256(LE64(0) || key || message) with a key of 32 bytes. The tokens are used only in the next period and are stored on the *shelf* whose index is that period mod 3.
- A refill starts between 3600 seconds after the start of a period and 7200 seconds before its end. The count of 10.4 is raised before nonces are drawn. The refill begins this raise and sends the POST within 3000 seconds of its start; it completes the raise within 300 seconds of beginning it and starts no step after 3600.
- A *pass*, which refills the cells, starts between 3600 seconds after the start of a period and 10800 seconds before its end; each cell starts within 3600 seconds of the pass. The application's timer picks pass times at random within these hours and, outside them, draws only once, a time within the next such hours.
- Refills never run concurrently; each runs under a *lease*, a lock in the store that expires 3900 seconds after its start. An interruption of a refill while the clock is well ahead blocks subsequent refills until its lease expires. Nothing is written or sent once a deadline has passed; a write finishing after the deadline is treated as failed.
- The test of the list's date uses the period; it does not use the clock. The test requires the date to lie between one window before the point when refills stop starting (7200 seconds before the period ends) and one day after the period ends.
- When a request is refused or a Finalize fails, the client drops the whole generic batch; otherwise the number of tokens would fingerprint it. It stops at the first failed Finalize, which ensures that a batch counts once in 10.4.

*Forgetting.* When asked, the client deletes the tokens of each shelf, taking the shelves sequentially, and bars those requested before, so that a refill in progress does not store them. It keeps the notes of the periods tried, the key, the count and the lease; cells not yet requested continue to be refilled.

**Issuance on demand.** The same issuer and origin interoperate with clients that request tokens on demand, in response to a challenge. The site then determines when the issuer sees a request, so site and issuer can link issuance and redemption by their timing. Privacy of the token client requires that its application does not also request tokens on demand from the same issuer.

### 11.5 Password hardening

A web server (the client) stores records, and opening them requires the help of a rate-limited service (the server). The suite is P192T, or V192T if the service is not trusted to answer correctly. The service's keys are dedicated to this use. They appear in the web server's configuration, current key first. The channel authenticates both ends and binds each reply to its request. The service obtains the *tenant*, meaning the web server's name, from the channel.

**Encodings.** Integers are big-endian. f8(x) and f32(x) prefix x with its length, in one byte and in four bytes respectively. f8 fails if x has 256 bytes or more, so that a tenant has fewer than 256 bytes.
- G(label; f_1, ..; n) = the first n bytes of SHAKE256("Sylvanite-v1-Password" || 0x00 || LE64(len label) || label || LE64(len f_1) || f_1 || ..), defined for n <= 136.
- tag = f8("harden") || f8(tenant) || f8(handle) and input = G("input"; password; Nh). The handle has 32 bytes: it is the record's handle, drawn uniformly at every enrolment and change, or the decoy handle of *Login* below for an account with no record. The caller is responsible for normalising the password first (RFC 8265).
- costs = memory in KiB || passes || lanes, each field 4 bytes long. The permitted ranges are 19 MiB to 2 GiB for memory, 38 MiB to 4 GiB for memory times passes, and 1 to 16 for lanes. With y the output, salt = G("salt"; kref, tag; 32), a = Argon2id(y, salt, costs) (RFC 9106, version 0x13, Nh bytes, no secret value or associated data) and rw = G("rw"; kref, tag, costs, salt, input, y, a; Nh). Argon2id reads memory at addresses that depend on y, which is an exception to 10.1. The theorems of the paper assume that it does not leak (SOUNDNESS.md, A11): a party that sees these addresses, holds the service's key and knows the tag can test passwords without the record.
- envelope = nonce || c || G("envelope tag"; rw, nonce || c, "harden", account; Nh). The nonce is 32 random bytes, and c = the 32-byte *data key* (drawn at enrolment) xor G("envelope pad"; rw, nonce, LE64(0); 32).
- record = 0x01 || f8(kref) || handle || costs || envelope. message = handle || f8(kref) || f32(request) [|| f32(request)], and the reply is the concatenation of the responses in the order of their requests.

**Web server.** Accounts are non-empty. Accounts and passwords each have fewer than 2^20 bytes.
- *Enrol* and *change* both draw a new handle of 32 uniform bytes, to stop answers collected earlier from being used against the new password. Enrol draws a data key of 32 uniform bytes and, except in a reset or after a passing login on an imported record, starts and writes only if the account has no record. A change starts with a login under the old password, goes on only if that login passes, and keeps the data key. A copy of the old record still opens that key.
- *Login* sends one request under the record's kref and handle. It passes iff the envelope's tag verifies and the store still holds that record. If the account has no record, it uses the current key and the handle G("decoy handle"; s, account; 32), where the *decoy secret* s is a long-term uniform secret of 32 bytes that all web servers share and that is stored separately from the records. If the record is under a *retired* key, one that is no longer in the configuration, it uses the current key and the record's handle. In both cases the login takes the same steps as on a record whose envelope never opens: Finalize, the count of 10.4 and Argon2id at the configured costs. A limit SHOULD look like a denial to the user, since the call that set a password counts against its handle and a name with a record meets the limit earlier.
- The web server *renews* a record with an older key or other costs when a login on it passes. Renewal sets the password again under the same handle.
- If the suite is P192T, enrol, change and renewal each send two requests and require equal outputs. The comparison catches faults, though a consistent deviation passes it. The web server replaces a record, atomically and durably, only when the record has not changed since being read. The store of records is never rolled back, since a restored record passes its old password.
- The web server enforces the limit of 10.4. Neither an error from the service nor a reply of the wrong length is treated as a verdict. In either case the session is dropped without Finalize.
- *Reset* is an enrolment that replaces an existing record and uses a new data key. It tests no password, so it is run only for a user who has been authenticated in another way.
- *Import* is optional, and the theorems of the paper do not cover it. Accounts that are still to be imported cannot be enrolled, the data key of an imported record is not used, and the old hashes, which allow an offline search, are destroyed once trial logins have passed. An import starts from an old Argon2id hash h (version 0x13, no secret value or associated data) with settings = old costs || length of h in one byte || old salt. It enrols G("imported"; s, account, settings, h; Nh) as the password and stores 0x02 || f8(settings) || record. A login on such a record begins by hashing the password with these settings. A passing login is followed by an enrolment of the actual password, with a new handle and data key. A change to such a record likewise ends in an enrolment, here of the new password. h is 16 to 64 bytes long and the salt 8 to 64. The old costs, in the encoding of costs, have at most 16 lanes. Their memory and their memory times passes are capped by the configuration. A login on the record uses a random password if the old costs exceed this cap or imports are disabled. For as long as imports are enabled, every login that does not hash with a record's own settings computes one hash at the cap.
- Enrol, change and renewal set the record under the current key and the configured costs, and records are never written under a retired key. A new key is appended to the list on every web server. Only when it is present on all of them is it moved to the front, on all of them together. The service holds a key before any web server lists it and until none does, since otherwise its refusals show which accounts have records.

**Service.**
- A message is answered only when every request in it is valid. The service keeps no list of handles. A repeated request is either answered from a cache or counted again.
- The service MUST bound the rate of valid requests per tag, on the exact bytes and over all its keys. Before it replies, it atomically and durably counts each valid request that it evaluates, even when the message is then refused for another, invalid request, and it never refunds a count. It serves the messages under one tag in turn, from the test of the tag's remaining budget to the count, and MAY refuse a message as a rate limit when several under its tag are waiting. One table holds the counts for all of its processes and hosts. It survives restarts, is never rolled back, refills by a clock that neither goes back nor jumps ahead, and drops an entry only once its budget is full again.
- The service SHOULD use a budget that refills, since any party that can reach the web server can spend an account's budget. The service MAY let renewals draw on a second, small budget per tag, which a holder of the tenant's credential can spend on guesses. If its table of budgets is full, the service refuses handles for which it has no entry.
- Refusals are signalled outside the reply. A rate limit is signalled specifically as a rate limit (HTTP 429 with Retry-After).

**Use in OPAQUE.** The stretching of the output and the envelope under rw follow OPAQUE ([Jarecki, Krawczyk and Xu](https://eprint.iacr.org/2018/163)). Sylvanite is still not a drop-in OPRF for OPAQUE (RFC 9807), for three reasons. The client needs a validated pk before its request, either stored or sent in a further message. Per-tag keys are not independent. The paper realises the OPRF functionality under OPAQUE's proof, with one amendment from their Appendix A, only against classical adversaries and for one key, tag and input length with one input per request, so that use within OPAQUE needs a further argument.

## 12. References

- FIPS 180-4 (SHA-256), FIPS 202 (SHAKE256), RFC 2119, RFC 4648 (base64url), RFC 8259 (JSON), RFC 8265 (passwords), RFC 9000 (QUIC), RFC 9106 (Argon2), RFC 9458 (Oblivious HTTP).
- RFC 9497 (OPRFs over prime-order groups), RFC 9807 (OPAQUE), RFC 9576, 9577 and 9578 (Privacy Pass).
- [BATCH] draft-ietf-privacypass-batched-tokens-08. [EXT] draft-ietf-privacypass-auth-scheme-extensions-03.

<!-- BEGIN appendix -->
## Appendix A. Constants

Integers are decimal. t'_d is determined by t_d t'_d = p.

    p = 1321547776407335892146887105265724576772584565073495934259568755386855539429803521229077460133129302714391593999
    8406371221353205455325012448951725554249777961686146770433586116845104634167195128003073
    lp = 13323852258116732956892666775488892179319383134817310149244884971 = 37718617 * 22325029553 *
    29604497655480319277 * 534471201403001522843892223
    gp = 991866129108617698947194264543096280394028554452145586716182092508584395147386852243332871160753484721201054853
    672442554806382525804032
    t_256 = 6 +1 Y^1 -1 Y^13 -1 Y^85 -1 Y^221 -1 Y^233
    y_256 = 560726838039860356369299872868282718768944904217158520636277157728263982966819042010512384646722902291160612
    7167240307415523270585641896730387363898812489274114541262577569343495421411535977055650005
    t_64 = 1292 +3 Y^1 +4 Y^3 +24 Y^4 +6 Y^7 -8 Y^10 -1 Y^13 -12 Y^16 -12 Y^19 +1 Y^21 +16 Y^22 -18 Y^25 +1 Y^29 -10
    Y^31 +4 Y^32 -12 Y^34 +6 Y^35 +8 Y^38 +12 Y^40 +9 Y^41 -6 Y^43 +12 Y^46 -2 Y^47 -6 Y^49 -4 Y^50 -12 Y^53 +4 Y^55 +4
    Y^56 +4 Y^58 -6 Y^59 -12 Y^62
    y_64 = 1065921215170650366821441502223844593681905970758569115195861965828003605889188524423200950982797221213247888
    3399665277127952121518646029745832203819749440250167914081487837834165896537325725854218711

COS[0..257]:

    512 512 512 512 512 512 512 512 511 511 511 511 511 510 510 510 510 509 509 509 508 508 507 507 506 506 505 505 504
    504 503 503 502 502 501 500 500 499 498 497 497 496 495 494 493 493 492 491 490 489 488 487 486 485 484 483 482 481
    480 479 478 477 475 474 473 472 471 469 468 467 465 464 463 461 460 459 457 456 454 453 452 450 449 447 445 444 442
    441 439 438 436 434 433 431 429 427 426 424 422 420 419 417 415 413 411 409 407 406 404 402 400 398 396 394 392 390
    388 386 384 381 379 377 375 373 371 369 366 364 362 360 358 355 353 351 348 346 344 342 339 337 334 332 330 327 325
    322 320 317 315 313 310 308 305 302 300 297 295 292 290 287 284 282 279 277 274 271 269 266 263 261 258 255 252 250
    247 244 241 239 236 233 230 227 225 222 219 216 213 210 207 205 202 199 196 193 190 187 184 181 178 175 172 170 167
    164 161 158 155 152 149 146 143 140 137 134 130 127 124 121 118 115 112 109 106 103 100 97 94 91 88 84 81 78 75 72
    69 66 63 60 56 53 50 47 44 41 38 35 31 28 25 22 19 16 13 9 6 3 0

**P192T.** Ladders as (z1,z2) pairs; bd[0..d/2] of the spectral groups.

    pd (hex bytes):
    2c689afacac0f64c50a6cccc1932c1d3adadca65242237423af000628f87cecd626766a3d38a17a64f3a996be41d650b12c4653b1c027ae8
    lad_r: (9,1) (9,8) (2,1)
    lad_w: (9,1) (9,8) (9,80) (9,740) (1,8264)
    lad_y1: (9,1) (9,8) (9,80) (9,740) (1,3071)
    lad_y2: (9,1) (9,8) (9,80) (9,740) (9,6712) (2,150983)
    lad_beta: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (9,33516823708) (9,303507747290) (9,2748379544128) (9,24887635277860) (1,1508356517554369)
    lad_g: (9,1) (9,8) (9,80) (1,292)
    bd, group 0: 4718592 4264166 4718592 4718592 4718592 4718592 4718592 3456905 4514026 4718592 3676558 4718592 4718592
    3502027 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 3530501 4718592 4718592 4718592 4718592
    4718592 3984714 4440005 4718592 3925350 4718592 4718592 4173327 4718592 4718592 4718592 4718592 4718592 4718592
    4718592 4718592 3682432 4367049 4718592 4594214 4718592 4718592 4718592 4718592 4718592 4560767 4718592 4718592
    4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4195863 4718592 3799159 4718592
    4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592
    4718592 4718592 4718592 4718592 4718592 3691610 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592
    4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4371925 4505849
    4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592 4718592
    4718592 4718592 4718592

**V192.** Ladders as (z1,z2) pairs; bd[0..d/2] of the spectral groups.

    pd (hex bytes):
    6c6c1ac800c69fd5be2da3e10ab842ab390c0ddca6f64fbad442071c32a7cf952941bbea88ad3539a3df7d4ef58f3c351faa6bde744060aa
    lad_r: (9,1) (9,8) (9,80) (9,740) (5,35174)
    lad_w: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (1,990836174)
    lad_y1: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (5,1309712)
    lad_y2: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (1,24333378079)
    lad_beta: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (9,33516823708) (9,303507747290) (9,2748379544128) (9,24887635277860) (1,1372059085119089)
    lad_g: (9,1) (9,8) (9,80) (9,740) (9,6712) (1,212068)
    bd, group 0: 14244491 13079194 14760952 14146331 14724606 14734573 14717177 15138816 14733747 14629469 15138816
    14037476 14757092 15138816 14411420 14728994 14721914 13688668 14515536 15138816 15138816 14772768 15138816 14582718
    15138816 14649206 14717607 14721549 14677527 13300141 14771428 14914626

**V192T.** Ladders as (z1,z2) pairs; bd[0..d/2] of the spectral groups.

    pd (hex bytes):
    1ea037188286823b1ac0eda36c460856bf9b2cfacc47caf92216d3378f501852ea62ac615cac519dfcf213c73460bd0f46930197ed34093e
    lad_r: (9,1) (9,8) (9,80) (9,740) (9,6712) (1,31914)
    lad_w: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (2,1319164085)
    lad_y1: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (5,3324207)
    lad_y2: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (1,44894848418)
    lad_beta: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (9,33516823708) (9,303507747290) (9,2748379544128) (9,24887635277860) (5,607705114992649)
    lad_g: (9,1) (9,8) (9,80) (9,740) (9,6712) (1,212068)
    bd, group 0: 25752835 23644745 26607616 25575257 26607616 26607616 26607616 26607616 26607616 26449283 26607616
    25378332 26607616 26607616 26054819 26607616 26607616 24747319 26243171 26607616 26607616 26607616 26607616 26364708
    26607616 26484988 26607616 26607616 26536222 24044450 26607616 26607616

**B192.** Ladders as (z1,z2) pairs; bd[0..d/2] of the spectral groups.

    pd (hex bytes):
    01e08c83eb25843e469378688dd404093d73dc429ff1fc46247f9e658fcb42b5a68c50d42f8a53d453f4e862e8ccccd9d57b6d2fd9093c1e
    lad_r: (9,1) (9,8) (9,80) (9,740) (8,28279)
    lad_w: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (1,1660894846)
    lad_y1: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (1,3794045)
    lad_y2: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (3,26309939035)
    lad_beta: (9,1) (9,8) (9,80) (9,740) (9,6712) (9,60788) (9,550463) (9,4984655) (9,45137975) (9,408741752)
    (9,3701313991) (9,33516823708) (9,303507747290) (9,2748379544128) (9,24887635277860) (1,1289434784420208)
    lad_g: (9,1) (9,8) (9,80) (9,740) (9,6712) (1,212068)
    bd, group 0: 21199038 19464071 21967978 21052891 21913863 21928703 21902803 22020096 21927472 21772217 22020096
    20890821 21962231 22020096 21447572 21920396 21909855 20371494 21602586 22020096 22020096 21985569 22020096 21702612
    22020096 21801603 21903443 21909312 21843769 19793030 21983575 22020096
<!-- END appendix -->

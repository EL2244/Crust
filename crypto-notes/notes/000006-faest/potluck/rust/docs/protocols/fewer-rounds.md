# Reducing the rounds of presigning

The depth of the MPC for presigning and for `sign-v3` stems mainly from the seed tree, where each level's outputs serve as the AES keys for the level beneath it. EM-128f has 13 such levels when the leaves are included. That gives 130 sequential layers of S-boxes, after which come the 24 rounds of Keccak. The lowest-traffic S-box takes four rounds.

Most of these rounds can be removed if the parties are willing to send more. Represent each secret wire as `x = m + r`: the mask `r` is secret and chosen in advance, and the offset `m` is public. The product of two such wires expands as

    x x' = m m' + m r' + m' r + r r'.

The last term involves the masks alone and can be precomputed for all layers in a single batch. After that, the product can be computed locally as soon as the offsets are known. The next wire's offset then has to be published, and the publication fits in the same round as one more product.

The arithmetic black box (ABB, `tf_mpc::Abb`) is accordingly extended by one operation, the *masked product*. Using it, an S-box costs one round, or half a round near the root, and Keccak costs 13 rounds. The operation requires no additional assumption, and the product check and the outputs are as before. Signing with a presignature keeps its two rounds.

| Per party, three parties | Rounds | Bits sent | Product bits to check |
| --- | --- | --- | --- |
| S-box, direct | 4 | 18 | 18 |
| S-box, masked | 1 | 38 | 30 |
| Two S-boxes in a row, paired | 1 | 1518 | 1098 |
| Two Keccak rounds, direct | 2 | 2 per state bit | 2 |
| Two Keccak rounds, masked | 1 | 3 per state bit | 2 |

An ordinary product bit is sent once and a masked one goes to both peers, so 38 = 22 + 2 · 8, 1518 = 246 + 432 + 2 · 420 and 3 = 1 + 2. `cargo test --release -p tf-cli --test costs -- --nocapture` measures the bits sent for the S-boxes.

Turbospeedz (ePrint 2019/080), ASTRA (2019/429) and ABY2.0 (2020/1225) use masked wires with circuit-dependent preprocessing. Damgård and Keller (2009/614) invert by opening `x + r` with the powers `r^(2^i)` prepared for all S-boxes in parallel, in four rounds. MAESTRO (2024/1317) gets an S-box into one round with the same traffic by means of two one-hot vectors and an inner product. Ours needs one product of a scalar with a vector in that round. Evaluating two layers of products in one round is taken from ATLAS (2021/833).

## The round price

The *round price* of a request gives approximately the most extra bytes a party will send to save a single round, counted as for three parties. Masking of the tree begins at the root and stops before the first level at which the cost would exceed the price. The leaves, Keccak and each pair of layers are checked the same way. The price is included in the session the parties agree on. By default the library uses 0 and `tfaest` uses `low` (32 KiB), and `high` stands for 256 KiB. Prices above 1048576 count as 1048576. The paper refers to the settings 0, `low` and `high` as least traffic, default and fewer rounds.

The table gives one party's rounds and traffic for a single EM-128f presignature under a 2-of-3 key. Rounds and traffic are those of [results.md](../results.md), which also gives the timings. The test `what_each_round_price_masks` in `tf-circuit/tests/masks.rs` checks the last column.

| `--round-price` | Rounds | Sent | Masked |
| --- | --- | --- | --- |
| 0 | 573 | 10.8 MB | nothing |
| 4096 | 335 | 11.0 MB | the top 8 levels |
| `low` | 200 | 13.0 MB | the tree, with 3 levels in pairs |
| 200000 | 179 | 15.3 MB | also Keccak; 5 levels in pairs |
| `high` | 144 | 23.0 MB | also the leaves; 6 levels in pairs |
| 1048576 | 135 | 30.6 MB | 8 levels in pairs |

The first reductions add only modest traffic because the layers near the root are narrow. In a batch of presignatures the layers are wider, and reaching the same number of rounds requires a higher price. If throughput is the only concern, a small price combined with many parallel sessions is preferable.

Up to a price of 484000, pairs occur only in the top seven levels (`pairs_stay_in_the_top_seven_levels`). Under that condition the Lean development bounds the lengths of the three-party streams; the bound does not extend to the last row of the table.

## The masked product

`mul_masked(x, y, mask)` makes `m = x y + mask` public. Each call computes many products in parallel, one in each *lane*. The *rows* of a lane are the bits of its values. The caller must ensure the following conditions.

1. `mask = rho + a`, where `rho` is drawn from `random`, with a separate bit for each bit of `m`. The lanes of the call admit an order in which no circuit path runs from a lane's `rho` to `x`, `y` or `a` in that lane or an earlier one, or to any value revealed before the call. A path counts even if it cancels, and even if it is present only for some values of the earlier `m`. A product connects all rows of its lane. Ordinary products may already have used `rho` as an operand.
2. Nothing is computed from `m` except constants and coefficients of linear maps inside the ABB. In particular the order and sizes of later calls do not depend on it.
3. In an error-free run, no value opened later depends on `rho`.

The backend guarantees that each lane of `mul`, `chi` or `mul_masked` depends only on the same lane of its arguments, and that this holds even on inconsistent shares. The three conditions correspond to the paper's conditions on a valid listing, in its section "The circuit and its listings".

Functionally, `mul_masked` is a product followed by an opening, and that is exactly what the default implementation computes. When conditions 1 and 3 hold, the values `m` are uniform and independent of the computation's inputs and outputs. Each of the two backends reveals `m` in the round of the product itself and verifies it later. How they do so, and why revealing before verifying is safe, is the subject of the next two subsections.

### Three parties

Party `i` computes its usual padded share `z_i` of the product, which includes the pads `F(k_i) + F(k_(i+1))`. It sends `w_i = z_i + mask_i` to both peers and sets `m = w_0 + w_1 + w_2`. It recovers `z_(i+1) = w_(i+1) + mask_(i+1)` and keeps the product for the check as if it had received that share. Neighbours compare keyed hashes of all the `m` as part of the first coin toss of a check (see [three-party.md](three-party.md)).

For the security argument, let party `c` be corrupt, and replace the stream that it lacks with random bits.

Until the comparison, the view of `c` is uniform. Fix the messages of `c`, and take the messages of `c + 1`, rather than their pads, as the free variables. Every honest share is then a function of messages and of its own ancestors in the circuit. By condition 1, `w_(c+1) + w_(c+2)` is `rho_(c+2)` plus a function of inputs, other coins and the masks of earlier lanes and calls. The map from masks to messages is triangular, so the simulator can draw all honest messages at the outset, under any schedule, and even if the honest parties' shares are inconsistent. An earlier check is simulated without its operands, so it leaves unused masks uniform.

The comparison reveals nothing. Each honest party's `m` is the sum of two messages that `c` received and one that it sent, so the simulator can compute the hash sent to `c`.

If `c` ever sent the honest parties different values, their hashes differ unless there is a collision, and both stop before the check opens anything. Stopping at this point is necessary: with different `m`, their common shares differ in a way that depends on secrets, and a check on those shares could leak. Otherwise all sharings are consistent, `c` has in effect sent the ordinary share `z_c = w_c + mask_c`, and `m` is the true opening of `z + mask`. Any error is then an additive error in a product, known to `c` and fixed before the first challenge, and the check detects it as it does for an ordinary product.

The argument depends on two properties of the implementation. The check has to test every product separately, on the operands actually used, and its messages and outcome must be simulatable from the errors alone. The value `m` has to come from the messages: if it were rebuilt from a locally held share, the hashes would depend on secrets.

### Larger committees

Each party sends all others its additive share of `x y + mask`, computed from the product of its Shamir shares, with a fresh sharing of zero from the pairwise streams added to it. These messages sum to `m`, and `m + mask` is kept for the check as the product. The value `m` is included among those that all parties compare before a check. A party sends each peer one bit per product bit.

The security argument is the same. As in [shamir.md](shamir.md), choose a set `H` of as many honest parties as are guaranteed to exist, and let the simulator run all the others. The pairwise streams make the messages of `H` uniform subject to their sum. Even if earlier values were equivocated, that sum contains the bit of `rho` that only `H` holds, with coefficient 1. Since `m` is a string of bits, shared bits remain bits.

When the masks are dealt, extraction maps the dealings of `H` onto the masks, so each mask is an independent valid sharing plus an error known to the simulator. Inconsistent sharings are rejected before the check. Drawing the masks of all layers then takes a number of rounds logarithmic in their number.

### Bounds

The checks have an error under 2^-120 at any round price. More is drawn from the streams when the price is higher, and their lengths are listed in [three-party.md](three-party.md#assumptions) and [shamir.md](shamir.md#error-bound-and-assumptions).

## The S-box

Each wire is of the form `x = m + r`. Each S-box output is given a fresh mask, and each secret input to the circuit acts as its own mask, with offset zero. Every other mask is a linear function of these, which means that one local evaluation of the circuit gives the mask of each S-box input.

Up to a linear map, we write the inverse `x^254` as one product of two values, and these values are local as soon as certain powers of `r` are precomputed.

For each `j`, let `x_j = x^(4^j)`, which is linear in `x`. Then `x^21 = x_0 x_1 x_2` and `x^85 = x_0 x_1 x_2 x_3`. After substituting `x_j = m_j + r_j`, every product of distinct `r_j` is a conjugate of one of

    r,   r^5 (8 bits),   r^17 (4 bits),   r^21 (8 bits),   r^85 (2 bits),

and given these, `x^21` and `x^85` are local. Ordinary products produce the four powers for all layers together, in two rounds: `r^5` and `r^17` come from the six products of the GF(4) coordinates of `r`, and after them `r^21 = r^17 r^4` and `r^85 = (r^17)^5`. The power `x^85` takes values in GF(4), and

    x^254 = ((x^85)^2 x^21)^4.

The right-hand side is evaluated with one masked product of a GF(4) scalar with a vector of length 4, and zero needs no special case. The operands of a layer involve only the masks of earlier layers, and every product acts lane by lane, so condition 1 holds.

## Two layers of S-boxes

The narrowness of the layers close to the root justifies a much more expensive gadget, one that evaluates two layers within a round. No messages are sent in its first layer. Three rounds of precomputation give the 246 monomials of degree 2 to 7 in the mask bits, and the inverse is linear in them, as in the masked tables of Keller et al. (ePrint 2017/378) and MAESTRO's LUT-256. After this the parties have an ordinary sharing of the second layer's input `x`, and they reveal a randomised encoding of its inverse (Ishai and Kushilevitz, ICALP 2002).

In this gadget, let `x_k = x^(2^k)`, so that `x^254 = x_1 ... x_7`. The pads are `s_1..s_6` and `t_0..t_6`. Setting `s_0 = t_7 = 1` and `R_ij = s_(j-i)^(2^i)`, the encoding is

    e_k = s_k + s_(k-1) x_k                                    k = 1..6
    f_i = sum over j = i..6 of R_ij t_j + (R_ij t_(j+1)) x_(j+1)    i = 0..6.

If `v_i = t_i + x_(i+1) ... x_7`, then `f_i = v_i + sum over j > i of e_(j-i)^(2^i) v_j`, and all parties can solve for `v_6` and continue down to `v_0`. The offset of the output is `v_0` and its mask is `t_0`.

The 36 products `R_ij t_l` of two pads are also precomputed. Each of the 34 products that involve an `x_k` consists of three products in GF(16), each revealed under its own `rho`. The pad `s_k` or `t_i` is *defined* as what these `rho` contribute to `e_k` or `f_i`. When `j > i`, the term `R_ij t_j` is supplied as `a`, by way of a right inverse of the map that joins the three parts. The same call also reveals the first layer's output, as a product with 1, under a fresh mask, after which all wires again have public offsets.

Condition 1 holds with respect to the following order: first layer, `e_1` to `e_6`, `f_6` down to `f_0`. Indeed, `x` uses the first layer's `rho`, `e_k` additionally uses `s_(k-1)`, and `f_i` additionally uses all the `s_k` and the `t_l` with `l > i`. The only reveals in the gadget go through `mul_masked`, and the only tests are of products, so it is safe on wires that depend on the key.

## Keccak

The rounds are numbered from 0. In rounds 1, 3, ..., 21, masked products reveal the outputs of chi, using the linear part of chi as `a`. In rounds 0, 2, ..., 22 the input of chi is then the sum `p + q` of a public `p` and a `q` that is known from the start. The map chi is quadratic, so `chi(p + q)` is local once `chi(q)` is known, and all twelve `chi(q)` are computed in one round. Round 23 is evaluated directly.

## Position of the key check

For each round price, the commitment is computed first, and the key check (step S4 of [threshold.md](threshold.md)) is computed and opened after it. Only `iv_pre` is opened earlier, before any product is computed, so all products can be covered by one check, unless their wires exceed [256 MiB](three-party.md#cost). All the same, the key check is opened separately, ahead of all other values that depend on the key except the outputs of masked products.

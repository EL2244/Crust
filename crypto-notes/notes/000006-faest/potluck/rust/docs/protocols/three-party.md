# The three-party backend (`tf-rep3`)

`tf-rep3` realises the arithmetic black box (ABB), the interface `Abb` for computing on secret bits, among three parties. It is secure with abort against one static malicious corruption. For a product, each party sends one bit per output bit. A joint verification with sublinear communication covers all products, and AES is the only cryptographic primitive, not counting the channels and the hash that names a session. The sections below specify the messages and tests of the code. The security of the three-party protocol is a theorem in the MPC section of the paper, with its proof in the matching appendix.

## Overview

Evaluation takes its replicated sharing and its multiplication from Araki et al. (CCS 2016, ePrint 2016/768). A secret bit is split into three shares as `x = x_0 + x_1 + x_2`, and each party holds two of them. Parties compute sums locally. To compute a product `x y`, each party evaluates three of the nine terms `x_j y_k`, adds a pad that its predecessor cannot compute, and sends the outcome to that predecessor. The three pads cancel out, leaving the parties with a replicated sharing of the product.

In this protocol, the most a malicious party can do is add errors to products (Genkin et al., ePrint 2015/154). The parties log the wires of all products. Before they open any value that depends on those wires, they verify all products jointly, following Boneh et al. (ePrint 2019/188) and Goyal and Song (ePrint 2020/134), with random challenges from a 128-bit field. Our design draws heavily on MAESTRO (ePrint 2024/1317), which applies this approach to AES. The check works on Shamir shares that each party derives locally (Cramer, Damgård and Ishai, TCC 2005), and the univariate skip of Gruen (ePrint 2024/108) keeps its first step in GF(16).

A *gate* is an operation for which the parties must exchange messages. Products are gates, as are the inversion inside an AES S-box and *chi*, the non-linear step of Keccak. Each call evaluates a *layer* of independent gates in parallel, with one gate in each *lane*. To *reshare* is to go from the parties' terms of a product to a sharing of that product. Resharing in this sense differs from [resharing a key](resharing.md).

## Assumptions

* Channels are private, authenticated and ordered.
* AES-128 in counter mode is pseudorandom in the multi-user sense, with each stream under a fresh key and starting from a fresh 128-bit block. No block repeats within a stream of `q` blocks, so such a stream is at distance about `q^2 / 2^129` from random bits. This raises the probability of any event, for example a forgery, by a factor of about `1 + q^2 / 2^129`. Here `q` counts the blocks of a whole batch, and the factors of all sessions multiply, to less than `1 + 2^-11` after 2^64 EM-128f presignatures in batches of up to 1024 at the round prices below. A reduction to AES under a single key loses the number of sessions, and against quantum attackers the paper has only that reduction. For one EM-128f presignature, `q` stays below 2^20 at a [round price](fewer-rounds.md) of 0 or `low`, and below 2^21 at the round price `high`. `cargo run --release -p tf-cli --example counts` prints these lengths and the sizes under [Cost](#cost).
* The honest parties make the same calls with the same public values. If two honest parties hold different copies of a share, or order lanes or stream outputs differently, the third party can learn secrets from the last message of the check without deviating from the protocol. For this reason `tf-threshold` starts by comparing its parameters and a checksum of the sources. Other callers are responsible for this comparison themselves: after the setup and before the first call, each party must compare with both peers the [session's name](channels.md#session-names) (which must cover the members in order, the backend and its settings), the circuit and the software version. Each run needs a new instance with its own setup.

If the streams are random and the hash that names a session has no collision, the security of the protocol is statistical. The protocol contains no Fiat-Shamir step.

## Sharing and messages

Indices are reduced modulo 3. A secret is `x = x_0 + x_1 + x_2`, with party `i` holding `x_i` and `x_(i+1)`. The *predecessor* of party `i` is party `i - 1`, and its *successor* is party `i + 1`. We write `K` for GF(2^128). It contains GF(4) = F2(g) and GF(16) = GF(4)(w), with `g^2 = g + 1` and `w^2 = w + g`.

The *Shamir share* of party `i` is `[x]_i = g x_i + g^2 x_(i+1)`, and these shares satisfy

    sum [x]_i = x,      sum g^i [x]_i = 0,      sum [x]_i [y]_i = x y.

The *hash* of a vector `y` over `K` under a stream is `sum e_(j div 16) d_(j mod 16) y_j`, with `d` and `e` drawn afresh from that stream.

* **Setup.** Each party `i` exchanges 32 fresh bytes with its predecessor, and the sum of the two strings is the seed `k_i`. In the remaining steps, each `F(k_i)` denotes the next output of the stream that these two parties now share.
* **First layer.** If no opening came before the first layer of gates and that layer is not a [masked product](fewer-rounds.md#the-masked-product), each party sends an empty message to its successor before the layer and waits for its predecessor's empty message after it.
* **Random.** `x_i = F(k_i)`.
* **Input** by party `i`. Set `x_(i+1) = F(k_(i+1))` and `x_(i+2) = 0`, and send `x_i = x + x_(i+1)` to the predecessor. Every message defines a valid sharing, so no check is needed.
* **Reshare** of an additive share `t_i`. The message to the predecessor is `z_i = t_i + F(k_i) + F(k_(i+1))`.
* **Publish** `m = z + mask`, for a masked product whose mask meets the conditions in [fewer-rounds.md](fewer-rounds.md). The steps are those of a reshare, but `z_i + mask_i` goes to both peers, and the predecessor recovers `z_i`. Each party sets `m` to the sum of the three messages. For each of its two streams, it adds the hash of `m` under `k_j` to a running sum `h_j`, which begins at zero and is never reset.
* **Reveal** to party `i`. The predecessor sends `x_(i+2)` and a pad `b = F(k_(i+2))`. The successor sends the tag, which is `b + h_(i+1)` plus the hash of `x_(i+2)` under `k_(i+1)`. Party `i` waits for both messages, computes the tag itself, and aborts if the result is different.
* **Toss.** A random vector is revealed to every party.
* **Opening.** If there are unverified gates, the parties run the check. If every gate is already verified, they exchange empty messages, unless a check or such an exchange has taken place after both the setup and the last input. The opening ends with a reveal.

The receiver of a message knows its length in advance. An abort is final: after a failed test, a message of another length or any other error, the party sends no further message of the protocol, and every later call fails.

## Gates

Whether the parties abort must be independent of every secret. A check comparing just the output of each S-box against its input would break this rule. An error inside the S-box can vanish for some inputs, and the result of the check would then leak information about those inputs to the corrupt party. For this reason, each bit sent by a party in a gate is bound to one coordinate of a relation among products. The check tests these relations.

The parties evaluate a gate by resharing products. The term `t_i` is `[x]_i [y]_i`, or `x_i y_i + x_i y_(i+1) + x_(i+1) y_i` for chi and plain products, and in some gates an F2-linear function of the shares with index `i` is added to it. The *wires* are F2-linear functions of replicated values, and each party keeps its Shamir shares of them for the check.

| Kind | Bits sent, by round | Relations between the wires |
| --- | --- | --- |
| Inversion in GF(256) | 4, 2, 4, 8 | `AB = a b`, `CD = c d`, `t = s c + w s d`, `TA = t a`, `TB = t b` |
| Chi | 5 | `FOUR = x1 x0 + g x1 x2 + w x3 x2 + g w x3 x4`, `FIFTH = x4 x0` |
| Plain product | up to 4 | `z = x y`, where `y` and `z` pack 4, 2 or 1 elements of GF(2), GF(4) or GF(16) |
| Product in `K` | 128 | `z = x y` |

In an inversion, `a + b Y` is the conjugate of the input over GF(16), and `Y` satisfies `Y^2 = Y + g w`. In round 1 the parties reshare `N = AB + a^2 + g w b^2`, and `c + d w` is `N^4`. In round 2 they reshare `n = CD + c^2 + g d^2`, and `s = n^2`. Rounds 3 and 4 reshare `t` and the output `TA + TB Y` respectively. The parties compute the wires `AB` and `CD` from the reshared `N` and `n`.

Inversion and chi send whole bytes for every row, treating the spare lanes as gates with zero inputs. Plain products send whole words, and the receiver sets the spare lanes to zero.

The *error of a reshare* is the sum of the message sent and the message that its sender should have sent, given its streams, its earlier messages to its predecessor, and the honest messages of earlier rounds, delivered or not. The *error of a relation* is the sum of its left-hand and right-hand sides. Each bit that a party sends corresponds to one coordinate of one left-hand side (for plain products in GF(16), in the basis `1, w, w^2, w^3`), and for all values of the operands the error of the relation in that coordinate equals the error in that bit. A corrupt party therefore already knows whether all relations hold, and learns nothing from the outcome of the check.

## The check

Using random weights, the check merges every relation into a single inner-product claim `c = <u, v>` over `K` (steps 1 to 3). Most products are elements of small fields, and step 2 therefore sums them as values of a polynomial on points of GF(16), keeping the largest step out of the large field. Step 4 *folds* the claim, swapping it for a claim about shorter vectors, until step 5 can open the vectors under random masks.

### Steps

Gates of the first three kinds are kept, separately for each kind, in *tiles* of 512 lanes with 64 gates each, padded with zeros. A *run* consists of 128 consecutive lanes. With the elements of GF(16) numbered by their bits in the basis `1, g, w, g w`, `D` consists of the first 8 and `D'` of the first 15. Within one lane, the 64 values of an operand define a polynomial on `D x D` of degree 7 in each variable. Products in `K` go into groups of 512, one per lane.

1. Toss `theta`, and one coin for each of the four runs, for each relation of each kind, and for each tile and each group. If a coin is zero or `theta` lies in GF(2^64), abort. The weight of a relation in lane `j` of a run is `theta^j` times the coins of its run, relation and tile. The weight of a product in `K` is `theta^j` times the coins of its run and group.
2. `P` is the weighted sum of the right-hand sides in all tiles, taken as a polynomial, and is determined by its values on `D' x D'`. On `D x D` the parties take the weighted sums of the left-hand sides instead, and they reshare the remaining 161 values. The polynomial obtained in this way is `P'`.
3. Toss `r` in `K^2`, and set `c = P'(r)` plus the weighted sum of the results `z` in `K`. The claim is `c = <u, v>`, where `u` and `v` are linear in the operands' values at `r` and in the operands in `K`. Both vectors are divided into *blocks* of 512 terms: a tile contributes 4, 3 or 1 of them, depending on its kind, and a group contributes one.
4. Split each block, and with it each vector, into `k` parts `u_1, ..., u_k` and `v_1, ..., v_k`. If no more than 64 blocks remain, this step is the last: `k` is 32, and there are additional random parts `u_0` and `v_0`. In the steps before the last, `k` is 4, 8, 16, 32, 32, ... in succession. Reshare every coefficient of

       Q(alpha) = <sum alpha_i u_i, sum alpha_i v_i>,

   other than that of `alpha_k^2`, which is defined as `c` plus the coefficients of `alpha_1^2, ..., alpha_(k-1)^2`. The result is `Q'`. Set `alpha_1` to 1 (`alpha_0` in the last step) and toss the other `alpha_i`. Proceed with `u = sum alpha_i u_i`, `v = sum alpha_i v_i` and `c = Q'(alpha)`.
5. Send the Shamir shares of `u`, `v` and `c` to both peers, and accept if `sum g^i [x]_i = 0` for each of the three and `c = <u, v>`.

No step is skipped when there are no tiles, so a check always has at least three tosses.

### Cost

Repeating step 4 `m` times costs a check `4 + 2 m` one-way rounds. The main check of one EM-128f presignature at a round price of 0 has 838 blocks, so `m = 3`, and every party sends around 45 kB. Wires are held until the next check, and for one EM-128f presignature at a round price of 0 they take up 24 MB. Should they exceed 256 MiB, a check is run at the end of the current layer. The circuits take wide layers of S-boxes in turns of about 2^25 lanes each.

### Soundness error

Suppose that some relation has a non-zero error. For `p` in `D x D`, let `E_p` be the weighted sum of the errors of the relations at gate `p` and of all relations in `K`. Distinct errors in `E_p` have distinct monomials as weights, so some `E_p` is a non-zero polynomial in the coins of step 1, of total degree at most 130. If it does not vanish, `c + <u, v>` in step 3 is a polynomial in `r` of total degree at most 28 that takes the value `E_p` at `p`. If a claim is wrong, `Q + Q'` is a non-zero quadratic form, and it stays non-zero when one variable is set to 1. A check therefore accepts with probability at most

    (158 + 2 m) / 2^128,

and for `m <= 5` (up to 2^20 blocks) this is below 2^-120.6. A check of more blocks, which would hold more than 20 GB of wires, is refused before its first message, and the session ends with nothing more opened. The honest parties refuse alike because the number of blocks is public.

An equivocation (different messages to the two peers in a publication) or a wrong revealed share contributes a further `2 / 2^128`. Among the checks in which some relation has a non-zero error, only the first counts, since the session ends if that check rejects. The statistical error of a session is therefore below 2^-120. These bounds add up over sessions, aborted sessions included. The name of the security level, `Malicious128`, refers to the 128-bit field, not to an error of 2^-128.

When all parties are honest, each check aborts in step 1 with probability about 2^-64. A presignature leaves 24 MB of wires for EM-128f and 207 MB for 128s at a round price of 0 (`cargo run --release -p tf-cli --example counts`), so a batch of 1024 has at most about 95 and 800 checks, and aborts with probability below 2^-57 and 2^-54.

## Security argument

Let party `i` be corrupt, with predecessor L and successor R, and replace the stream `k_(i+2)`, held only by L and R, with random bits. We call it the hidden stream. Party `i` can choose the seeds of the other two streams, and no assumption is made about them. Most of the argument concerns the order of messages, since L and R need not stay in step. It uses the following properties, which any change to the code must preserve.

**Seeds.** Party `i` has to choose its seeds before it sees any coin or opened value. This holds because L reveals nothing before it has a message that R sent after its setup.

**Direction of evaluation.** Inputs and reshares reach party `i` only from R, each padded with fresh bits of the hidden stream, so a simulator can draw all these messages in advance. Party `i` sends its own inputs and reshares only to L, which keeps the shares of L and R a valid sharing at all times. The simulator extracts the inputs and knows the shares that party `i` should hold, and from these it computes the error of each reshare from party `i`.

**Reveals.** To make R accept a wrong share, party `i` needs the hash of its error under the hidden stream, and L aborts on a wrong tag. An honest party therefore obtains the right value or aborts, and all coins are uniform.

**Order of errors and coins.** Each error is fixed before the coins that test it. Until L sends the pad, R's tag to party `i` is uniform, and L sends the pad only after it has received all earlier messages of party `i` to L, which determine each error. Messages to R can still change at that point: L may be one toss ahead of R, and party `i` can choose its last published message to R after seeing the coins of step 1. This is harmless, because R accepts only one value of each such message (spare lanes aside), and the hash keys that enforce this are never revealed.

**Waiting after a toss.** After a toss, R does not continue until it has L's tag. Without this wait, R's shares in step 5 would give party `i` an equation on the last coins before its last reshare was fixed.

**Equivocation.** An equivocation stops the check before it opens anything. In a publication, the pad and the fresh share of the mask make the two honest messages uniform and independent, even if L and R already disagree. Party `i` knows L's published value and R's as well, because each is the sum of three messages, of which party `i` received two and sent the third. If the values are equal, party `i` has sent R what it sent L, and the publication is a reshare. If they differ, the honest shares may cease to form a sharing, but L's tag makes R abort in step 1. L is then left without R's share of the coins of step 3, and neither reaches step 5. Up to that point they send party `i` only shares of coins, pads and a tag, all of which the simulator can produce without knowing any wire.

**Step 5.** This step reveals only `u`, `v` and `c`. The random parts make `u` and `v` uniform, and `c + <u, v>` depends only on the errors and the coins, both of which the simulator knows. Since two Shamir shares determine the third, an honest party that receives a wrong one aborts.

**Openings.** An honest party releases nothing until it has accepted the check itself and has heard from both peers since the last input. By then both honest parties have made all input calls, and L holds the corrupt party's inputs.

The theorem from the paper covers only valid listings in the sense of its section "The circuit and its listings": among other conditions, all inputs come first, and masks meet the conditions in [fewer-rounds.md](fewer-rounds.md#the-masked-product). It is proved in Lean for a model of the protocol, not for this code. Differences between the code and the protocol as given in the paper are listed in the paper's section "The code and the proofs", and [SOUNDNESS.md](../../../../SOUNDNESS.md#limitations) notes the points at which the Lean listings and those of the code diverge.

## Limits

* Aborts are not identifiable, and they are not unanimous. If openings come back to back, with no input or gate in between, party `i` can learn a value once L has called for it, including when R aborted during the opening before. For this reason, every opening that a single honest party calls for has to be safe; an opening is safe when the decision to make it rests only on values that were opened earlier to all parties, not on published values or on values revealed to one party.
* For the hidden stream, it is enough that one of the two honest parties has a good random number generator. Values that a party draws on its own, such as its channel nonces or the presignature seeds of a signer, fall outside this protection.
* `SemiHonest` is the setting used for comparisons. It has no check, does not wait before an opening, and uses no pads or tags in reveals. Nevertheless, it writes the wires of each layer (evaluation needs some of them) and discards them straight away.

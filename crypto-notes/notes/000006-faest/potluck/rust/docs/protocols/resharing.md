# Refresh and resharing

The module `tf_threshold::reshare` transfers a `t`-of-`n` key to a new `t'`-of-`n'` sharing under the same public key. The old and new groups may coincide (a refresh), may overlap (to replace a lost share or add a member), or may be disjoint. All `n'` new holders must be online, as must at least `t` old holders, the *senders*. We use the notation and key shares of [threshold.md](threshold.md). The script `tools/lifecycle.py` demonstrates and measures every case.

If the two groups ran one MPC together, it would need to tolerate `t + t' - 2` corruptions, often too many for an honest-majority backend. Instead, the senders split their shares among the new holders, and the new holders are the only ones to run the arithmetic black box (ABB), of the same type as the one they will use for presigning. Before it deals any new shares, the ABB checks its inputs against the key's tag and the public key.

Throughout this page, the `n'` new holders include the new sharing's [helpers](threshold.md#helpers), though step 4 deals no share to them. A sender cannot be one of the old sharing's helpers. A corrupt helper, old or new, uses up part of its group's corruption bound.

## Protocol

1. **Offers.** Each sender informs the other participants of its old identity and of the digest of its old sharing. As in any session, all participants agree on a fresh name, which here covers the offers, the public key, the scheme, `t'`, `n'` and the number of new helpers. The participants stop unless the offers name one sharing and distinct identities. A sender also checks that the public key is the one in its share and that at least `t` identities are offered, every one of them an old holder's, and it stops if either check fails.
2. **Subshares.** A sender multiplies its shares of `X = (k, xi, tag)` by its Lagrange coefficient and splits the product into `n'` uniform summands, the subshares. It sends one subshare, 48 bytes long, to each new holder. Subshares, their sums and the state of the ABB are secret and must not be kept after step 4 or an abort.
3. **Check.** The new holders agree on a name covering the first one, and each new holder inputs the sum of its subshares. The ABB computes the sum of the inputs, `(k', xi', tag')`, and opens `omega (tag' + xi' k' + xi'^3)`, where `omega` is a fresh secret. Only if that value is 0 does the ABB open `k'[0] k'[1]` and the one-way function of `k'`, and these two openings must be 0 and `y`.
4. **Dealing.** This proceeds as in key generation, with a fresh `xi`, fresh polynomials and fresh pair keys.
5. **Confirmation.** Each new holder first saves its share durably, so that it survives a crash. It then sends every participant a hash of the public key, `n'` and the channels' name, and the digest of the new sharing. An old holder erases its share, its presignatures and its old credentials, with every copy of them, once it has received the same confirmation from all `n'` new holders, with the hash equal to the one it computes itself and the digest different from that of the share it erases.

## Security

In the section "Resharing and importing a key", the paper proves the protocol secure for FAEST′ keys, static corruptions and an ideal ABB. That proof says nothing about direct signing with v3 keys. We restate the argument using the code's notation.

We assume that fewer than `t` old holders and fewer than `t'` new holders are corrupt in every attempt that an honest party joins, aborted ones included, that each presignature is used once, that the channels are private and authenticated, and that the ABB tolerates `t' - 1` corruptions. A machine in both groups counts as two parties only if it first erases its whole old state and uses new, forward-secret channels, and a corruption between joining and erasing counts in both groups. The corrupt parties of all sharings are fixed at the start. Against adaptive corruptions the bound on forgery loses the paper's guessing factor (4 for 2-of-3 without helpers) once per sharing, aborted attempts included, so it is of use only for few sharings.

*Privacy of the subshares.* Not every new holder is corrupt, so the subshares that the corrupt ones receive from honest senders are uniform and independent of everything else. An honest holder enters step 3 only once it holds a subshare from every sender. The ABB accepts inputs only if all honest holders have the same name, and their subshares then come from the same attempt.

*The key check.* Take the corrupt old shares and add others until there are `t - 1`. These shares are independent of `X`, and each remaining share is a known multiple of `X` plus a function of them. The ABB therefore receives `c X + e`, where the scalar `c` and the vector `e` are determined by those shares and by the adversary's messages and inputs. A corrupt party that offers an identity it does not hold can make `c` differ from 1.

| Case | The tested value, as a polynomial in `xi` | Outcome |
| --- | --- | --- |
| `c = 1`, `e = 0` | zero | the openings are 0 and the public `y`, and the true key is dealt |
| `c = 1`, `e != 0` | non-zero, of degree 2 or less | the opened value is uniform, and all parties stop |
| `c` neither 0 nor 1 | cubic, with leading coefficient `c (1 + c)^2` | as in the row above |
| `c = 0`, as with no honest sender | independent of `X` | nothing about `k` is opened; a key is dealt only when the adversary has supplied a valid one |

The two middle cases deviate from the stated outcome only when `xi` is one of at most three roots or `omega = 0`, so each attempt adds at most `4 / 2^128` to the error of the ABB. Outside those events, whether the ABB aborts is independent of `k` and of `xi`. The last case contributes a single term for all attempts combined: the probability that the adversary finds a valid key, with which it could already forge. The tag must be checked first in step 3, because opening the one-way function of `k + e` would be a related-key query.

*Availability of the key.* An honest party does not erase until each honest new holder has saved a valid share. When the new holders number at least `2 t' - 1`, helpers not counted, the honest ones suffice to reshare the key again without the corrupt ones. They may be unable to sign, because no presignature is left and presigning with an honest-majority backend requires `2 t' - 1` parties. With fewer new holders, as in 2-of-2 with a helper, corrupt holders can confirm and then destroy the key.

## Requirements on the caller

Each new holder must be given the true public key, scheme and new group. Nothing about the old sharing needs to be given to it, as step 3 ties the reshared key to the public key. The first `n'` parties on the channels of steps 1, 2 and 5, a repeated step 5 included, must be the parties of the ABB in the same order; the code checks only their number and the party's own position. Senders, for their part, must receive the true new group and `t'`, since sending subshares transfers the key to the parties at the other ends of the channels, and for that transfer one honest sender together with `t - 1` corrupt ones is enough.

Whatever secrets are stolen together with an old share must not let the adversary read the channels or authenticate on them. Forward secrecy is a further requirement on the channels. Without it, an adversary could record the subshares and decrypt them after later compromising a machine.

Before step 1, a holder has to stop using its old share, and no confirmation of the old sharing may take place while the resharing is under way. Without this rule, two sharings could replace each other, since sharings are not ordered. For the same reason, whenever step 5 is run or repeated, the caller must erase only sharings older than the confirmed one and must itself know which these are: `Confirmed::replaces` accepts any other sharing of the key. If a crash or an error occurs, the caller must delete nothing and repeat step 5, because a corrupt holder can confirm to some parties and later claim to hold no share. Shares from an abandoned attempt must be kept until a later sharing is confirmed, and must then be erased. How `tfaest` deals with these requirements, and which of them are left to the operator, is explained in [service.md](../service.md#resharing).

## Limits

A refresh does not preserve presignatures. The seeds of a presignature constitute a second sharing of the key. Keeping them would undo the refresh, and the new group begins with an empty pool. An old holder absent from the resharing retains its presignatures until it erases them, and in the meantime the old rule against reuse, together with its log, has to be kept in force. Along the same lines, a stolen share stops being useful only after all but at most `t - 1` old shares, counting the stolen ones, have been erased together with their stores. Completing the protocol gives a party no evidence that any other party has erased its share.

The old sharing does not authenticate offers. As a result, an adversary without any share can impersonate the new group and the other senders, and obtain the share of a single holder that was misled about the new group. By misleading `t` holders, each at a different time, it obtains the key. The same adversary can fake step 5 and make a holder erase its share. The code does not mask the subshares with the old pair keys, and whether such masking would prevent the theft is not known. If a sender's randomness repeats in two attempts, that sender can also reveal its share, here to a single corrupt new holder.

Step 5 requires all new holders, including helpers. While one of them is absent, retiring a further old share is possible only by resharing again without it. Any participant can abort an attempt without being identified, and retrying with other senders is safe. Replacing a lost share means resharing the whole key, and that resharing also covers a lost share that was stolen. The code has no repair procedure that keeps the other shares unchanged.

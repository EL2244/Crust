# Accounts under the twice-shifted key, in Lean

This is the Lean for Theorem (accounts) in Appendix B of [signing and proving in either order under recursion](../../../notes/keys/either-order-under-recursion.md). `TwiceShifted/Accounts.lean` states the link relation and the row relation for any hash, and imports nothing. The link equation and the signature relation are parameters, to be read as the witnesses that the attacker hands over.

| Theorems | What they say |
|-|-|
| `one_range` | Barring collisions and preimages of zero, all groups of an accepted transaction have one account and one range, given either the test on heads or zeros for the later extra words |
| `accounts` | Without collisions or preimages of zero, and given the test on heads or zeros for the later extra words: if a transaction with a group on an enrolled account is accepted while fewer than a threshold of seats are malicious or approved, then some unopened key is linked to a shifted key that signed a digest on which the key ran no trial, that is, a forgery |
| `two_groups`, `thief_fails`, `second_head` | With a symbolic hash, a transaction of two groups is accepted, a thief cannot spend from another account, and with neither the test nor the zeros it can |
| `sibling_fails` | A key has a seat in two accounts with the same seats and threshold, which differ in the third input of the account hash. It approves a payment from one, which is accepted, and no transaction with a group on the other is |

The signer game, enrollment tags and all probabilities are on paper.

# Hosts for the twice-shifted key

A model of the hosts and devices in Appendix B of [the page](../../../../notes/keys/either-order-under-recursion.md), with the signer of [shifted-keys](../../../shared/shifted-keys) and ideal proofs. A plan is saved to a file whose cache of builds and rows is sealed. `sh run.sh` writes `hosts.out`.

| Line | What it tests |
|-|-|
| `six orders` | Value proof, link and approval in every order, in one session or through the saved file |
| `new proofs` | What a new fee, memo or build costs. A build changes after planning and before approval |
| `theft` | A host with the victim's export and notes tries four thefts, against all checks and with some removed. A version with no groups is refused |
| `exposed secrets` | A thief is handed the secret x1 + r behind no row, one row or both. It tries another memo or another note under the wallet's proofs, a version that one signer declined, a plan file with edited groups that the host then proves, and a new link made from the old link's witness |
| `overwritten export` | Someone who can write to the stored export clears one bit at a time, and sees whether the host can still link |
| `rows after an update` | Whether two versions share their rows when host or device is updated between them, and the host keeps or loses its cache |
| `repeats` | Random schedules of saves, rollbacks, updates of devices and host, new memos, lost sealing keys, late replies, forged reports of a build and releases. Each control removes one part of the repeat rule: the words in μ, builds named by their code, deterministic dummies, or a new cache for a new list |
| `two correct programs` | One program maps its stream to the mask y and the other to 1 − y. Under one name, two rows from the same trial add up to the secret |
| `one fault` | A fault changes one coefficient of the mask in the trial that would be accepted |

The ledger is a toy with one note a group. No host holds a member's key, and channels and time are not modeled.

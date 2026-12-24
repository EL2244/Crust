# Hosts, devices and carriers

A model of the payment flows of [the page](../../../../notes/keys/either-order-signing.md), with the signers of [shifted-keys](../../../shared/shifted-keys) and ideal proofs. `sh run.sh` writes `hosts.out` and `times.out`.

For each scheme it runs the six orders of value proof, link and approval, and finds what has to be done again after a change, as in lines 3 to 7 of the page's table. The line `rules` has a false witness for each rule of the link relation, under the names of Lean's `DeviceSpec`, and a false request for three rules of the device.

The kit is sealed under a hash of the replies' tags. It holds the key of the sealed links, the token, the signers' shifted keys, and the dummies' seeds and draws. A second code ties it to the links and the sighash. The first group's word covers the token and the next group.

The ledger is a toy with one note a group and no transparent pool, and a seat word is one hash call above the key word. The times leave out the link's verifier, which a carrier also runs.

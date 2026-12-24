# attacks-graupel

This folder holds attacks on the [Graupel](../../graupel/core/README.md) crates. Every attack goes through the crates' public API and runs against the crates both as built and with one rule, or the rules of its row, removed. All forgeries are checked with unmodified verifiers. The steps of the specification itself are attacked by the scripts attacks-graupel-*.py in [calc/security](../../calc/security).

## Threat model

An attack drops one caller duty or one rule inside a crate, or the combination of such removals given in its row. Signing happens on the engine that the core's tests run in the clear. The adversary does not read that engine's state.

## Running the tests

    cargo test -p attacks-graupel
    python3 tools/variants.py experiments/attacks-graupel    # each variant, as built and with its change

## Attacks

For every attack, the table shows which test or variant runs it, what the attack achieves with its rule removed, and under what conditions it fails.

| Attack | Test | Result | Conditions under which it fails |
|-|-|-|-|
| a writer of a store sees whether a load passes | `store.rs` | it reads a key byte by byte, under a checksum or a tag; beside one corrupt party of two, 26,889 loads give a forgery under either | nothing if a refused load stops the host, or on an encrypted store |
| a record with zeros over five primes of the share, loaded by decode | `hole.rs` | each share of v is an exact equation on the share, beside one corrupt signer | unseal refuses the record; zeros over four primes give no such equation |
| a buffer of secrets grows, and freed memory is read later | `freed.rs`, variants record-grows, pads-grow | a freed block holds the share, which gives a forgery beside one corrupt share; three pair keys stay from five signers on | as built, neither |
| copies of uploaders take a false first coin before round 24, after a first run that stores and marks | `keygen_copy.rs` | with both uploaders copied, or one copied and one corrupt, two parts of t under two matrices give s1, which signs | beside a good uploader no forgery; a copy on the true replies sends the same part; a process on other bytes at the start refuses the recorded replies |
| a second request for a used attempt | `mark.rs`, variants mark-alone, mark-and-opener, mark-and-wipes | with the test and both wipes dropped, two signatures give s1 and a forgery; with the opener alone kept, v opens on a second challenge | as built the request is refused, and with the test alone dropped the call stops on the wiped opener |
| 16 dealers at 17 of 25, beside 16 corrupt old parties | `reshare.rs`, variant few-dealers | 40 of 40 exact equations on the opening key from the lists of one failed run | as built the request is refused; 17 dealers show none |
| a dealer named twice, at the same sizes | `reshare.rs`, variant dealer-twice | 40 of 40 exact equations in one run | as built the request is refused |
| a mark while an honest new party has not stored: planted or read tags, a set byte that decode loads or a reader seals again, a mark kept for the key alone | `reshare.rs` | a key file that holds | made-up tags, a set byte under unseal and the mark of the old share give none |
| a request that is told twice, beside one corrupt new party of three; the second run ends at one honest party and gives the other its lists | `reshare.rs`, variants stands-both, stands-write, stands-start | at hosts that keep one record for a place, with both tests that no share stands dropped: a share is replaced, a key file retires the old shares, and the key is lost while the cheater stays silent; the same for runs side by side with the test at the write alone dropped, if a write ends no other run | as built the start or the write is refused, and either test alone stops a retry; the key is kept at hosts that file by the whole name, or that end the other run, a duty that the test's hosts keep |
| a dealer's list for the first committee holds one key twice | `reshare.rs`, variant first-keys-apart | by the core's register, or with the test on keys dropped, no move starts | on a fresh dealing the call of graupel-reshare refuses this list, and takes a sound one |

## Layout

The shared forgery checker is in `src/lib.rs`. Attacks live in `tests`, one file per part attacked; changes to a crate go in `variants`, a file apiece, beside their output.

## Formal verification

None of this folder is formally verified in Lean.

## Limitations

A failing attack demonstrates only that this particular attack does not work. The allocator in `freed.rs` relocates every block on growth, something a system allocator is not required to do.

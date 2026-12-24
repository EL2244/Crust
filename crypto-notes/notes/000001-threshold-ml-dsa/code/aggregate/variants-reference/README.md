# aggregate-variants-reference

This crate is a reference verifier for four variants of two-layer Moraine: [the ring digest and the form near security category 3](../../../specs/two-layer-variants.md), [unregistered keys](../../../specs/unregistered-keys.md), and [the tree](../../../specs/moraine-tree.md). It implements Register, Open, Verify, VerifyEach, VerifyAny and the constant set-up for unregistered keys. Its sources are these specifications and the ones they modify: [the scheme](../../../specs/moraine-two-layer.md), [the shared tools](../../../specs/aggregate-proof-system.md) and, for key tables, [the inner proof](../../../specs/aggregate-inner-proof.md). `tree::verify` implements Verify of [tree Moraine](../../../specs/moraine-tree.md). The crate gives [the shared vectors](../vectors) of these forms and [the pinned keys](../../../specs/aggregate-pinned-values.md) a second implementation.

## Assumptions

Since the inputs are all public, none of the code runs in constant time. The caller is bound by the obligations that each specification lists.

## Independence

Other than the SHA-512 implementation of the sha2 crate, the library has no source in common with [verify](../verify), the provers or the crates they depend on. [flat-reference](../flat-reference) supplies the fields, the framing of hashes, the outer transcript and opening, the ring switch, plain rounds, the message words, the transform of key tables, and the ML-DSA and Keccak components.

This independence is partial. The two verifiers are built from the same specification. When they agree, this shows that the specification, the provers and the verifier describe one system. It does not show that the system is sound. Since the steps that the variants share with the main form come from the same source as those in [reference](../reference), these two crates do not check each other. The term lists are taken from verify, which expands them into plain form. `tables::load` tests each list against the printed keys, but it does not test what the list states. The vector files are the source of verdicts, headers and check names.

## Running

    cargo run --release -p aggregate-variants-reference --example demo   # checks an aggregate of each form, with its time
    cargo test -p aggregate-variants-reference
    cargo test -p aggregate-variants-reference --test answers -- --ignored   # all stored headers and constants
    bash check.sh reference moraine-variants   # the cases, each file also with one digit changed

## Correspondence with the specifications

Each row lists a step, the sections that define it (from the scheme, the shared tools, the inner proof, the variants and the unregistered-keys specifications) and the function that implements it.

| Step | Function |
|-|-|
| Classes, Open, needs (scheme 1, 2, 5; variants 1, 2) | `header` |
| Fields, outer hash, code, opening (tools 1, 3, 4, 7.3); words(M') (scheme 4) | flat-reference |
| Register, the key table (scheme 5; inner proof 3; variants 1) | `register::{check_list, register}` |
| The constant set-up (unregistered keys 2) | `register::{constant_salt, constant_top}` |
| Messages, md, Msg (scheme 4, 7; tools 8) | `message` |
| The inner hash (tools 2) | `inner_hash` |
| Layouts, levels, keys | `system`, src/keys.txt |
| Term lists, Tab, keys (tools 6) | `tables::{parse, load}`, `TermList` |
| OuterVerify (tools 7); Keccak by layers (7.1) | `outer::outer_verify`; `keccak::keccak` |
| Verify, VerifyEach with the ring digest (scheme 9) | `ring::verify` |
| Verify and the outer proof near category 3 (variants 2) | `level3::{verify, outer_proof, open}` |
| Verify of the tree form | `tree::verify` |
| Records, Pv, VerifyAny (unregistered keys 3, 4, 7) | `any::{records, md, pv, verify}` |

Verifying calls are given `Checks::default()`, and the verdict is valid only with that value. `failed_checks` keeps a call running past failed checks and names each one.

## Testing

No part of the crate is linked to a Lean theorem. The tests show the following.

- Each case of the shared vectors for these forms returns its verdict. A rejected proof fails first at the check its case names. A check name records the kind of check and says nothing about its position, and the same name applies at every nonce.
- The 25 term lists give the 47 printed keys under this crate's parameters.
- Register reproduces the eight stored headers, the pair tables produce the three values of `top`, and the known-answer values given in the specifications are matched.

## Limitations

- The crate does not process inner or middle proofs, `vk`, or the digest of `Kw` and `clear_at`, as it has no implementation of CheckInner, CheckMiddle or Rebuild.
- The vectors have accepted aggregates for 11 of the 44 systems, and for VerifyEach only in calls with one pair list. Each stored header has a salt of the drawn kind.
- The tests never exercise a short pair, the bound on ExpandA, the rejections that unlucky draws cause (equal points, a fold at 1, a zero `p_b`), rejection triggered by the count of nonce bits, or the checks on the shape of a statement. In the Keccak layers of the form near category 3, no aggregate has a short nonce.
- `tables::load` runs for several seconds.
- Register and the constant set-up run on all threads of the machine, and a shard of 4,080 keys fills a table of 0.86 GB. Everything else is single-threaded.
- `open`, `register`, `load` and the verifying calls accept any input. The functions under them expect inputs that these calls have tested, and may panic on other lengths.

Related pages cover [two layers](../../../ideas/aggregate/moraine-two-layer.md), [merging](../../../ideas/aggregate/merging.md) and [unregistered keys](../../../ideas/aggregate/unregistered-keys.md).

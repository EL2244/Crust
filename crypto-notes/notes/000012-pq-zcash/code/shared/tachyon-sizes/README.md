# Tachyon's sizes

`tachyon_sizes.py` holds the sizes of [Tachyon](../../../01-tachyon.md)'s proofs and payments that [our comparisons](../../../conventions.md#costs) use. Scripts in other folders import it. Run by itself, as `python3 tachyon_sizes.py`, it prints `tachyon_sizes.out`. `crossings.py` finds the loads from which our blocks are the shorter, for the pages that have no such script of their own, and prints `crossings.out`.

Tachyon and Ragu are under development, and these are their sizes on 1 December 2026 (Tachyon at commit `c4f648da`, Ragu at `7d0ede82`). The proof sizes are quoted from Ragu's repository. A wallet sends a compressed proof of 6,180 bytes, and an aggregator verifies such proofs inside its own, which compresses to 17,732 bytes. Each travels with a 28-byte header, which we count with the stamp. An aggregator's proof can be merged further only before it is compressed, when it takes 145 MB. Ragu's main branch verifies compressed wallet proofs in the aggregator's circuits. Tachyon's book names this as the intended rule, and its crate was adopting it ([#343](https://github.com/tachyon-zcash/tachyon/pull/343)).

We count a payment field by field. The count covers the Tachyon bundle alone, without the transaction's header, and takes one byte for each short length. A block is merged under as few proofs as will hold it, and left unmerged where that is shorter.

| | Source | What we take from it |
|-|-|-|
| 1 | [Ragu #908](https://github.com/tachyon-zcash/ragu/pull/908), [#950](https://github.com/tachyon-zcash/ragu/issues/950) | The wallet's and the aggregator's profiles, and which proofs an aggregator can take in compressed form |
| 2 | [Ragu's test fixtures](https://github.com/tachyon-zcash/ragu/tree/7d0ede82/crates/ragu_pcd/tests/fixtures/fuse) | 6,180 and 34,081,156 bytes for the wallet's proof, compressed and not, and 17,732 and 145,240,484 for the aggregator's |
| 3 | [Ragu's serialization](https://github.com/tachyon-zcash/ragu/tree/7d0ede82/crates/ragu_pcd/src/serialization) | The 28-byte header |
| 4 | [Ragu #1040](https://github.com/tachyon-zcash/ragu/issues/1040) | The 277 polynomials of the aggregator's proof, at rank 14 |
| 5 | [Tachyon #280](https://github.com/tachyon-zcash/tachyon/pull/280) | The fields of a bundle and of a stamp |
| 6 | [Tachyon #157](https://github.com/tachyon-zcash/tachyon/pull/157), [#42](https://github.com/tachyon-zcash/tachyon/issues/42) | The state byte, and the widths of points, signatures and the value balance |
| 7 | [Tachyon #233](https://github.com/tachyon-zcash/tachyon/pull/233) | The 8-byte fee, and $2N+B$ tachygrams for $N$ actions in $B$ bundles |
| 8 | [Tachyon #338](https://github.com/tachyon-zcash/tachyon/pull/338) | At most $2^{14}-1$ tachygrams under one stamp |

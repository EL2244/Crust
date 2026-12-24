# Keyed BLAKE3, 16 hashes at a time

Keyed BLAKE3 on a 64-byte message takes a single compression. The Rust module `compress.rs` computes one such hash, or 16 at once with AVX-512. The prototypes of [feed-forward notes](../../systems/feed-forward-notes/) and [the gray-box pool](../../systems/gray-box-pool-supply/), and a test for [coupled short tags](../../sets/coupled-short-tags/), include it by relative path.

`selftest.rs` prints one keyed hash, to compare with any implementation of BLAKE3, and checks the 16 lanes against single compressions (`selftest.out`). Its first line is the command that runs it.

# Variants without `VPDPWSSD`

The scripts here make a copy of our Rust crate whose routines do not use `VPDPWSSD`, for the reason given in [chapter 5](../../writeup/5-constant-time.md#a-variant-without-vpdpwssd). No proofs cover its routines.

[madd.py](madd.py) copies the script that generates the x86-64 assembly and, in the copy, puts `VPMADDWD` and `VPADDD` in place of each `VPDPWSSD` in the three matrix products that expand A by AES in the same loop (`vnni`, `wino`, `vl`) and in the products that read rows of A from memory ([terms](../../writeup/names.md)). `../build.sh` builds the crate and its individual routines from that copy as the libraries `ours-madd.so` and `kernels-madd.so`.

[test.sh](test.sh) runs on such a copy liboqs's known-answer tests and the crate's tests, except those that check the bytes and text of the crate's own routines. It needs a processor with AVX-512 VNNI and VAES. `../run.sh` checks that `ours-madd.so` loads the keys written by `ours.so`, the unchanged crate, and arrives at the same shared secrets. The timings are in [../RESULTS.md](../RESULTS.md#without-vpdpwssd-µs) and [../kernels/RESULTS.md](../kernels/RESULTS.md#the-same-with-vpmaddwd-and-vpaddd-alt).

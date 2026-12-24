# Known answers

Each file holds the first two entries of a known-answer file in NIST's format, from the reference code of the scheme's team. In the file names, `ct` and `ot` mark correlated trees and one tree, and `cipherpow` grinding by the cipher.

- `mqom-*.rsp`: MQOM 3.0 (MIT licence). The entries are the output of its generator: `make MQOM3_VARIANT=cat1_gf16_fast_ct kat_gen && ./kat_gen`, and likewise for the other sets.
- `sdith-*.rsp`: SDitH 3.0 (Apache 2.0 licence). The entries are copied from `kat_r3/SDITH_CAT1_*/`.

The two source trees, called `MQOM_TREE` and `SDITH_TREE` in the scripts, are these commits (the second is tag `v3.0.0`):

```
git clone https://github.com/mqom/mqom-v3 && git -C mqom-v3 checkout df26239dd22f194371003f403ec1a9920772b769
git clone https://github.com/sdith/sdith && git -C sdith checkout ce7adf06476674d4ff990f378f83f9981cd6745b
```

`sh check.sh MQOM_TREE SDITH_TREE` compares the files with the trees. It requires cc, make and the OpenSSL headers (`libssl-dev`). `code/test_schemes.py` and the tests in `lean/Test` reproduce the keys and signatures of all ten level-1 sets (six MQOM, four SDitH). The crate in `rust/crates/mqom` does the same for `gf16-fast-ct` and `gf16-short-ct`.

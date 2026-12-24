# Scripts

These programs produce the numbers in [the note](../README.md), and run its attacks and repairs. Chapter 1 [lists the terms](../01-output.md#terms) used below. The signers are written for experiments, are not constant-time and do not clear secrets.

Each program's saved output is in the `.out` file of the same name. The output of `verify_time.c`'s tests is in `verify_test.out`. `faest/short.out` holds that of `test.c` on every seventh case. `vectors/faults.out` is the run with `SHRINCS_BIP` set, and `vectors/faults_own.out` the default run.

To test a SHRINCS verifier, you need only the [test vectors](vectors/README.md).

| Path | Chapters | What it holds |
|---|---|---|
| [`weights.py`](weights.py) | 1 | The weight of an input under each key type |
| [`tripwire/`](tripwire/) | 3 | A hybrid key with a published SHRINCS secret (the opt-out), tried against each rule for disabling ECC leaves, and the notice that a delay gives |
| [`backup/`](backup/) | 4 | A wallet with a static backup key, its test vectors, and planted faults |
| [`hybrids/`](hybrids/) | 5 | What each tree of two leaves requires to spend, two signer bugs, replacing a hybrid's parts, adaptor signatures, and forgery after retries |
| [`validation/`](validation/) | 6 | A P-521 verifier in C with its tests, timings, charges for signature checks and worst-case scripts |
| [`schnorr/`](schnorr/) | 7 | A Schnorr signer, its test vectors, a faulty port of BIP 340, and badly written keys |
| [`block_space.py`](block_space.py) | 2, 8 | Payments per block, and what each saving buys |
| [`channel/`](channel/) | 2, 9 | The payment channel's model checker, derived keys and costs |
| [`sharing/`](sharing/) | 10 | A model validator for one signature shared by many inputs, its fuzzer, and mutants that test the fuzzer |
| [`bips/`](bips/README.md) | 7, 10 | Bitcoin's test vectors, run on the Schnorr code and the model validator |
| [`bounds/`](bounds/) | 12, 15 | Security bounds evaluated, small-scale checks of our proofs, and [a second computation](bounds/second.py) of the bounds and charges of Appendices E, G, J and K, whose [output](bounds/second.out) lists what it takes from the first |
| [`shrincs/`](shrincs/) | 5, 8, 12, 13 | Our SHRINCS in Python, pitfalls for signing devices, reused state, and data in a signature |
| [`vectors/`](vectors/) | 14 | The test vectors, their generator, a verifier in C, faulty verifiers, and two fuzzers |
| [`frontier/`](frontier/) | 13, 15 | A hash-based signer and verifier with its tests, NIST's [test vectors](frontier/acvp/README.md), the parameter search, the timings, and what pruning saves |
| [`faest/`](faest/) | 15–17 | A signer and verifier for FAEST, NAEST (watch-only addresses on FAEST) and our variant of it, and the two key recoveries of Chapter 17 |
| [`naest/`](naest/) | 16 | Key derivation for our variant of NAEST, the levels of its theorems, and checks on small ciphers |
| [`sanitize.sh`](sanitize.sh) | | Runs `verify.c`, `verify_time.c`, `hashsig.cpp` and a sample of the cases of `faest/test.c` under the address and undefined-behavior sanitizers |

Some routines use published methods. `faest/crt.py` makes the choices that Appendix B of FAEST's specification leaves open as the reference code does. In `faest/primitives.h`, the AES key expansion uses the method of Gueron's white paper on Intel's AES instructions, and the portable carry-less multiplication uses a table of 16 multiples with the top three bits corrected, a method that OpenSSL also uses. The lattice reduction in `hybrids/shared_nonce.py` is the integral LLL of Cohen's *A Course in Computational Algebraic Number Theory* (Algorithm 2.6.7).

## Running them

[REQUIREMENTS.md](../REQUIREMENTS.md) lists what the programs need, and how to make the folder `venv`.

    . ../venv/bin/activate
    bash run.sh weights bounds/dspr

[`run.sh`](run.sh) runs the named programs in a temporary copy and compares each output with the saved one. [`check.sh`](../check.sh) holds the lists. Besides running everything except the timings and the two comparisons below, its level `full` compares the vectors and the figure of Chapter 15 with the saved ones. The level `mutants` makes small changes with [`mutate.py`](../../../tools/mutate/README.md), and [`mutants.toml`](../mutants.toml) names the programs, their tests and the excluded parts.

### Against the reference code

By default the scripts use our own SHRINCS, [`shrincs/shrincs.py`](shrincs/shrincs.py). With `SHRINCS_BIP` set, they use the specification's reference code, and `vectors/faults.py` also runs the specification's vectors and tests. With `FAEST_REF` set, `faest/reference.py` compares our signatures for FAEST-128s/f and FAEST-EM-128s/f with those of FAEST's reference code, version 3.0.3, which they match.

    git clone https://github.com/SHRINCS/shrincs-bip ~/shrincs-bip
    git -C ~/shrincs-bip checkout 9a04e765197b8699ba694a9e4be7e29d257aae34
    git clone https://github.com/faest-sign/faest-ref ~/faest-ref
    cd ~/faest-ref && git checkout cd6593aea15b0c0cee8ce7562f1b770dca37570b    # version 3.0.3
    meson setup build --buildtype=release && ninja -C build && cd -
    SHRINCS_BIP=~/shrincs-bip FAEST_REF=~/faest-ref ../check.sh full

### Timings

    bash run.sh timings    # about 30 minutes

Each output begins with the processor, its clock rate, the compiler and the flags, as [`machine.py`](machine.py) reports them. The programs that need AVX-512 or libsecp256k1 are skipped where these are missing. To check our SLH-DSA signatures against OpenSSL, set `OPENSSL` to the path of version 3.5 or later.

The C programs have their build lines at their heads. Each script can also be run from its own directory. There `generate.py` rewrites the vectors, `compare.py` redraws `../../figures/frontier.svg`, and `compare.py measure` rewrites `timings.json`.

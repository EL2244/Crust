# graupel-fhe

This crate is Graupel's homomorphic engine. It implements BGV over a ring of degree 61,440, together with one fixed circuit that expands an encrypted seed into nonces, exponential noise and masks for seven signing attempts. Each party runs the engine independently, on public values. All parties obtain the same words. Each one also gets a certified bound on the noise of every output. [The page](../../../ideas/test-hidden/graupel.md) describes the design, as do sections 4–9 of [the specification](../../../specs/graupel.md).

## Building and running

`cargo test -p graupel-fhe` and `cargo run --release -p graupel-fhe --example demo` both deal a table and evaluate one block, using roughly 3 GB of memory apiece. The unit tests run in parallel and need around 7 GB on 12 threads. `cargo bench -p graupel-fhe` prints the costs. `python3 tools/test-mutants.py graupel/fhe` runs the test suite against every change listed in [tests/mutants.tsv](tests/mutants.tsv).

### Features and kernels

The default build enables two features:

- `parallel` executes work on rayon's thread pool. A job from the calling program that blocks in that pool while waiting for a call to finish can delay the call, and stalls it if a thread that waits inside the call picks this job up.
- `simd` adds AVX2 and AVX-512 kernels, chosen at run time.

Built with `--no-default-features`, the engine is single-threaded, uses the portable kernel, and produces the same words. Setting the environment variable GRAUPEL_KERNEL to avx2 or portable requests a lesser kernel, which lets tests and benchmarks compare kernels. The program stops on any other value.

Regardless of the build, calls made by signing on shares of the opening key use the portable kernel. The dealer's calls, which key generation also runs on secret masks, use the kernel selected at run time, except that the AVX2 kernel is used in place of the AVX-512 kernel.

## Correspondence with the specification

The implementation follows the specification. In the table below, specification section numbers are given in brackets. Three names change from specification to code:

- a component of a ring element becomes a row;
- a secret of the lock (Graupel's generator lock) becomes a lock key;
- a head becomes a masked exponential.

| Specification | Code |
|-|-|
| rings, slots, ciphertexts (4) | kernel, plaintext, bgv, opening |
| the block in the clear (5) | model, with the constants in generator |
| rows and the dealer's encryptions (7) | table, dealer |
| the rows' errors as linear functions, for key generation | adjoint |
| Load: derived keys and seed ciphertexts (8) | Evaluator::load, keys, circuit/residues |
| Eval: the circuit by level (8) | Evaluator::evaluate; circuit/residues, polynomial, lift, mixer, coefficients, gate |
| strands and heads (8) | extract, readout, weights |
| the certificate (8) | noise, Readout::noise, Block::bounds; graupel's gate::bounds_pass tests the bounds |
| ReadOut, inner products, GSW products (9) | nonce, Evaluator::statistic and reject_bit, lock |
| read-outs as public module-LWE samples, for protocols that hold the opening key in other fields (used here by the tests) | sample, Evaluator::gamma_words |

## Requirements on the caller

The certificate is valid only for keys and errors that lie within the bounds in Table 4 of the specification. It falls to the caller to:

- draw the keys and errors;
- expand the uniform halves;
- check the bounds of a block before the block is used.

The caller may read a share of a phase only in the four ways given in sections 12.2 and 12.3 of the specification:

- the nonces, via nonce_shares;
- the statistic at its value, X^0 of the first row;
- the lock's products, via lock_coefficients;
- c times the signing row, at the 1,280 coefficients of z.

The E of the statistic leaves out its offset E0 = 7,661,000,000, which the caller adds along with the offset of the mask.

The certificate also assumes that build and processor carry out floating-point steps by IEEE 754, with fused multiply-add exactly where the code specifies it.

## Verification

The arithmetic under the opening key outside the circuit is covered by two Lean theorems, which hold in the build with no features. The default build runs the calls on shares through the same portable code. The lock's products act on public values and, in the default build, run on vector kernels, which tests check for equality with the portable code. There is no proof for:

- the BGV arithmetic;
- the circuit with the inner products of Evaluator::statistic and reject_bit;
- Lock::load;
- the certificate's floating-point code;
- the vector kernels.

For this reason the security theorem takes as given the correctness of the evaluator and the digest of a block. Correctness follows if the circuit runs the model's program under sound bounds (Refine.Graupel.Laws.correct), which the tests named listed play on one block ([record](runs/listed.txt), and [with no default feature](runs/listed-bare.txt)). Each change in tests/mutants-laws.tsv fails one of them ([quick tests](runs/laws.txt), [slow tests](runs/laws-long.txt)).

| Rust item | Check |
|-|-|
| opening::Ring, except plain and from_plain | Lean, Refine.GraupelFhe.refines: each call returns the model's sum, product, rounding or fraction, on words that hold values of the model and within the caps of the statement (15,360 coefficients, 1 to 128 terms, 64 rows, 8 keys, integers below 2^62 in size, denominators below 2^63 and prime to Q) |
| Lock::from_rows, Lock::products | the same theorem, on the portable kernel: equal to timesLockSecret, given words that hold the table's lock rows |
| NonceReader::new, NonceReader::shares, weights | the same theorem: equal to readNonce of the shares of the phases |
| graupel::assembled::Assembled | Lean, Refine.GraupelFhe.engine_is_evaluator: in the build with no features and on a lock that holds the table, it computes the evaluator that its circuit defines, if the circuit's calls return words in range on every table, with bounds, digest and nonce ciphertexts read from the block alone |
| a whole block | tests/block.rs: on a dealt table it opens to the model's values, with true noise under each bound on the nonce and on E + r, while the bounds on u and on the one-hot vector are met only in sums, for one statistic and one reject bit an attempt; digests are pinned |
| the circuit's calls | src/circuit/listed.rs: the Lean model's list of a block's 1,619 calls (vectors/circuit.txt, with the two digests that Lean states) runs through the BGV context alone and gives the circuit's 17 outputs word for word, with bounds within 2^-16; planted changes fail; `cargo test --release -p graupel-fhe --lib circuit::listed -- --ignored` (about 10 minutes on 16 threads, with 10 GB; check.sh does not run it, and `lean/ties/test/laws-run.sh long` does) |
| each call, the load and the read-out bounds | src/circuit/listed/steps.rs, by the same command: on one block of a uniform table, Lean's steps in exact integers give the words of each call and of the derived rows, each stored bound covers Lean's rule at every embedding up to a relative 2^-36 (loads of rows, widenings and shifts pass the rule's own bound on to the next call), and each constant has its values at all slots |
| step maps, lifts, mixer, maps of keys, small ring, lock | unit tests against definitions and long arithmetic |
| bounds on the seed rows' inner product and on lock products | unit tests on inputs aimed at the worst case, with controls past the bounds |
| bounds on derived keys, on the rotation chain inside the seed's term, and on the circuit's own terms | a closed-form worst case for derived keys, the tests named listed against Lean's rules, and the digest that pins the bounds; on 4 and 15 rotations, keys in bounds that src/circuit/residues/tests.rs aims at the roundings of c1 reach 0.6 and 0.5 of the bound; aimed errors of rows, widened 2^24 times with their bound, reach 0.37 of their term, which at its true width is 10^-4 of the bound and is led by the worst case of six small digits, at which no test aims |
| extract, readout, keys, key switches, the rules of noise | tests named listed: Lean's last stage run line by line gives the same words; weights and constants have the digests that Lean states; switches, derivations and rules meet Lean's relations on uniform inputs, and switches and derivations also on values near a tie of the rounding |

Every change to the source listed in mutants.tsv causes a proof to fail in the mutation tests.

## Limits

- On return, every call that receives a secret overwrites the stack beneath it. The depth is 64 KiB for the dealer's calls (1 KiB for residues and spread, which call no transform) and for each job they run on a pool thread, and 8 KiB for calls on shares. On every kernel, and in both the test and release profiles, [tests/stack.rs](tests/stack.rs) detects no word derived from the secrets on either stack.
- Secrets are passed to the dealer's calls, among them the calls Dealer makes on pool threads. On the portable kernel (GRAUPEL_KERNEL=portable) and on the AVX2 kernel, `CT_EXAMPLE=ct-dealer bash ct.sh graupel-fhe` reports no branch, address, division or floating-point operation that depends on those secrets. The AVX-512 kernel, which Valgrind cannot trace, is passed public values only. On processors that have it, [a single-step trace](../../../bench/ct/wide) of lock rows and of the calls on shares shows no 512-bit instruction on secrets in x86-64 and x86-64-v3 builds.
- In the calls on shares, `bash ct.sh graupel-fhe` finds no branch, address, division or floating-point operation that depends on a share. Wiping is done on a best-effort basis.
- The module model is public and serves tests and simulations. It is not constant-time and performs no wiping, so a caller gives it no secret of a key in use.
- The row that lock_row_linear returns carries no error, which means it reveals the opening key the function was given. For this reason the row is wiped on drop ([test](tests/freed.rs)). A caller that takes the values out of this wrapper adds the error in place or wipes them.
- In any block freed by loading and evaluation, [tests/freed.rs](tests/freed.rs) finds no run of 32 unset bytes (old stack bytes). The longest run it observes is 24 bytes.
- Unsafe code is present in the vector kernels (kernel.rs, kernel/lanes.rs and kernel/wide.rs), which the tests also run under [AddressSanitizer and Miri](../../tools/README.md#sanitizers-and-miri).
- The parameters are fixed in the source.
- For reuse, a global pool retains the buffers from the point of peak use. It holds only public values.

## See also

[Measured rows](../../../benchmarks/designs/graupel-fhe.md), [Lean model](../../../lean/Graupel), [translation](../../../lean/ties/Rust/GraupelFhe), [refinement proofs](../../../lean/ties/Refine/GraupelFhe).
